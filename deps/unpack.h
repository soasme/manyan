/* Unpacks a tar, tar.gz or zip into a directory, refusing whatever would
 * write, or point, outside it. */
#ifndef MANYAN_DEPS_UNPACK_H
#define MANYAN_DEPS_UNPACK_H

#include <archive.h>
#include <archive_entry.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

/* Whether path, taken from a directory `depth` levels below the root, stays
 * under the root. ".." may only lead it (up = 1, a symlink's target): after
 * a name, which may itself be a symlink, it says nothing about where one is.
 * A backslash or a drive letter is a path to Windows. */
static int unpack_within(const char *path, int depth, int up)
{
    if (!*path || *path == '/' || strchr(path, '\\') || (path[0] && path[1] == ':'))
        return 0;
    int named = 0;
    for (const char *p = path; *p;) {
        size_t n = strcspn(p, "/");
        if (n == 2 && p[0] == '.' && p[1] == '.') {
            if (!up || named || --depth < 0)
                return 0;
        } else if (n && !(n == 1 && p[0] == '.')) {
            named = 1;
        }
        p += n;
        p += *p == '/';
    }
    return 1;
}

/* How many directories the entry named path is in. */
static int unpack_depth(const char *path)
{
    int names = 0;
    for (const char *p = path; *p;) {
        size_t n = strcspn(p, "/");
        names += n && !(n == 1 && p[0] == '.');
        p += n;
        p += *p == '/';
    }
    return names ? names - 1 : 0;
}

/* The entry, checked and rewritten to be under root; NULL, or why not. */
static const char *unpack_place(struct archive_entry *e, const char *root)
{
    char path[PATH_MAX], link[PATH_MAX];
    const char *name = archive_entry_pathname(e);
    const char *hard = archive_entry_hardlink(e);
    const char *soft = archive_entry_symlink(e);
    mode_t type = archive_entry_filetype(e);

    if (!name || !unpack_within(name, 0, 0))
        return "an entry's path leaves the directory";
    if (hard) {
        if (!unpack_within(hard, 0, 0))
            return "a hard link leaves the directory";
        if ((size_t)snprintf(link, sizeof link, "%s/%s", root, hard) >= sizeof link)
            return "a path is too long";
        /* a link to a symlink is the same symlink at another depth, where
         * its ".." may reach outside */
        struct stat to;
        if (lstat(link, &to) == 0 && S_ISLNK(to.st_mode))
            return "a hard link names a symlink";
        archive_entry_copy_hardlink(e, link);
    } else if (type == AE_IFLNK) {
        if (!soft || !unpack_within(soft, unpack_depth(name), 1))
            return "a symlink leaves the directory";
    } else if (type != AE_IFREG && type != AE_IFDIR) {
        return "an entry is not a file, directory or link";
    }
    if ((size_t)snprintf(path, sizeof path, "%s/%s", root, name) >= sizeof path)
        return "a path is too long";
    archive_entry_copy_pathname(e, path);
    return NULL;
}

/* 0, or 1 with the reason in error. dir must exist. What was unpacked before
 * the refused entry stays: unpack into a directory of its own. */
static int unpack(const char *file, const char *dir, char *error, size_t size)
{
    char root[PATH_MAX];
    /* as SECURE_SYMLINKS refuses a symlink anywhere in a path, dir's too */
    if (!realpath(dir, root)) {
        snprintf(error, size, "%s: no such directory", dir);
        return 1;
    }
    struct archive *in = archive_read_new(), *out = archive_write_disk_new();
    const char *why = NULL;
    archive_read_support_format_tar(in);
    archive_read_support_format_zip(in);
    archive_read_support_filter_gzip(in);
    archive_write_disk_set_options(out, ARCHIVE_EXTRACT_SECURE_NODOTDOT |
                                            ARCHIVE_EXTRACT_SECURE_SYMLINKS);
    if (archive_read_open_filename(in, file, 65536) != ARCHIVE_OK)
        why = archive_error_string(in);
    while (!why) {
        struct archive_entry *e;
        int r = archive_read_next_header(in, &e);
        if (r == ARCHIVE_EOF)
            break;
        if (r < ARCHIVE_WARN) {
            why = archive_error_string(in);
            break;
        }
        if ((why = unpack_place(e, root)))
            break;
        if (archive_write_header(out, e) != ARCHIVE_OK) {
            why = archive_error_string(out);
            break;
        }
        const void *data;
        size_t n;
        la_int64_t at;
        while ((r = archive_read_data_block(in, &data, &n, &at)) == ARCHIVE_OK)
            if (archive_write_data_block(out, data, n, at) != ARCHIVE_OK) {
                why = archive_error_string(out);
                break;
            }
        if (!why && r != ARCHIVE_EOF)
            why = archive_error_string(in);
        if (!why && archive_write_finish_entry(out) != ARCHIVE_OK)
            why = archive_error_string(out);
    }
    if (why)
        snprintf(error, size, "%s: %s", file, why);
    int failed = why != NULL;
    archive_read_free(in);
    archive_write_free(out);
    return failed;
}

#endif
