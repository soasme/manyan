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
#include <unistd.h>

/* Whether path is a relative one: a backslash or a drive letter is a path to
 * Windows. */
static int unpack_relative(const char *path)
{
    return *path && *path != '/' && !strchr(path, '\\') && !(path[0] && path[1] == ':');
}

/* Whether path names something under the root by its spelling alone. */
static int unpack_within(const char *path)
{
    if (!unpack_relative(path))
        return 0;
    for (const char *p = path; *p;) {
        size_t n = strcspn(p, "/");
        if (n == 2 && p[0] == '.' && p[1] == '.')
            return 0;
        p += n;
        p += *p == '/';
    }
    return 1;
}

/* Whether path is spelled as a directory's: it ends in "/" or its last name
 * is ".". Only a directory is right under such a name: a symlink made as "s/"
 * is not found again by it, so would go unchecked, and "." is the directory
 * it is in. */
static int unpack_names_directory(const char *path)
{
    size_t n = strlen(path);
    return !n || path[n - 1] == '/' || (path[n - 1] == '.' && (n == 1 || path[n - 2] == '/'));
}

/* Whether a symlink is on the way to path under root, or is what it names. */
static int unpack_through_link(const char *root, const char *path)
{
    char at[PATH_MAX];
    for (const char *p = path; *p;) {
        p += strcspn(p, "/");
        struct stat st;
        if ((size_t)snprintf(at, sizeof at, "%s/%.*s", root, (int)(p - path), path) >= sizeof at ||
            (lstat(at, &st) == 0 && S_ISLNK(st.st_mode)))
            return 1;
        p += *p == '/';
    }
    return 0;
}

/* Moves at, a path under root ("" is root itself), along the first len bytes
 * of target, following the links on the way, *left of them at most; whether
 * it stays under root. What does not exist is followed by name. */
static int unpack_follow(const char *root, char at[PATH_MAX], const char *target, size_t len, int *left)
{
    if (len && *target == '/')
        return 0;
    for (const char *c = target, *end = target + len; c < end;) {
        size_t n = 0, was = strlen(at);
        while (c + n < end && c[n] != '/')
            n++;
        const char *name = c;
        c += n + 1;
        if (!n || (n == 1 && name[0] == '.'))
            continue;
        if (n == 2 && name[0] == '.' && name[1] == '.') {
            if (!was)
                return 0;
            char *up = strrchr(at, '/');
            *(up ? up : at) = 0;
            continue;
        }
        if ((size_t)snprintf(at + was, PATH_MAX - was, "%s%.*s", was ? "/" : "", (int)n, name) >= PATH_MAX - was)
            return 0;
        char path[PATH_MAX], to[PATH_MAX];
        if ((size_t)snprintf(path, sizeof path, "%s/%s", root, at) >= sizeof path)
            return 0;
        ssize_t got = readlink(path, to, sizeof to - 1);
        if (got < 0)
            continue; /* no link */
        at[was] = 0;  /* a link leads from its own directory */
        if (!--*left || !unpack_follow(root, at, to, (size_t)got, left))
            return 0;
    }
    return 1;
}

/* Whether the symlink at name, under root, leads to somewhere under it. */
static int unpack_stays(const char *root, const char *name)
{
    char path[PATH_MAX], to[PATH_MAX], at[PATH_MAX] = "";
    if ((size_t)snprintf(path, sizeof path, "%s/%s", root, name) >= sizeof path)
        return 0;
    ssize_t got = readlink(path, to, sizeof to - 1);
    if (got < 0)
        return 1; /* a later entry replaced the link */
    const char *slash = strrchr(name, '/');
    int left = 40;
    return unpack_follow(root, at, name, slash ? (size_t)(slash - name) : 0, &left) &&
           unpack_follow(root, at, to, (size_t)got, &left);
}

/* The entry, checked and rewritten to be under root; NULL, or why not. */
static const char *unpack_place(struct archive_entry *e, const char *root)
{
    char path[PATH_MAX], link[PATH_MAX];
    const char *name = archive_entry_pathname(e);
    const char *hard = archive_entry_hardlink(e);
    const char *soft = archive_entry_symlink(e);
    mode_t type = archive_entry_filetype(e);

    if (!name || !unpack_within(name))
        return "an entry's path leaves the directory";
    if (unpack_names_directory(name) && (hard || type != AE_IFDIR))
        return "a file or link is named as a directory";
    if (hard) {
        if (!unpack_within(hard))
            return "a hard link leaves the directory";
        /* a link to a symlink is the same symlink at another depth, where
         * its ".." may reach outside; one through a symlink, anything */
        if (unpack_through_link(root, hard))
            return "a hard link goes through a symlink";
        if ((size_t)snprintf(link, sizeof link, "%s/%s", root, hard) >= sizeof link)
            return "a path is too long";
        archive_entry_copy_hardlink(e, link);
    } else if (type == AE_IFLNK) {
        /* where it leads is known once all of it is unpacked */
        if (!soft || !unpack_relative(soft))
            return "a symlink leaves the directory";
    } else if (type != AE_IFREG && type != AE_IFDIR) {
        return "an entry is not a file, directory or link";
    }
    if ((size_t)snprintf(path, sizeof path, "%s/%s", root, name) >= sizeof path)
        return "a path is too long";
    archive_entry_copy_pathname(e, path);
    return NULL;
}

/* Whether the tar in file, decompressed, ends as a tar does, in two blocks
 * of zeros. libarchive reads one cut between entries as a whole one. */
static int unpack_ended(const char *file)
{
    struct archive *in = archive_read_new();
    struct archive_entry *e;
    char buf[65536];
    uint64_t total = 0, zeros = 0;
    la_ssize_t n = -1;
    archive_read_support_format_raw(in);
    archive_read_support_filter_gzip(in);
    if (archive_read_open_filename(in, file, sizeof buf) == ARCHIVE_OK &&
        archive_read_next_header(in, &e) == ARCHIVE_OK)
        while ((n = archive_read_data(in, buf, sizeof buf)) > 0) {
            total += (uint64_t)n;
            la_ssize_t last = n;
            while (last > 0 && !buf[last - 1])
                last--;
            zeros = last ? (uint64_t)(n - last) : zeros + (uint64_t)n;
        }
    archive_read_free(in);
    return n == 0 && total % 512 == 0 && zeros >= 1024;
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
    char **links = NULL; /* the symlinks made, by their names in the archive */
    size_t nlinks = 0;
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
        if (archive_entry_filetype(e) == AE_IFLNK && !archive_entry_hardlink(e)) {
            char **more = realloc(links, (nlinks + 1) * sizeof *links);
            if (more)
                links = more;
            if (!more || !(links[nlinks] = strdup(archive_entry_pathname(e) + strlen(root) + 1))) {
                why = "out of memory";
                break;
            }
            nlinks++;
        }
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
    if (!why && (archive_format(in) & ARCHIVE_FORMAT_BASE_MASK) == ARCHIVE_FORMAT_TAR && !unpack_ended(file))
        why = "a tar with no end: it is cut short";
    for (size_t i = 0; !why && i < nlinks; i++)
        if (!unpack_stays(root, links[i]))
            why = "a symlink leaves the directory";
    if (why)
        snprintf(error, size, "%s: %s", file, why);
    int failed = why != NULL;
    /* refused: leave no link, as one unchecked may lead outside. Before the
     * writer is freed, which gives directories their modes: one may then no
     * longer be searched. */
    for (size_t i = 0; i < nlinks; i++) {
        char path[PATH_MAX];
        struct stat st;
        if (failed && (size_t)snprintf(path, sizeof path, "%s/%s", root, links[i]) < sizeof path &&
            lstat(path, &st) == 0 && S_ISLNK(st.st_mode))
            unlink(path);
        free(links[i]);
    }
    free(links);
    archive_read_free(in);
    archive_write_free(out);
    return failed;
}

#endif
