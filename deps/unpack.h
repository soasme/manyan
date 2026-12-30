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

#include "../manyan-safec.h"

/* What safecc takes on trust: that the paths written into a buffer here end
 * in a 0, and that readlink writes no more than it is given. */
__unsafe static const char *__null_terminated unpack_text(const char *__counted_by(size) s, size_t size)
{
    (void)size;
    return __unsafe_forge_null_terminated(const char *, s);
}

__unsafe static ssize_t unpack_readlink(const char *__null_terminated path, char *__counted_by(size) to, size_t size)
{
    return readlink(path, to, size);
}

/* And of libarchive's calls that fill in or take a block: the next entry, and
 * an entry's data copied from in to out. */
/* The next entry, in's own until the one after it; *r is libarchive's. */
__unsafe static struct archive_entry *_Nullable unpack_next(struct archive *in, int *r)
{
    struct archive_entry *e = NULL;
    *r = archive_read_next_header(in, &e);
    return e;
}

/* 0, or the archive that failed. */
__unsafe static struct archive *_Nullable unpack_data(struct archive *in, struct archive *out)
{
    const void *__single data;
    size_t n;
    la_int64_t at;
    int r;
    while ((r = archive_read_data_block(in, &data, &n, &at)) == ARCHIVE_OK)
        if (archive_write_data_block(out, data, n, at) != ARCHIVE_OK)
            return out;
    return r == ARCHIVE_EOF ? NULL : in;
}

/* libarchive's strings are its own, for as long as their object. */
__unsafe static const char *__null_terminated _Nullable unpack_error(struct archive *a)
{
    return archive_error_string(a);
}

__unsafe static const char *__null_terminated _Nullable unpack_pathname(struct archive_entry *e)
{
    return archive_entry_pathname(e);
}

__unsafe static const char *__null_terminated _Nullable unpack_hardlink(struct archive_entry *e)
{
    return archive_entry_hardlink(e);
}

__unsafe static const char *__null_terminated _Nullable unpack_symlink(struct archive_entry *e)
{
    return archive_entry_symlink(e);
}


__unsafe static mode_t unpack_type(struct archive_entry *e)
{
    return archive_entry_filetype(e);
}

__unsafe static struct archive *_Owned unpack_reader(void)
{
    struct archive *in = archive_read_new();
    archive_read_support_format_tar(in);
    archive_read_support_format_zip(in);
    archive_read_support_filter_gzip(in);
    return in;
}

__unsafe static struct archive *_Owned unpack_writer(void)
{
    struct archive *out = archive_write_disk_new();
    archive_write_disk_set_options(out, ARCHIVE_EXTRACT_SECURE_NODOTDOT |
                                            ARCHIVE_EXTRACT_SECURE_SYMLINKS);
    return out;
}

__unsafe static void unpack_free(struct archive *_Owned in, struct archive *_Owned out)
{
    archive_read_free(in);
    archive_write_free(out);
}

__unsafe static int unpack_open(struct archive *in, const char *__null_terminated file)
{
    return archive_read_open_filename(in, file, 65536);
}

__unsafe static int unpack_header(struct archive *out, struct archive_entry *e)
{
    return archive_write_header(out, e);
}

__unsafe static int unpack_finish(struct archive *out)
{
    return archive_write_finish_entry(out);
}

__unsafe static void unpack_set_hardlink(struct archive_entry *e, const char *__null_terminated path)
{
    archive_entry_copy_hardlink(e, path);
}

__unsafe static void unpack_set_pathname(struct archive_entry *e, const char *__null_terminated path)
{
    archive_entry_copy_pathname(e, path);
}

/* libarchive's words for a failure, which it may not have. */
static const char *__null_terminated unpack_why(struct archive *a)
{
    const char *__null_terminated _Nullable why = unpack_error(a);
    return why ? why : "libarchive failed";
}

/* Whether path is a relative one: a backslash or a drive letter is a path to
 * Windows. */
static int unpack_relative(const char *__null_terminated path)
{
    if (!*path || *path == '/')
        return 0;
    size_t i = 0;
    for (const char *__null_terminated c = path; *c; c++, i++)
        if (*c == '\\' || (i == 1 && *c == ':'))
            return 0;
    return 1;
}

/* Whether path names something under the root by its spelling alone. */
static int unpack_within(const char *__null_terminated path)
{
    if (!unpack_relative(path))
        return 0;
    size_t n = 0; /* the length of the name so far, and whether it is all dots */
    int dots = 1;
    for (const char *__null_terminated c = path;; c++) {
        if (*c && *c != '/') {
            dots &= *c == '.';
            n++;
            continue;
        }
        if (n == 2 && dots)
            return 0;
        if (!*c)
            return 1;
        n = 0;
        dots = 1;
    }
}

/* Whether path is spelled as a directory's: it ends in "/" or its last name
 * is ".". Only a directory is right under such a name: a symlink made as "s/"
 * is not found again by it, so would go unchecked, and "." is the directory
 * it is in. */
static int unpack_names_directory(const char *__null_terminated path)
{
    char last = 0, before = 0;
    size_t n = 0;
    for (const char *__null_terminated c = path; *c; c++, n++) {
        before = last;
        last = *c;
    }
    return !n || last == '/' || (last == '.' && (n == 1 || before == '/'));
}

/* Whether the first len bytes of at name a symlink. */
static int unpack_is_link(char *__counted_by(PATH_MAX) at, size_t len)
{
    if (len >= PATH_MAX)
        return 1;
    char was = at[len];
    at[len] = 0;
    struct stat st;
    int is = lstat(unpack_text(at, PATH_MAX), &st) == 0 && S_ISLNK(st.st_mode);
    at[len] = was;
    return is;
}

/* Whether a symlink is on the way to path under root, or is what it names. */
static int unpack_through_link(const char *__null_terminated root, const char *__null_terminated path)
{
    char at[PATH_MAX];
    int under = snprintf(at, sizeof at, "%s/", root);
    if (under < 0 || (size_t)under >= sizeof at)
        return 1;
    size_t len = (size_t)under;
    for (const char *__null_terminated c = path; *c;) {
        char next = *c;
        c++; /* before at is written, which safecc cannot tell from path */
        if (len >= sizeof at - 1 || (next == '/' && unpack_is_link(at, len)))
            return 1;
        at[len++] = next;
    }
    return len >= sizeof at || unpack_is_link(at, len);
}

/* Moves at, a path under root ("" is root itself), along the len bytes of
 * target, following the links on the way, *left of them at most; whether it
 * stays under root. What does not exist is followed by name. */
static int unpack_follow(const char *__null_terminated root, char *__counted_by(PATH_MAX) at,
                         const char *__counted_by(len) target, size_t len, int *left)
{
    if (len && target[0] == '/')
        return 0;
    for (size_t c = 0; c < len;) {
        size_t name = c, i = c, was = strlen(unpack_text(at, PATH_MAX));
        int dots = 1;
        for (; i < len && target[i] != '/'; i++)
            dots &= target[i] == '.';
        size_t n = i - name;
        c = i + 1;
        if (!n || (n == 1 && dots))
            continue;
        if (n == 2 && dots) {
            if (!was || was >= PATH_MAX)
                return 0;
            size_t cut = was;
            while (cut && at[cut] != '/')
                cut--;
            at[cut] = 0;
            continue;
        }
        if (was >= PATH_MAX || n >= PATH_MAX - was - 1)
            return 0;
        size_t end = was;
        if (was)
            at[end++] = '/';
        for (size_t k = name; k < len && k < name + n && end < PATH_MAX - 1; k++)
            at[end++] = target[k];
        if (end >= PATH_MAX)
            return 0;
        at[end] = 0;
        char path[PATH_MAX], to[PATH_MAX];
        if ((size_t)snprintf(path, sizeof path, "%s/%s", root, unpack_text(at, PATH_MAX)) >= sizeof path)
            return 0;
        ssize_t got = unpack_readlink(unpack_text(path, PATH_MAX), to, sizeof to - 1);
        if (got < 0 || (size_t)got >= sizeof to)
            continue; /* no link */
        at[was] = 0;  /* a link leads from its own directory */
        if (!--*left || !unpack_follow(root, at, to, (size_t)got, left))
            return 0;
    }
    return 1;
}

/* Whether the symlink at name, under root, leads to somewhere under it. */
static int unpack_stays(const char *__null_terminated root, const char *__null_terminated name)
{
    char path[PATH_MAX], to[PATH_MAX], at[PATH_MAX] = "";
    if ((size_t)snprintf(path, sizeof path, "%s/%s", root, name) >= sizeof path)
        return 0;
    ssize_t got = unpack_readlink(unpack_text(path, PATH_MAX), to, sizeof to - 1);
    if (got < 0 || (size_t)got >= sizeof to)
        return 1; /* a later entry replaced the link */
    size_t len = strlen(name);
    const char *__indexable bytes = __null_terminated_to_indexable(name);
    size_t dir = len; /* up to the last "/", which the name has none of after */
    while (dir && bytes[dir - 1] != '/')
        dir--;
    if (dir)
        dir--;
    int left = 40;
    return unpack_follow(root, at, bytes, dir, &left) && unpack_follow(root, at, to, (size_t)got, &left);
}

/* The entry, checked and rewritten to be under root; NULL, or why not. */
static const char *__null_terminated _Nullable unpack_place(struct archive_entry *e, const char *__null_terminated root)
{
    char path[PATH_MAX], link[PATH_MAX];
    const char *__null_terminated _Nullable name = unpack_pathname(e);
    const char *__null_terminated _Nullable hard = unpack_hardlink(e);
    const char *__null_terminated _Nullable soft = unpack_symlink(e);
    mode_t type = unpack_type(e);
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
        unpack_set_hardlink(e, unpack_text(link, PATH_MAX));
    } else if (type == AE_IFLNK) {
        /* where it leads is known once all of it is unpacked */
        if (!soft || !unpack_relative(soft))
            return "a symlink leaves the directory";
    } else if (type != AE_IFREG && type != AE_IFDIR) {
        return "an entry is not a file, directory or link";
    }
    if ((size_t)snprintf(path, sizeof path, "%s/%s", root, name) >= sizeof path)
        return "a path is too long";
    unpack_set_pathname(e, unpack_text(path, PATH_MAX));
    return NULL;
}

/* Puts why file is refused in error; returns 1. */
static int unpack_fail(char *__counted_by(size) error, size_t size, const char *__null_terminated file,
                       const char *__null_terminated why)
{
    snprintf(error, size, "%s: %s", file, why);
    return 1;
}

/* Whether what was read from file was no tar, or one that, decompressed, ends
 * as a tar does, in two blocks of zeros. libarchive reads one cut between
 * entries as a whole one. */
__unsafe static int unpack_ended(struct archive *read, const char *__null_terminated file)
{
    if ((archive_format(read) & ARCHIVE_FORMAT_BASE_MASK) != ARCHIVE_FORMAT_TAR)
        return 1;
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
static int unpack(const char *__null_terminated file, const char *__null_terminated dir,
                  char *__counted_by(size) error, size_t size)
{
    /* as SECURE_SYMLINKS refuses a symlink anywhere in a path, dir's too */
    char *__single _Nullable real = realpath(dir, NULL);
    if (!real) {
        snprintf(error, size, "%s: no such directory", dir);
        return 1;
    }
    const char *__null_terminated root = unpack_text(real, 1);
    struct archive *in = unpack_reader(), *out = unpack_writer();
    int failed = 0;
    /* the symlinks made, by their names in the archive, each with its 0 */
    size_t used = 0;
    char *__counted_by(used) _Owned _Nullable links = NULL;
    if (unpack_open(in, file) != ARCHIVE_OK)
        failed = unpack_fail(error, size, file, unpack_why(in));
    while (!failed) {
        char at_root[PATH_MAX];
        int r;
        struct archive_entry *__single _Nullable e = unpack_next(in, &r);
        if (r == ARCHIVE_EOF)
            break;
        if (r < ARCHIVE_WARN || !e) {
            failed = unpack_fail(error, size, file, unpack_why(in));
            break;
        }
        const char *__null_terminated _Nullable refused = unpack_place(e, root);
        if (refused) {
            failed = unpack_fail(error, size, file, refused);
            break;
        }
        if (unpack_type(e) == AE_IFLNK && !unpack_hardlink(e)) {
            /* unpack_place has made it a path under root */
            const char *__null_terminated name = unpack_text(at_root, PATH_MAX);
            const char *__null_terminated _Nullable full = unpack_pathname(e);
            if (!full || (size_t)snprintf(at_root, sizeof at_root, "%s", full) >= sizeof at_root) {
                failed = unpack_fail(error, size, file, "a path is too long");
                break;
            }
            for (size_t skip = strlen(root) + 1; skip && *name; skip--)
                name++; /* its name in the archive, past the root */
            size_t len = strlen(name) + 1;
            char *grown = realloc(links, used + len);
            if (!grown) {
                failed = unpack_fail(error, size, file, "out of memory");
                break;
            }
            size_t end = used;
            used += len;
            links = grown;
            while (*name) {
                char next = *name;
                name++; /* before links is written, which safecc cannot tell from name */
                if (end < used)
                    links[end++] = next;
            }
            if (end < used)
                links[end] = 0;
        }
        if (unpack_header(out, e) != ARCHIVE_OK) {
            failed = unpack_fail(error, size, file, unpack_why(out));
            break;
        }
        struct archive *_Nullable failing = unpack_data(in, out);
        if (failing)
            failed = unpack_fail(error, size, file, unpack_why(failing));
        else if (unpack_finish(out) != ARCHIVE_OK)
            failed = unpack_fail(error, size, file, unpack_why(out));
    }
    if (!failed && !unpack_ended(in, file))
        failed = unpack_fail(error, size, file, "a tar with no end: it is cut short");
    for (size_t i = 0; !failed && links && i < used; i += strlen(unpack_text(links + i, used - i)) + 1)
        if (!unpack_stays(root, unpack_text(links + i, used - i)))
            failed = unpack_fail(error, size, file, "a symlink leaves the directory");
    /* refused: leave no link, as one unchecked may lead outside. Before the
     * writer is freed, which gives directories their modes: one may then no
     * longer be searched. */
    for (size_t i = 0; links && i < used; i += strlen(unpack_text(links + i, used - i)) + 1) {
        char path[PATH_MAX];
        struct stat st;
        if (failed && (size_t)snprintf(path, sizeof path, "%s/%s", root, unpack_text(links + i, used - i)) < sizeof path &&
            lstat(unpack_text(path, PATH_MAX), &st) == 0 && S_ISLNK(st.st_mode))
            unlink(unpack_text(path, PATH_MAX));
    }
    free(links);
    free(real);
    unpack_free(in, out);
    return failed;
}

#endif
