/* Calls each library the CLI links (deps/build.sh).
 *   link_test                 their versions, and a tar.gz and a zip round trip
 *   link_test URL [CAFILE]    an HTTPS GET, exiting with curl's code; with no
 *                             CAFILE, trusting what the system trusts
 *   link_test unpack FILE DIR unpack.h's, exiting 1 if it refuses */
#define _DEFAULT_SOURCE /* realpath, under -std=c11 */
#include <archive.h>
#include <archive_entry.h>
#include <libssh2.h>
#include <stdio.h>
#include <string.h>

#include "tls.h"
#include "unpack.h"

#define CHECK(x)                                                         \
    do {                                                                 \
        if (!(x)) {                                                      \
            fprintf(stderr, "link_test.c:%d: %s\n", __LINE__, #x);       \
            return 1;                                                    \
        }                                                                \
    } while (0)

static size_t discard(char *data, size_t size, size_t n, void *arg)
{
    (void)data, (void)arg;
    return size * n;
}

static int get(const char *url, const char *cafile)
{
    CURL *curl = curl_easy_init();
    CHECK(curl);
    curl_easy_setopt(curl, CURLOPT_URL, url);
    curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, discard);
    curl_easy_setopt(curl, CURLOPT_TIMEOUT, 30L);
    curl_easy_setopt(curl, CURLOPT_PROXY, "");
    if (cafile)
        curl_easy_setopt(curl, CURLOPT_CAINFO, cafile);
    else
        tls_trust(curl);
    CURLcode rc = curl_easy_perform(curl);
    if (rc)
        fprintf(stderr, "curl %d: %s\n", (int)rc, curl_easy_strerror(rc));
    curl_easy_cleanup(curl);
    return (int)rc;
}

static int round_trip(int zip)
{
    static char buf[65536];
    size_t used = 0;
    struct archive *a = archive_write_new();
    CHECK(a);
    if (zip)
        CHECK(archive_write_set_format_zip(a) == ARCHIVE_OK);
    else {
        CHECK(archive_write_set_format_pax_restricted(a) == ARCHIVE_OK);
        CHECK(archive_write_add_filter_gzip(a) == ARCHIVE_OK);
    }
    CHECK(archive_write_open_memory(a, buf, sizeof buf, &used) == ARCHIVE_OK);
    struct archive_entry *e = archive_entry_new();
    archive_entry_set_pathname(e, "M.tla");
    archive_entry_set_filetype(e, AE_IFREG);
    archive_entry_set_perm(e, 0644);
    archive_entry_set_size(e, 5);
    CHECK(archive_write_header(a, e) == ARCHIVE_OK);
    CHECK(archive_write_data(a, "hello", 5) == 5);
    archive_entry_free(e);
    CHECK(archive_write_free(a) == ARCHIVE_OK);

    a = archive_read_new();
    archive_read_support_format_all(a);
    archive_read_support_filter_all(a);
    CHECK(archive_read_open_memory(a, buf, used) == ARCHIVE_OK);
    char got[6] = "";
    CHECK(archive_read_next_header(a, &e) == ARCHIVE_OK);
    CHECK(strcmp(archive_entry_pathname(e), "M.tla") == 0);
    CHECK(archive_read_data(a, got, 5) == 5 && strcmp(got, "hello") == 0);
    CHECK(archive_read_free(a) == ARCHIVE_OK);
    return 0;
}

int main(int argc, char **argv)
{
    CHECK(curl_global_init(CURL_GLOBAL_DEFAULT) == 0);
    if (argc == 4 && strcmp(argv[1], "unpack") == 0) {
        char error[PATH_MAX + 200];
        int refused = unpack(argv[2], argv[3], error, sizeof error);
        if (refused)
            fprintf(stderr, "%s\n", error);
        return refused;
    }
    if (argc > 1)
        return get(argv[1], argc > 2 ? argv[2] : NULL);

    curl_version_info_data *v = curl_version_info(CURLVERSION_NOW);
    printf("curl %s, %s\nlibssh2 %s\n%s\n", v->version, v->ssl_version, libssh2_version(0),
           archive_version_details());
    int https = 0, sftp = 0;
    for (const char *const *p = v->protocols; *p; p++) {
        https |= strcmp(*p, "https") == 0;
        sftp |= strcmp(*p, "sftp") == 0;
    }
    CHECK(https && sftp);
    CHECK(strncmp(v->ssl_version, "OpenSSL/3.5.", 12) == 0);
    CHECK(libssh2_init(0) == 0);
    libssh2_exit();
    CHECK(round_trip(0) == 0);
    CHECK(round_trip(1) == 0);
    return 0;
}
