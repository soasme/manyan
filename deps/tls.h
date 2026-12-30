/* Which certificates a curl handle trusts: the operating system's, and those
 * of the file SSL_CERT_FILE names. Linux has no store but a file, which
 * SSL_CERT_FILE replaces. */
#ifndef MANYAN_DEPS_TLS_H
#define MANYAN_DEPS_TLS_H

#include "../manyan-safec.h"   /* before curl.h, for its curl defines */
#include <curl/curl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* safecc checks no variadic call, and curl copies the string. */
__unsafe static void tls_cainfo(CURL *curl, const char *path) { __unsafe { curl_easy_setopt(curl, CURLOPT_CAINFO, path); } }

static void tls_trust(CURL *curl)
{
#if defined(__CYGWIN__) || defined(__APPLE__) || defined(_WIN32)
    /* Apple's SecTrust, and the Windows root store: curl searches them beside
     * any CA file */
    curl_easy_setopt(curl, CURLOPT_SSL_OPTIONS, (long)CURLSSLOPT_NATIVE_CA);
#endif
    const char *set = getenv("SSL_CERT_FILE");
    if (set && *set) {
        tls_cainfo(curl, set);
        return;
    }
#if defined(__CYGWIN__)
    /* cacert.pem beside the executable: Windows adds most roots only when its
     * own TLS asks for them, so a fresh machine's store lacks even
     * github.com's, and OpenSSL cannot ask. */
    static char bundle[PATH_MAX];
    ssize_t n = readlink("/proc/self/exe", bundle, sizeof bundle - 1);
    while (n > 0 && bundle[n - 1] != '/')
        n--;
    if (n > 0 && (size_t)n + sizeof "cacert.pem" <= sizeof bundle) {
        memcpy(bundle + n, "cacert.pem", sizeof "cacert.pem");
        if (access(bundle, R_OK) == 0)
            tls_cainfo(curl, bundle);
    }
#elif !defined(__APPLE__) && !defined(_WIN32)
    /* The executable is static, so the file its build machine had says
     * nothing: take the first there is, of each distribution's. */
    static const char *const bundles[] = {
        "/etc/ssl/certs/ca-certificates.crt", /* Debian, Alpine, Arch */
        "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem", /* Fedora, RHEL */
        "/etc/pki/tls/certs/ca-bundle.crt",   /* older ones */
        "/etc/ssl/ca-bundle.pem",             /* openSUSE */
        "/etc/ssl/cert.pem",
    };
    for (size_t i = 0; i < sizeof bundles / sizeof *bundles; i++)
        if (access(bundles[i], R_OK) == 0) {
            tls_cainfo(curl, bundles[i]);
            return;
        }
#endif
}

#endif
