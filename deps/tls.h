/* Which certificates a curl handle trusts: the operating system's. */
#ifndef MANYAN_DEPS_TLS_H
#define MANYAN_DEPS_TLS_H

#include <curl/curl.h>
#include <stdlib.h>
#include <unistd.h>

static void tls_trust(CURL *curl)
{
#if defined(__APPLE__) || defined(__CYGWIN__) || defined(_WIN32)
    /* Apple's SecTrust, and the Windows root store */
    curl_easy_setopt(curl, CURLOPT_SSL_OPTIONS, (long)CURLSSLOPT_NATIVE_CA);
#else
    /* The executable is static, so the file its build machine had says
     * nothing: take the first there is, of each distribution's. */
    static const char *const bundles[] = {
        "/etc/ssl/certs/ca-certificates.crt", /* Debian, Alpine, Arch */
        "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem", /* Fedora, RHEL */
        "/etc/pki/tls/certs/ca-bundle.crt",   /* older ones */
        "/etc/ssl/ca-bundle.pem",             /* openSUSE */
        "/etc/ssl/cert.pem",
    };
    const char *set = getenv("SSL_CERT_FILE");
    if (set && *set) {
        curl_easy_setopt(curl, CURLOPT_CAINFO, set);
        return;
    }
    for (size_t i = 0; i < sizeof bundles / sizeof *bundles; i++)
        if (access(bundles[i], R_OK) == 0) {
            curl_easy_setopt(curl, CURLOPT_CAINFO, bundles[i]);
            return;
        }
#endif
}

#endif
