/* Force-included in curl's build on Cygwin, where its OpenSSL code reads the
 * Windows root store only when told that the API is there. */
#ifndef USE_WIN32_CRYPTO
#define USE_WIN32_CRYPTO
#endif
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <wincrypt.h>
/* wincrypt.h's macros of OpenSSL's type names; OpenSSL undefines them itself
 * only where _WIN32 is defined */
#undef X509_NAME
#undef X509_EXTENSIONS
#undef X509_CERT_PAIR
#undef PKCS7_ISSUER_AND_SERIAL
#undef PKCS7_SIGNER_INFO
#undef OCSP_REQUEST
#undef OCSP_RESPONSE
