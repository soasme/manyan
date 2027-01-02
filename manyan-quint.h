/* manyan -quint-server: the endpoint Quint's `verify` speaks to (its
   --server-endpoint), Apalache's server API, answered by the checker that
   -backend NAME[@VERSION] names (docs/quint-routing.md, specs/quint-routing).

   The protocol is gRPC over HTTP/2 without TLS, as Quint's client opens it:
   the connection is served by a process of its own, and a check is the
   process `manyan -backend NAME ...`, as -mcp's tools run. Apalache's server
   runs beside, installed as -backend installs a checker; it answers what is
   not a CHECK for another checker (the TLA+ of a model, for one). This file is
   included by manyan-cli.c: it uses its buffers, JSON and checker manager. */

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>

static const unsigned q_hcode[257] = {
    0x1ff8, 0x7fffd8, 0xfffffe2, 0xfffffe3, 0xfffffe4, 0xfffffe5, 0xfffffe6, 0xfffffe7,
    0xfffffe8, 0xffffea, 0x3ffffffc, 0xfffffe9, 0xfffffea, 0x3ffffffd, 0xfffffeb, 0xfffffec,
    0xfffffed, 0xfffffee, 0xfffffef, 0xffffff0, 0xffffff1, 0xffffff2, 0x3ffffffe, 0xffffff3,
    0xffffff4, 0xffffff5, 0xffffff6, 0xffffff7, 0xffffff8, 0xffffff9, 0xffffffa, 0xffffffb,
    0x14, 0x3f8, 0x3f9, 0xffa, 0x1ff9, 0x15, 0xf8, 0x7fa,
    0x3fa, 0x3fb, 0xf9, 0x7fb, 0xfa, 0x16, 0x17, 0x18,
    0x0, 0x1, 0x2, 0x19, 0x1a, 0x1b, 0x1c, 0x1d,
    0x1e, 0x1f, 0x5c, 0xfb, 0x7ffc, 0x20, 0xffb, 0x3fc,
    0x1ffa, 0x21, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62,
    0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a,
    0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72,
    0xfc, 0x73, 0xfd, 0x1ffb, 0x7fff0, 0x1ffc, 0x3ffc, 0x22,
    0x7ffd, 0x3, 0x23, 0x4, 0x24, 0x5, 0x25, 0x26,
    0x27, 0x6, 0x74, 0x75, 0x28, 0x29, 0x2a, 0x7,
    0x2b, 0x76, 0x2c, 0x8, 0x9, 0x2d, 0x77, 0x78,
    0x79, 0x7a, 0x7b, 0x7ffe, 0x7fc, 0x3ffd, 0x1ffd, 0xffffffc,
    0xfffe6, 0x3fffd2, 0xfffe7, 0xfffe8, 0x3fffd3, 0x3fffd4, 0x3fffd5, 0x7fffd9,
    0x3fffd6, 0x7fffda, 0x7fffdb, 0x7fffdc, 0x7fffdd, 0x7fffde, 0xffffeb, 0x7fffdf,
    0xffffec, 0xffffed, 0x3fffd7, 0x7fffe0, 0xffffee, 0x7fffe1, 0x7fffe2, 0x7fffe3,
    0x7fffe4, 0x1fffdc, 0x3fffd8, 0x7fffe5, 0x3fffd9, 0x7fffe6, 0x7fffe7, 0xffffef,
    0x3fffda, 0x1fffdd, 0xfffe9, 0x3fffdb, 0x3fffdc, 0x7fffe8, 0x7fffe9, 0x1fffde,
    0x7fffea, 0x3fffdd, 0x3fffde, 0xfffff0, 0x1fffdf, 0x3fffdf, 0x7fffeb, 0x7fffec,
    0x1fffe0, 0x1fffe1, 0x3fffe0, 0x1fffe2, 0x7fffed, 0x3fffe1, 0x7fffee, 0x7fffef,
    0xfffea, 0x3fffe2, 0x3fffe3, 0x3fffe4, 0x7ffff0, 0x3fffe5, 0x3fffe6, 0x7ffff1,
    0x3ffffe0, 0x3ffffe1, 0xfffeb, 0x7fff1, 0x3fffe7, 0x7ffff2, 0x3fffe8, 0x1ffffec,
    0x3ffffe2, 0x3ffffe3, 0x3ffffe4, 0x7ffffde, 0x7ffffdf, 0x3ffffe5, 0xfffff1, 0x1ffffed,
    0x7fff2, 0x1fffe3, 0x3ffffe6, 0x7ffffe0, 0x7ffffe1, 0x3ffffe7, 0x7ffffe2, 0xfffff2,
    0x1fffe4, 0x1fffe5, 0x3ffffe8, 0x3ffffe9, 0xffffffd, 0x7ffffe3, 0x7ffffe4, 0x7ffffe5,
    0xfffec, 0xfffff3, 0xfffed, 0x1fffe6, 0x3fffe9, 0x1fffe7, 0x1fffe8, 0x7ffff3,
    0x3fffea, 0x3fffeb, 0x1ffffee, 0x1ffffef, 0xfffff4, 0xfffff5, 0x3ffffea, 0x7ffff4,
    0x3ffffeb, 0x7ffffe6, 0x3ffffec, 0x3ffffed, 0x7ffffe7, 0x7ffffe8, 0x7ffffe9, 0x7ffffea,
    0x7ffffeb, 0xffffffe, 0x7ffffec, 0x7ffffed, 0x7ffffee, 0x7ffffef, 0x7fffff0, 0x3ffffee,
    0x3fffffff,
};
static const unsigned char q_hlen[257] = {
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 30, 28,
    28, 28, 28, 28, 28, 28, 28, 28, 6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6,
    5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10, 13, 6, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6,
    15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5, 6, 7, 6, 5, 5, 6, 7, 7,
    7, 7, 7, 15, 11, 14, 13, 28, 20, 22, 20, 20, 22, 22, 22, 23, 22, 23, 23, 23, 23, 23, 24, 23,
    24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24, 22, 21, 20, 22, 22, 23, 23, 21,
    23, 22, 22, 24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22, 22, 23,
    26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19, 21, 26, 27, 27, 26, 27, 24,
    21, 21, 26, 26, 28, 27, 27, 27, 20, 24, 20, 21, 22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23,
    26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26, 30,
};
/* RFC 7541, Appendix A: the names of entries 1 to 61, and the values that are not empty */
static const char *const q_sname[62] = {"",
    ":authority", ":method", ":method", ":path",
    ":path", ":scheme", ":scheme", ":status",
    ":status", ":status", ":status", ":status",
    ":status", ":status", "accept-charset", "accept-encoding",
    "accept-language", "accept-ranges", "accept", "access-control-allow-origin",
    "age", "allow", "authorization", "cache-control",
    "content-disposition", "content-encoding", "content-language", "content-length",
    "content-location", "content-range", "content-type", "cookie",
    "date", "etag", "expect", "expires",
    "from", "host", "if-match", "if-modified-since",
    "if-none-match", "if-range", "if-unmodified-since", "last-modified",
    "link", "location", "max-forwards", "proxy-authenticate",
    "proxy-authorization", "range", "referer", "refresh",
    "retry-after", "server", "set-cookie", "strict-transport-security",
    "transfer-encoding", "user-agent", "vary", "via",
    "www-authenticate",
};
static const char *const q_svalue[62] = {
    [2] = "GET", [3] = "POST", [4] = "/", [5] = "/index.html", [6] = "http", [7] = "https", [8] = "200", [9] = "204", [10] = "206", [11] = "304", [12] = "400", [13] = "404", [14] = "500", [16] = "gzip, deflate"};

/* One HTTP/2 connection, either end, and the one stream it is serving or
   waiting for. Quint asks one thing at a time on a connection. */
typedef struct {
    int fd;
    long conn_win, stream_win, init_win;   /* what the peer lets us send */
    size_t max_frame;
    unsigned stream;
    int ended;                  /* the peer ended the stream: 1 by it, 2 by a reset */
    int replied, done;          /* our headers are sent; our trailers are */
    char path[128];
    int status, grpc_status;
    char grpc_message[200];
    CliBuf data;
} QH2;

/* Freed as the command's allocator frees. */
static void q_free(void *p) {
    if (p) cli_free(p);
}

static int q_readn(int fd, void *p, size_t n) {
    for (char *c = p; n;) {
        ssize_t got = read(fd, c, n);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return 0;
        c += got, n -= (size_t)got;
    }
    return 1;
}

static int q_writen(int fd, const void *p, size_t n) {
    for (const char *c = p; n;) {
        ssize_t put = write(fd, c, n);
        if (put < 0 && errno == EINTR) continue;
        if (put <= 0) return 0;
        c += put, n -= (size_t)put;
    }
    return 1;
}

static int q_frame(QH2 *h, int type, int flags, unsigned stream, const void *p, size_t n) {
    unsigned char head[9] = {(unsigned char)(n >> 16), (unsigned char)(n >> 8), (unsigned char)n, (unsigned char)type, (unsigned char)flags,
        (unsigned char)(stream >> 24), (unsigned char)(stream >> 16), (unsigned char)(stream >> 8), (unsigned char)stream};
    return q_writen(h->fd, head, 9) && (!n || q_writen(h->fd, p, n));
}

static void q_h2_init(QH2 *h, int fd) {
    memset(h, 0, sizeof *h);
    h->fd = fd, h->conn_win = h->stream_win = h->init_win = 65535, h->max_frame = 16384;
}

/* Our SETTINGS: no dynamic header table, so that headers are read with the
   static one, and windows so large that we never announce more. */
static int q_settings(QH2 *h) {
    static const unsigned char s[] = {0, 1, 0, 0, 0, 0, 0, 4, 0x40, 0, 0, 0};
    static const unsigned char w[] = {0x3f, 0xff, 0, 0};   /* 2^30 - 65535 */
    return q_frame(h, 4, 0, 0, s, sizeof s) && q_frame(h, 8, 0, 0, w, sizeof w);
}

/* An HPACK integer of prefix bits, and a string; -1 where the block is cut. */
static long q_hint(const unsigned char **p, const unsigned char *e, int prefix) {
    if (*p >= e) return -1;
    long v = **p & ((1 << prefix) - 1);
    (*p)++;
    if (v < (1 << prefix) - 1) return v;
    for (int shift = 0; *p < e && shift < 28; shift += 7) {
        v += (long)(**p & 127) << shift;
        if (!(*(*p)++ & 128)) return v;
    }
    return -1;
}

static int q_hstr(const unsigned char **p, const unsigned char *e, char *out, size_t cap) {
    if (*p >= e) return 0;
    int huffman = **p & 128;
    long n = q_hint(p, e, 7);
    if (n < 0 || n > e - *p) return 0;
    size_t len = 0;
    if (!huffman) {
        len = (size_t)n < cap - 1 ? (size_t)n : cap - 1;
        memcpy(out, *p, len);
    } else {
        unsigned code = 0;
        int bits = 0;
        for (long i = 0; i < n * 8; i++) {
            code = code << 1 | (unsigned)((*p)[i / 8] >> (7 - i % 8) & 1), bits++;
            int k = 0;
            while (k < 257 && !(q_hlen[k] == bits && q_hcode[k] == code)) k++;
            if (k == 256) return 0;
            if (k < 256) {
                if (len < cap - 1) out[len++] = (char)k;
                code = 0, bits = 0;
            } else if (bits >= 30) return 0;
        }
    }
    out[len] = 0;
    *p += n;
    return 1;
}

/* A header block: the :path, :status, grpc-status and grpc-message it holds.
   An index past the static table names a dynamic entry, which we told the
   peer not to make. */
static int q_headers(QH2 *h, const unsigned char *p, const unsigned char *e) {
    while (p < e) {
        char name[128], value[256];
        int indexed = *p & 128, update = (*p & 0xe0) == 0x20;
        if (update) {
            if (q_hint(&p, e, 5) < 0) return 0;
            continue;
        }
        long i = q_hint(&p, e, indexed ? 7 : *p & 64 ? 6 : 4);
        if (i < 0 || i > 61) return 0;
        if (indexed) {
            if (!i) return 0;
            snprintf(name, sizeof name, "%.127s", q_sname[i]), snprintf(value, sizeof value, "%.255s", q_svalue[i] ? q_svalue[i] : "");
        } else {
            if (i) snprintf(name, sizeof name, "%s", q_sname[i]);
            else if (!q_hstr(&p, e, name, sizeof name)) return 0;
            if (!q_hstr(&p, e, value, sizeof value)) return 0;
        }
        if (!strcmp(name, ":path")) snprintf(h->path, sizeof h->path, "%.127s", value);
        else if (!strcmp(name, ":status")) h->status = atoi(value);
        else if (!strcmp(name, "grpc-status")) h->grpc_status = atoi(value);
        else if (!strcmp(name, "grpc-message")) snprintf(h->grpc_message, sizeof h->grpc_message, "%.199s", value);
    }
    return 1;
}

/* One frame from the peer, taken into h; 0 where the connection ends. */
static int q_pump(QH2 *h) {
    unsigned char head[9];
    if (!q_readn(h->fd, head, 9)) return 0;
    size_t n = (size_t)head[0] << 16 | (size_t)head[1] << 8 | head[2];
    int type = head[3], flags = head[4];
    unsigned stream = ((unsigned)head[5] & 0x7f) << 24 | (unsigned)head[6] << 16 | (unsigned)head[7] << 8 | head[8];
    if (n > 1 << 20) return 0;
    unsigned char *base = cli_alloc(n + 1), *p = base, *e = p + n;
    if (!q_readn(h->fd, p, n)) return 0;
    if ((type == 0 || type == 1) && flags & 8) {   /* padded */
        if (!n || *p >= n) return 0;
        e -= *p, p++;
    }
    switch (type) {
    case 0:   /* DATA */
        if (stream == h->stream) put(&h->data, (char *)p, (size_t)(e - p)), h->ended |= flags & 1;
        break;
    case 1:   /* HEADERS */
        if (!(flags & 4)) return 0;   /* a header block in pieces */
        if (flags & 32) p += 5;
        if (p > e) return 0;
        if (stream != h->stream && !(stream & 1)) break;
        if (stream != h->stream) {   /* a request's first headers */
            h->stream = stream, h->stream_win = h->init_win, h->ended = h->replied = h->done = 0;
            h->data.n = 0, h->path[0] = 0;
        }
        if (!q_headers(h, p, e)) return 0;
        h->ended |= flags & 1;
        break;
    case 3: if (stream == h->stream) h->ended = 2; break;   /* RST_STREAM */
    case 4:   /* SETTINGS */
        if (flags & 1) break;
        for (const unsigned char *s = p; s + 6 <= e; s += 6) {
            unsigned long v = (unsigned long)s[2] << 24 | (unsigned long)s[3] << 16 | (unsigned long)s[4] << 8 | s[5];
            if (s[1] == 4) h->stream_win += (long)v - h->init_win, h->init_win = (long)v;
            else if (s[1] == 5 && v >= 16384 && v < 1 << 24) h->max_frame = v;
        }
        if (!q_frame(h, 4, 1, 0, NULL, 0)) return 0;
        break;
    case 6: if (!(flags & 1) && !q_frame(h, 6, 1, 0, p, (size_t)(e - p))) return 0; break;   /* PING */
    case 7: return 0;   /* GOAWAY */
    case 8:   /* WINDOW_UPDATE */
        if (e - p == 4) {
            long add = (long)(((unsigned)p[0] & 0x7f) << 24 | (unsigned)p[1] << 16 | (unsigned)p[2] << 8 | p[3]);
            if (!stream) h->conn_win += add;
            else if (stream == h->stream) h->stream_win += add;
        }
        break;
    case 9: return 0;   /* CONTINUATION */
    }
    q_free(base);
    return 1;
}

/* A header block: the literal fields, each without indexing and not coded. */
static void q_literal(CliBuf *b, const char *name, const char *value) {
    char head[2] = {0, (char)strlen(name)};
    put(b, head, 2), put_string(b, name);
    head[0] = (char)strlen(value), put(b, head, 1), put_string(b, value);
}

/* DATA, held until the peer's windows have room. */
static int q_data(QH2 *h, const char *p, size_t n, int end) {
    for (;;) {
        long room = h->conn_win < h->stream_win ? h->conn_win : h->stream_win;
        size_t k = n < h->max_frame ? n : h->max_frame;
        if (room < (long)k) k = room > 0 ? (size_t)room : 0;
        if (k || !n) {
            int last = end && k == n;
            if (!q_frame(h, 0, last, h->stream, p, k)) return 0;
            h->conn_win -= (long)k, h->stream_win -= (long)k, p += k, n -= k;
            if (!n) return 1;
            continue;
        }
        if (!q_pump(h)) return 0;
        if (h->ended == 2) return 0;
    }
}

/* A message of gRPC: a flag, its length, its bytes. */
static int q_message(QH2 *h, const char *p, size_t n, int end) {
    char head[5] = {0, (char)(n >> 24), (char)(n >> 16), (char)(n >> 8), (char)n};
    CliBuf b = {0};
    put(&b, head, 5), put(&b, p, n);
    int ok = q_data(h, b.s, b.n, end);
    q_free(b.s);
    return ok;
}

/* The response's headers, once, and its trailers: the status with its message. */
static int q_reply(QH2 *h) {
    if (h->replied) return 1;
    static const unsigned char fields[] = {0x88, 0x0f, 0x10, 16, 'a', 'p', 'p', 'l', 'i', 'c', 'a', 't', 'i', 'o', 'n', '/', 'g', 'r', 'p', 'c'};
    h->replied = 1;
    return q_frame(h, 1, 4, h->stream, fields, sizeof fields);
}

static int q_finish(QH2 *h, int status, const char *message) {
    if (h->done) return 1;
    CliBuf b = {0};
    char code[12];
    if (!h->replied) put(&b, "\x88", 1);   /* no messages: the headers and trailers are one block */
    snprintf(code, sizeof code, "%d", status);
    q_literal(&b, "grpc-status", code);
    if (message) q_literal(&b, "grpc-message", message);
    h->replied = h->done = 1;
    int ok = q_frame(h, 1, 5, h->stream, b.s, b.n);
    q_free(b.s);
    return ok;
}

/* The next message of the stream's DATA, in *m and *n, or 0 where it is not all here. */
static int q_take(QH2 *h, CliBuf *m) {
    if (h->data.n < 5) return 0;
    const unsigned char *s = (unsigned char *)h->data.s;
    size_t n = (size_t)s[1] << 24 | (size_t)s[2] << 16 | (size_t)s[3] << 8 | s[4];
    if (h->data.n < 5 + n) return 0;
    m->n = 0, put(m, h->data.s + 5, n);
    memmove(h->data.s, h->data.s + 5 + n, h->data.n - 5 - n), h->data.n -= 5 + n;
    return 1;
}

/* Protocol buffers: a field's number and wire type, varints, and the fields of a message. */
static int q_varint(const unsigned char **p, const unsigned char *e, unsigned long *v) {
    *v = 0;
    for (int shift = 0; *p < e && shift < 64; shift += 7) {
        *v |= (unsigned long)(**p & 127) << shift;
        if (!(*(*p)++ & 128)) return 1;
    }
    return 0;
}

/* The next field of [*p, e): its number, and the varint or the bytes. */
static int q_field(const unsigned char **p, const unsigned char *e, unsigned long *num, unsigned long *v, const unsigned char **bytes) {
    unsigned long tag;
    if (!q_varint(p, e, &tag)) return 0;
    *num = tag >> 3, *bytes = NULL;
    if ((tag & 7) == 0) return q_varint(p, e, v);
    if ((tag & 7) != 2 || !q_varint(p, e, v) || *v > (unsigned long)(e - *p)) return 0;
    *bytes = *p, *p += *v;
    return 1;
}

static void q_put_varint(CliBuf *b, unsigned long v) {
    do {
        char c = (char)(v & 127);
        v >>= 7;
        if (v) c |= (char)128;
        put(b, &c, 1);
    } while (v);
}

static void q_put_bytes(CliBuf *b, int num, const char *s, size_t n) {
    q_put_varint(b, (unsigned long)num << 3 | 2), q_put_varint(b, n), put(b, s, n);
}

/* What reflection says of Apalache's service, for Quint to build its client:
   the file that declares shai.cmdExecutor.CmdExecutor (a run and a ping), as
   Apalache's server describes it. */
static const unsigned char q_service[] = {
    0x0a, 0x11, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f, 0x72, 0x2e, 0x70, 0x72,
    0x6f, 0x74, 0x6f, 0x12, 0x10, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65,
    0x63, 0x75, 0x74, 0x6f, 0x72, 0x22, 0x0d, 0x0a, 0x0b, 0x50, 0x69, 0x6e, 0x67, 0x52, 0x65, 0x71,
    0x75, 0x65, 0x73, 0x74, 0x22, 0x0e, 0x0a, 0x0c, 0x50, 0x6f, 0x6e, 0x67, 0x52, 0x65, 0x73, 0x70,
    0x6f, 0x6e, 0x73, 0x65, 0x22, 0x64, 0x0a, 0x0a, 0x43, 0x6d, 0x64, 0x52, 0x65, 0x71, 0x75, 0x65,
    0x73, 0x74, 0x12, 0x31, 0x0a, 0x03, 0x63, 0x6d, 0x64, 0x18, 0x01, 0x20, 0x01, 0x28, 0x0e, 0x32,
    0x15, 0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74,
    0x6f, 0x72, 0x2e, 0x43, 0x6d, 0x64, 0x42, 0x08, 0xe2, 0x3f, 0x05, 0x12, 0x03, 0x63, 0x6d, 0x64,
    0x52, 0x03, 0x63, 0x6d, 0x64, 0x12, 0x23, 0x0a, 0x06, 0x63, 0x6f, 0x6e, 0x66, 0x69, 0x67, 0x18,
    0x02, 0x20, 0x01, 0x28, 0x09, 0x42, 0x0b, 0xe2, 0x3f, 0x08, 0x12, 0x06, 0x63, 0x6f, 0x6e, 0x66,
    0x69, 0x67, 0x52, 0x06, 0x63, 0x6f, 0x6e, 0x66, 0x69, 0x67, 0x22, 0x77, 0x0a, 0x08, 0x43, 0x6d,
    0x64, 0x45, 0x72, 0x72, 0x6f, 0x72, 0x12, 0x4c, 0x0a, 0x09, 0x65, 0x72, 0x72, 0x6f, 0x72, 0x54,
    0x79, 0x70, 0x65, 0x18, 0x01, 0x20, 0x01, 0x28, 0x0e, 0x32, 0x1e, 0x2e, 0x73, 0x68, 0x61, 0x69,
    0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f, 0x72, 0x2e, 0x43, 0x6d, 0x64,
    0x45, 0x72, 0x72, 0x6f, 0x72, 0x54, 0x79, 0x70, 0x65, 0x42, 0x0e, 0xe2, 0x3f, 0x0b, 0x12, 0x09,
    0x65, 0x72, 0x72, 0x6f, 0x72, 0x54, 0x79, 0x70, 0x65, 0x52, 0x09, 0x65, 0x72, 0x72, 0x6f, 0x72,
    0x54, 0x79, 0x70, 0x65, 0x12, 0x1d, 0x0a, 0x04, 0x64, 0x61, 0x74, 0x61, 0x18, 0x02, 0x20, 0x01,
    0x28, 0x09, 0x42, 0x09, 0xe2, 0x3f, 0x06, 0x12, 0x04, 0x64, 0x61, 0x74, 0x61, 0x52, 0x04, 0x64,
    0x61, 0x74, 0x61, 0x22, 0x87, 0x01, 0x0a, 0x0b, 0x43, 0x6d, 0x64, 0x52, 0x65, 0x73, 0x70, 0x6f,
    0x6e, 0x73, 0x65, 0x12, 0x28, 0x0a, 0x07, 0x73, 0x75, 0x63, 0x63, 0x65, 0x73, 0x73, 0x18, 0x01,
    0x20, 0x01, 0x28, 0x09, 0x42, 0x0c, 0xe2, 0x3f, 0x09, 0x12, 0x07, 0x73, 0x75, 0x63, 0x63, 0x65,
    0x73, 0x73, 0x48, 0x00, 0x52, 0x07, 0x73, 0x75, 0x63, 0x63, 0x65, 0x73, 0x73, 0x12, 0x44, 0x0a,
    0x07, 0x66, 0x61, 0x69, 0x6c, 0x75, 0x72, 0x65, 0x18, 0x02, 0x20, 0x01, 0x28, 0x0b, 0x32, 0x1a,
    0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f,
    0x72, 0x2e, 0x43, 0x6d, 0x64, 0x45, 0x72, 0x72, 0x6f, 0x72, 0x42, 0x0c, 0xe2, 0x3f, 0x09, 0x12,
    0x07, 0x66, 0x61, 0x69, 0x6c, 0x75, 0x72, 0x65, 0x48, 0x00, 0x52, 0x07, 0x66, 0x61, 0x69, 0x6c,
    0x75, 0x72, 0x65, 0x42, 0x08, 0x0a, 0x06, 0x72, 0x65, 0x73, 0x75, 0x6c, 0x74, 0x2a, 0x65, 0x0a,
    0x03, 0x43, 0x6d, 0x64, 0x12, 0x15, 0x0a, 0x05, 0x50, 0x41, 0x52, 0x53, 0x45, 0x10, 0x00, 0x1a,
    0x0a, 0xe2, 0x3f, 0x07, 0x12, 0x05, 0x50, 0x41, 0x52, 0x53, 0x45, 0x12, 0x15, 0x0a, 0x05, 0x43,
    0x48, 0x45, 0x43, 0x4b, 0x10, 0x01, 0x1a, 0x0a, 0xe2, 0x3f, 0x07, 0x12, 0x05, 0x43, 0x48, 0x45,
    0x43, 0x4b, 0x12, 0x1d, 0x0a, 0x09, 0x54, 0x59, 0x50, 0x45, 0x43, 0x48, 0x45, 0x43, 0x4b, 0x10,
    0x03, 0x1a, 0x0e, 0xe2, 0x3f, 0x0b, 0x12, 0x09, 0x54, 0x59, 0x50, 0x45, 0x43, 0x48, 0x45, 0x43,
    0x4b, 0x12, 0x11, 0x0a, 0x03, 0x54, 0x4c, 0x41, 0x10, 0x04, 0x1a, 0x08, 0xe2, 0x3f, 0x05, 0x12,
    0x03, 0x54, 0x4c, 0x41, 0x2a, 0x54, 0x0a, 0x0c, 0x43, 0x6d, 0x64, 0x45, 0x72, 0x72, 0x6f, 0x72,
    0x54, 0x79, 0x70, 0x65, 0x12, 0x23, 0x0a, 0x0c, 0x50, 0x41, 0x53, 0x53, 0x5f, 0x46, 0x41, 0x49,
    0x4c, 0x55, 0x52, 0x45, 0x10, 0x00, 0x1a, 0x11, 0xe2, 0x3f, 0x0e, 0x12, 0x0c, 0x50, 0x41, 0x53,
    0x53, 0x5f, 0x46, 0x41, 0x49, 0x4c, 0x55, 0x52, 0x45, 0x12, 0x1f, 0x0a, 0x0a, 0x55, 0x4e, 0x45,
    0x58, 0x50, 0x45, 0x43, 0x54, 0x45, 0x44, 0x10, 0x01, 0x1a, 0x0f, 0xe2, 0x3f, 0x0c, 0x12, 0x0a,
    0x55, 0x4e, 0x45, 0x58, 0x50, 0x45, 0x43, 0x54, 0x45, 0x44, 0x32, 0x98, 0x01, 0x0a, 0x0b, 0x43,
    0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f, 0x72, 0x12, 0x42, 0x0a, 0x03, 0x72, 0x75,
    0x6e, 0x12, 0x1c, 0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63,
    0x75, 0x74, 0x6f, 0x72, 0x2e, 0x43, 0x6d, 0x64, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x1a,
    0x1d, 0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74,
    0x6f, 0x72, 0x2e, 0x43, 0x6d, 0x64, 0x52, 0x65, 0x73, 0x70, 0x6f, 0x6e, 0x73, 0x65, 0x12, 0x45,
    0x0a, 0x04, 0x70, 0x69, 0x6e, 0x67, 0x12, 0x1d, 0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d,
    0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f, 0x72, 0x2e, 0x50, 0x69, 0x6e, 0x67, 0x52, 0x65,
    0x71, 0x75, 0x65, 0x73, 0x74, 0x1a, 0x1e, 0x2e, 0x73, 0x68, 0x61, 0x69, 0x2e, 0x63, 0x6d, 0x64,
    0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f, 0x72, 0x2e, 0x50, 0x6f, 0x6e, 0x67, 0x52, 0x65, 0x73,
    0x70, 0x6f, 0x6e, 0x73, 0x65, 0x42, 0x37, 0x0a, 0x1b, 0x61, 0x74, 0x2e, 0x66, 0x6f, 0x72, 0x73,
    0x79, 0x74, 0x65, 0x2e, 0x61, 0x70, 0x61, 0x6c, 0x61, 0x63, 0x68, 0x65, 0x2e, 0x73, 0x68, 0x61,
    0x69, 0x2e, 0x76, 0x31, 0x42, 0x10, 0x43, 0x6d, 0x64, 0x45, 0x78, 0x65, 0x63, 0x75, 0x74, 0x6f,
    0x72, 0x50, 0x72, 0x6f, 0x74, 0x6f, 0x50, 0x01, 0xa2, 0x02, 0x03, 0x54, 0x45, 0x50, 0x62, 0x06,
    0x70, 0x72, 0x6f, 0x74, 0x6f, 0x33,
};

static const char *const q_service_name = "shai.cmdExecutor.CmdExecutor";

/* One request of the reflection stream, answered: the services we serve, or
   the file that declares the service. */
static void q_reflect(QH2 *h, const CliBuf *m) {
    const unsigned char *p = (unsigned char *)m->s, *e = p + m->n;
    unsigned long num, v;
    const unsigned char *bytes;
    CliBuf r = {0}, in = {0};
    while (q_field(&p, e, &num, &v, &bytes)) {
        if (num == 7) {
            static const char *const names[] = {"grpc.reflection.v1alpha.ServerReflection", "shai.transExplorer.TransExplorer", "shai.cmdExecutor.CmdExecutor"};
            for (int i = 0; i < 3; i++) {
                CliBuf s = {0};
                q_put_bytes(&s, 1, names[i], strlen(names[i])), q_put_bytes(&in, 1, s.s, s.n);
                q_free(s.s);
            }
            q_put_bytes(&r, 6, in.s, in.n);
        } else if ((num == 3 || num == 4) && bytes) {
            int ours = (size_t)v >= strlen("shai.cmdExecutor") && !strncmp((const char *)bytes, "shai.cmdExecutor", strlen("shai.cmdExecutor"));
            ours |= num == 3 && v == strlen("cmdExecutor.proto") && !memcmp(bytes, "cmdExecutor.proto", v);
            if (ours) q_put_bytes(&in, 1, (const char *)q_service, sizeof q_service), q_put_bytes(&r, 4, in.s, in.n);
            else {
                q_put_varint(&in, 1 << 3), q_put_varint(&in, 5);   /* NOT_FOUND */
                q_put_bytes(&in, 2, "Symbol not found.", 17), q_put_bytes(&r, 7, in.s, in.n);
            }
        }
        if (bytes && (num == 3 || num == 4 || num == 7)) break;
    }
    if (!r.n) q_put_bytes(&r, 7, "\x08\x0c\x12\x0bunsupported", 15);   /* UNIMPLEMENTED */
    q_reply(h), q_message(h, r.s, r.n, 0);
    q_free(r.s), q_free(in.s);
}

/* A call to Apalache's server at 127.0.0.1:port: the message the service
   takes, and what it answers in reply. */
static int q_call(int port, const char *method, const char *msg, size_t n, CliBuf *reply) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = {0};
    a.sin_family = AF_INET, a.sin_port = htons((unsigned short)port), a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (fd < 0 || connect(fd, (struct sockaddr *)&a, sizeof a)) {
        if (fd >= 0) close(fd);
        return 0;
    }
    QH2 h;
    q_h2_init(&h, fd);
    h.stream = 1;
    CliBuf b = {0};
    char path[96];
    snprintf(path, sizeof path, "/shai.cmdExecutor.CmdExecutor/%s", method);
    put(&b, "\x83\x86", 2);   /* :method POST, :scheme http: the pseudo-headers first */
    char field[100] = {4, (char)strlen(path)};   /* :path, by its name's index in the static table */
    memcpy(field + 2, path, strlen(path));
    put(&b, field, 2 + strlen(path));
    q_literal(&b, ":authority", "localhost");
    static const unsigned char type[] = {0x0f, 0x10, 16, 'a', 'p', 'p', 'l', 'i', 'c', 'a', 't', 'i', 'o', 'n', '/', 'g', 'r', 'p', 'c'};
    put(&b, (const char *)type, sizeof type);
    q_literal(&b, "te", "trailers");
    int ok = q_writen(fd, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", 24) && q_settings(&h) && q_frame(&h, 1, 4, 1, b.s, b.n) && q_message(&h, msg, n, 1);
    q_free(b.s);
    while (ok && !h.ended) ok = q_pump(&h);
    ok = ok && h.ended == 1 && h.status == 200 && !h.grpc_status;
    if (ok) ok = q_take(&h, reply);
    close(fd);
    q_free(h.data.s);
    return ok;
}

static pid_t q_apalache_pid, q_owner;
static const char *q_scratch;   /* the directory of the server, and of each check in it */
static int q_apalache_port;
static const char *q_self = "manyan";

static void q_stop(void) {
    if (q_owner != getpid()) return;
    if (q_apalache_pid > 0) kill(-q_apalache_pid, SIGTERM);   /* its group: the script that starts Java, and Java */
    q_apalache_pid = 0;
    bk_sweep();
}

/* Apalache's server, in a directory of its own, on a port it answers at. */
static void q_apalache_start(const char *dir, const char *version) {
    BkChecker c = bk_resolve("", "apalache", version, 1);
    int s = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = {0};
    socklen_t len = sizeof a;
    a.sin_family = AF_INET, a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (s < 0 || bind(s, (struct sockaddr *)&a, sizeof a) || getsockname(s, (struct sockaddr *)&a, &len)) bk_die("cannot find a port for Apalache's server");
    q_apalache_port = ntohs(a.sin_port);
    close(s);
    (void)fflush(NULL);
    q_apalache_pid = fork();
    if (!q_apalache_pid) {
        int null = open("/dev/null", O_WRONLY);
        setpgid(0, 0);
        if (chdir(dir) || null < 0) _exit(MANYAN_ERROR);
        dup2(null, 1), dup2(null, 2);
        execl(tl_cat("%s/apalache/bin/apalache", c.where), "apalache", "server", tl_cat("--port=%d", q_apalache_port), (char *)NULL);
        _exit(MANYAN_ERROR);
    }
    fprintf(stderr, "manyan: running apalache %s as the server for Quint's requests\n", c.version);
    for (int i = 0; i < 600; i++) {   /* 2 minutes */
        CliBuf r = {0};
        int up = q_call(q_apalache_port, "ping", "", 0, &r);
        q_free(r.s);
        if (up) return;
        int status;
        if (waitpid(q_apalache_pid, &status, WNOHANG) > 0) break;
        usleep(200000);
    }
    q_apalache_pid = 0;
    bk_die("apalache's server did not start");
}

/* A process's status, and all it wrote: argv run in dir. */
static int q_exec(char **argv, const char *dir, CliBuf *out) {
    int fd[2];
    if (pipe(fd)) return -1;
    (void)fflush(NULL);
    pid_t pid = fork();
    if (!pid) {
        signal(SIGCHLD, SIG_DFL);
        dup2(fd[1], 1), dup2(fd[1], 2), close(fd[0]), close(fd[1]);
        if (!chdir(dir)) execv(argv[0], argv);
        _exit(MANYAN_ERROR);
    }
    close(fd[1]);
    char chunk[4096];
    for (ssize_t got; (got = read(fd[0], chunk, sizeof chunk)) != 0;) {
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) break;
        put(out, chunk, (size_t)got);
    }
    close(fd[0]);
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) < 0) return MANYAN_ERROR;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
}

/* The types Apalache's TLA+ gives the variables, in its comments: what tells
   a sequence of TLC's text (<<...>>) from a tuple, and a function from a
   record ([x |-> 1]). kind: i, b, s the scalars, S a set, Q a sequence, F a
   function, R a record, T a tuple, V a variant (Tag(T) | ...), ? any other. */
typedef struct QType { char kind; int n; struct QType **sub; char **name; } QType;

static QType *q_any(char kind) {
    QType *t = cli_calloc(1, sizeof *t);
    t->kind = kind;
    return t;
}

static void q_skip(const char **p) { *p += strspn(*p, " \n"); }

static int q_word(const char **p, const char *word) {
    size_t n = strlen(word);
    q_skip(p);
    if (strncmp(*p, word, n) || (isalpha((unsigned char)word[n - 1]) && (isalnum((unsigned char)(*p)[n]) || (*p)[n] == '_'))) return 0;
    *p += n;
    return 1;
}

static QType *q_type(const char **p) {
    QType *t;
    int set;
    q_skip(p);
    if (q_word(p, "Int")) t = q_any('i');
    else if (q_word(p, "Bool")) t = q_any('b');
    else if (q_word(p, "Str")) t = q_any('s');
    else if ((set = q_word(p, "Set(")) || q_word(p, "Seq(")) {
        t = q_any(set ? 'S' : 'Q');
        t->sub = cli_alloc(sizeof *t->sub), t->sub[t->n++] = q_type(p);
        q_word(p, ")");
    } else if (q_word(p, "(")) {
        t = q_type(p);
        q_word(p, ")");
    } else if (q_word(p, "{")) {
        t = q_any('R');
        for (q_skip(p); **p && **p != '}'; q_skip(p)) {
            size_t k = strspn(*p, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
            if (!k) break;
            t->name = cli_realloc(t->name, sizeof *t->name * (size_t)(t->n + 1)), t->sub = cli_realloc(t->sub, sizeof *t->sub * (size_t)(t->n + 1));
            t->name[t->n] = cli_strndup(*p, k), *p += k;
            q_word(p, ":");
            t->sub[t->n++] = q_type(p);
            q_word(p, ",");
        }
        q_word(p, "}");
    } else if (q_word(p, "<<")) {
        t = q_any('T');
        for (q_skip(p); **p && strncmp(*p, ">>", 2); q_skip(p)) {
            t->sub = cli_realloc(t->sub, sizeof *t->sub * (size_t)(t->n + 1));
            t->sub[t->n++] = q_type(p);
            q_word(p, ",");
        }
        q_word(p, ">>");
    } else {
        size_t k = strspn(*p, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
        t = q_any(k && (*p)[k] == '(' ? 'V' : '?');
        for (; t->kind == 'V' && k && (*p)[k] == '('; q_skip(p)) {   /* Tag(T) | Tag(T) ... */
            t->name = cli_realloc(t->name, sizeof *t->name * (size_t)(t->n + 1)), t->sub = cli_realloc(t->sub, sizeof *t->sub * (size_t)(t->n + 1));
            t->name[t->n] = cli_strndup(*p, k), *p += k + 1;
            t->sub[t->n++] = q_type(p);
            q_word(p, ")");
            if (!q_word(p, "|")) break;
            q_skip(p), k = strspn(*p, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
        }
        if (t->kind == '?') *p += k;
    }
    if (q_word(p, "->")) {   /* a function from t */
        QType *f = q_any('F');
        f->sub = cli_alloc(sizeof *f->sub * 2), f->sub[0] = t, f->sub[1] = q_type(p), f->n = 2;
        return f;
    }
    return t;
}

/* The type of the variable name in the module's text: its comment's @type. */
static QType *q_variable(const char *tla, const char *name) {
    size_t n = strlen(name);
    for (const char *v = tla; (v = strstr(v, "VARIABLE")); v += 8) {
        const char *at = strstr(v, "@type:"), *end = at ? strstr(at, "*)") : NULL;
        if (!end) break;
        const char *id = end + 2 + strspn(end + 2, " \n");
        if (!strncmp(id, name, n) && !strchr("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_", id[n] ? id[n] : ' ')) {
            at += 6;
            return q_type(&at);
        }
    }
    return q_any('?');
}

static QType *q_sub(const QType *t, int i) { return t && i < t->n ? t->sub[i] : q_any('?'); }

/* A TLA+ value as TLC writes it, in ITF, as the type of the variable has it: Quint's
   lists are arrays, its tuples #tup, its sets #set and its maps #map. */
static int q_value(const char **p, CliBuf *o, const QType *t) {
    while (**p == ' ') (*p)++;
    const char *s = *p;
    char kind = t ? t->kind : '?';
    if (!strncmp(s, "<<", 2) || *s == '{') {
        int tuple = *s == '<';
        const char *open = tuple ? (kind == 'Q' ? "[" : kind == 'F' ? "{\"#map\":[" : "{\"#tup\":[") : "{\"#set\":[";
        put_string(o, open), *p += tuple ? 2 : 1;
        for (int i = 0;; i++) {
            while (**p == ' ') (*p)++;
            if (tuple ? !strncmp(*p, ">>", 2) : **p == '}') break;
            if (i) {
                if (**p != ',') return 0;
                put_string(o, ","), (*p)++;
            }
            if (tuple && kind == 'F') {   /* a function on 1..n, as TLC writes it */
                put_format(o, "[{\"#bigint\":\"%d\"},", i + 1);
                if (!q_value(p, o, q_sub(t, 1))) return 0;
                put_string(o, "]");
            } else if (!q_value(p, o, kind == 'T' && tuple ? q_sub(t, i) : q_sub(t, 0))) return 0;
        }
        put_string(o, !tuple ? "]}" : kind == 'Q' ? "]" : "]}"), *p += tuple ? 2 : 1;
        return 1;
    }
    if (*s == '[' && kind == 'V') {   /* Manyan's Variant: a record of one field, named by its tag */
        const char *name = s + 1;
        size_t n = strspn(name, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
        const QType *alt = q_any('?');
        for (int k = 0; k < t->n; k++) if (strlen(t->name[k]) == n && !strncmp(t->name[k], name, n)) alt = t->sub[k];
        if (!n || strncmp(name + n + strspn(name + n, " "), "|->", 3)) return 0;
        put_string(o, "{\"tag\":"), put_json_bytes(o, name, n), put_string(o, ",\"value\":");
        *p = name + n + strspn(name + n, " ") + 3;
        if (!q_value(p, o, alt)) return 0;
        *p += strspn(*p, " ");
        if (**p != ']') return 0;
        put_string(o, "}"), (*p)++;
        return 1;
    }
    if (*s == '[') {
        int map = kind == 'F';
        put_string(o, map ? "{\"#map\":[" : "{"), (*p)++;
        for (int i = 0;; i++) {
            while (**p == ' ') (*p)++;
            if (**p == ']') break;
            if (i) {
                if (**p != ',') return 0;
                put_string(o, ","), (*p)++, *p += strspn(*p, " ");
            }
            const char *name = *p;
            size_t n = strspn(name, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
            if (!n || strncmp(name + n + strspn(name + n, " "), "|->", 3)) return 0;
            const QType *field = kind == 'R' ? q_any('?') : q_sub(t, 1);
            for (int k = 0; kind == 'R' && k < t->n; k++) if (strlen(t->name[k]) == n && !strncmp(t->name[k], name, n)) field = t->sub[k];
            if (map) put_string(o, "[");
            put_json_bytes(o, name, n), put_string(o, map ? "," : ":");
            *p = name + n + strspn(name + n, " ") + 3;
            if (!q_value(p, o, field)) return 0;
            if (map) put_string(o, "]");
        }
        put_string(o, map ? "]}" : "}"), (*p)++;
        return 1;
    }
    if (*s == '(') {
        put_string(o, "{\"#map\":["), (*p)++;
        for (int first = 1;; first = 0) {
            put_string(o, first ? "[" : ",[");
            if (!q_value(p, o, q_sub(t, 0))) return 0;
            while (**p == ' ') (*p)++;
            if (strncmp(*p, ":>", 2)) return 0;
            *p += 2, put_string(o, ",");
            if (!q_value(p, o, q_sub(t, 1))) return 0;
            put_string(o, "]");
            while (**p == ' ') (*p)++;
            if (strncmp(*p, "@@", 2)) break;
            *p += 2;
        }
        if (**p != ')') return 0;
        put_string(o, "]}"), (*p)++;
        return 1;
    }
    if (*s == '"') {
        const char *e = s + 1;
        while (*e && *e != '"') e += *e == '\\' && e[1] ? 2 : 1;
        if (*e != '"') return 0;
        put_json_bytes(o, s + 1, (size_t)(e - s - 1));
        *p = e + 1;
        return 1;
    }
    if (isdigit((unsigned char)*s) || (*s == '-' && isdigit((unsigned char)s[1]))) {
        size_t n = 1 + strspn(s + 1, "0123456789");
        put_string(o, "{\"#bigint\":\""), put(o, s, n), put_string(o, "\"}"), *p = s + n;
        return 1;
    }
    size_t n = strspn(s, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
    if (!n) return 0;
    if (n == 4 && !strncmp(s, "TRUE", 4)) put_string(o, "true");
    else if (n == 5 && !strncmp(s, "FALSE", 5)) put_string(o, "false");
    else put_json_bytes(o, s, n);   /* a model value */
    *p = s + n;
    return 1;
}

/* The counterexample in a checker's report, as ITF: its states, each a line
   "State N:" (or the one that names the initial state) and the "name = value"
   lines to the blank line, a stuttering state as the one before it, and
   the state a lasso returns to. 0 where the report has no trace or one it
   cannot read. */
static int q_itf(const char *text, const char *tla, CliBuf *o) {
    CliBuf states = {0}, vars = {0}, last = {0};
    int n = 0, loop = -1;
    for (const char *line = text; line && *line;) {
        const char *next = strchr(line, '\n'), *stop = next ? next : line + strlen(line);
        int state = !strncmp(line, "State ", 6) && isdigit((unsigned char)line[6]);
        int initial = !state && !strncmp(line, "Error: ", 7) && stop - line > 28 && !memcmp(stop - 21, "by the initial state:", 21);
        if (!state && !initial) {
            if (!strncmp(line, "Back to state ", 14)) loop = atoi(line + 14) - 1;
            line = next ? next + 1 : NULL;
            continue;
        }
        if (n) put_string(&states, "},");
        put_format(&states, "{\"#meta\":{\"index\":%d}", n++);
        const char *stuttering = state ? strstr(line, "Stuttering") : NULL;
        int stutter = stuttering && stuttering < stop;
        if (stutter) {
            put(&states, last.s, last.n), loop = n - 2;
            line = next ? next + 1 : NULL;
            continue;
        }
        last.n = 0;
        for (line = next ? next + 1 : NULL; line; line = next ? next + 1 : NULL) {
            next = strchr(line, '\n');
            const char *name = line + (!strncmp(line, "/\\ ", 3) ? 3 : 0), *end = name + strspn(name, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
            if (end == name || strncmp(end, " = ", 3)) break;   /* a blank line or the next state */
            const char *v = end + 3;
            CliBuf value = {0}, field = {0};
            char *var = cli_strndup(name, (size_t)(end - name));
            if (!q_value(&v, &value, q_variable(tla, var))) return 0;
            put_string(&field, ","), put_json_bytes(&field, name, (size_t)(end - name)), put_string(&field, ":"), put(&field, value.s, value.n);
            put(&states, field.s, field.n), put(&last, field.s, field.n);
            q_free(value.s), q_free(field.s);
            if (n == 1) put_format(&vars, "%s\"%.*s\"", vars.n ? "," : "", (int)(end - name), name);
        }
    }
    if (!n) return 0;
    put_string(o, "{\"#meta\":{\"format\":\"ITF\",\"format-description\":\"https://apalache-mc.org/docs/adr/015adr-trace.html\",\"description\":\"Created by Manyan\"},\"vars\":[");
    put(o, vars.s, vars.n), put_string(o, "],\"states\":[");
    put(o, states.s, states.n), put_string(o, "}]");
    if (loop >= 0) put_format(o, ",\"loop\":%d", loop);
    put_string(o, "}");
    q_free(states.s), q_free(vars.s), q_free(last.s);
    return n;
}

/* CmdResponse: a success, or a failure of one of Apalache's two kinds. */
static void q_success(CliBuf *r, const char *json) { q_put_bytes(r, 1, json, strlen(json)); }
static void q_failure(CliBuf *r, int kind, const char *data) {
    CliBuf e = {0};
    if (kind) q_put_varint(&e, 1 << 3), q_put_varint(&e, (unsigned long)kind);
    q_put_bytes(&e, 2, data, strlen(data));
    q_put_bytes(r, 2, e.s, e.n);
    q_free(e.s);
}
static void q_refuse(CliBuf *r, const char *fmt, ...) {
    CliBuf m = {0};
    put_string(&m, "{\"msg\":");
    char text[400];
    va_list ap;
    va_start(ap, fmt), vsnprintf(text, sizeof text, fmt, ap), va_end(ap);
    put_json_string(&m, text), put_string(&m, "}");
    q_failure(r, 1, m.s);
    q_free(m.s);
}

/* A name of Quint's, as its TLA+ gives it: q::inv is q_inv. */
static char *q_name(const char *s) {
    char *t = cli_alloc(strlen(s) + 1), *w = t;
    for (; *s; s++) *w++ = *s == ':' && s[1] == ':' ? (s++, '_') : *s;
    return *w = 0, t;
}

/* Quint's model as an IR, and its definitions: a checker that reads TLA+ takes
   the initial states from a predicate, x = e, where Apalache takes x' := e.
   Quint rewrites the assignments of the definitions q::init uses, for TLC;
   so does q_init_predicate, on the IR it is sent. */
typedef struct { CliJson **v; int n; } QList;

static int q_in(const QList *l, const CliJson *j) {
    for (int i = 0; i < l->n; i++) if (l->v[i] == j) return 1;
    return 0;
}

static void q_add(QList *l, CliJson *j) {
    l->v = cli_realloc(l->v, sizeof *l->v * (size_t)(l->n + 1));
    l->v[l->n++] = j;
}

/* The definitions the expression e uses, and those they use, added to seen. */
static void q_reach(CliJson *e, const QList *defs, QList *seen) {
    if (!e || (e->kind != 'o' && e->kind != 'a')) return;
    const char *kind = e->kind == 'o' ? cli_json_str(e, "kind") : NULL, *name = NULL;
    if (kind && !strcmp(kind, "name")) name = cli_json_str(e, "name");
    else if (kind && !strcmp(kind, "app")) name = cli_json_str(e, "opcode");
    for (int i = 0; name && i < defs->n; i++) {
        const char *d = cli_json_str(defs->v[i], "name");
        if (d && !strcmp(d, name) && !q_in(seen, defs->v[i])) q_add(seen, defs->v[i]), q_reach(cli_json_get(defs->v[i], "expr"), defs, seen);
    }
    for (int i = 0; i < e->n; i++) q_reach(e->v[i], defs, seen);
}

/* Whether e assigns; with rewrite, assignments become equalities. */
static int q_assigns(CliJson *e, int rewrite) {
    if (!e || (e->kind != 'o' && e->kind != 'a')) return 0;
    const char *kind = e->kind == 'o' ? cli_json_str(e, "kind") : NULL, *opcode = kind && !strcmp(kind, "app") ? cli_json_str(e, "opcode") : NULL;
    int found = opcode && !strcmp(opcode, "assign");
    if (found && rewrite) {
        CliJson *o = cli_json_get(e, "opcode");
        o->s = cli_strdup("eq"), o->n = 2;
    }
    for (int i = 0; i < e->n; i++) found |= q_assigns(e->v[i], rewrite);
    return found;
}

/* NULL, or why the model's init cannot be a predicate. */
static const char *q_init_predicate(CliJson *source) {
    CliJson *content = cli_json_get(source, "content");
    if (!content || content->kind != 's') return "the request has no model";
    const char *text = content->s;
    CliJson *ir = cli_json_parse(&text, 0), *modules = cli_json_get(ir, "modules");
    QList defs = {0}, init = {0}, step = {0};
    for (int m = 0; modules && m < modules->n; m++) {
        CliJson *decls = cli_json_get(modules->v[m], "declarations");
        for (int i = 0; decls && i < decls->n; i++) {
            const char *kind = cli_json_str(decls->v[i], "kind");
            if (kind && !strcmp(kind, "def")) q_add(&defs, decls->v[i]);
        }
    }
    for (int i = 0; i < defs.n; i++) {
        const char *name = cli_json_str(defs.v[i], "name");
        if (name && !strcmp(name, "q::init")) q_add(&init, defs.v[i]), q_reach(cli_json_get(defs.v[i], "expr"), &defs, &init);
        if (name && !strcmp(name, "q::step")) q_add(&step, defs.v[i]), q_reach(cli_json_get(defs.v[i], "expr"), &defs, &step);
    }
    for (int i = 0; i < init.n; i++)
        if (q_in(&step, init.v[i]) && q_assigns(cli_json_get(init.v[i], "expr"), 0))
            return "an action is used both for init and for step, and so cannot be a predicate in TLA+: give init a copy of its own";
    for (int i = 0; i < init.n; i++) q_assigns(cli_json_get(init.v[i], "expr"), 1);
    CliBuf b = {0};
    cli_json_write(&b, ir);
    content->s = cli_strdup(b.s), content->n = (int)b.n;
    q_free(b.s);
    return NULL;
}

/* A CHECK of Quint's model, for a checker that reads TLA+ and a .cfg: the
   model's TLA+ from Apalache's server, the .cfg Quint writes for TLC, the
   depth Quint's Apalache stops at, and the checker's report as Apalache's. */
static void q_check(const char *backend, CliJson *request, const char *dir, CliBuf *r) {
    CliJson *checker = cli_json_get(request, "checker"), *source = cli_json_get(request, "source");
    static const char *const known[] = {"length", "init", "next", "inv", "temporal", "no-deadlock", "tuning"};
    for (int i = 0; checker && i < checker->n; i++) {
        int k = 0;
        while (k < 7 && strcmp(checker->keys[i]->s, known[k])) k++;
        if (k == 7) { q_refuse(r, "%s has no counterpart of the checker option %s; nothing was run", backend, checker->keys[i]->s); return; }
    }
    for (int i = 0; i < request->n; i++)
        if (strcmp(request->keys[i]->s, "source") && strcmp(request->keys[i]->s, "checker"))
            { q_refuse(r, "%s has no counterpart of the request's %s; nothing was run", backend, request->keys[i]->s); return; }
    CliJson *tuning = cli_json_get(checker, "tuning");
    int simulate = 0;   /* --random-transitions: random behaviors, not all of them */
    for (int i = 0; tuning && i < tuning->n; i++) {
        const char *value = tuning->v[i]->kind == 's' ? tuning->v[i]->s : "";
        if (strcmp(tuning->keys[i]->s, "search.simulation") || (strcmp(value, "true") && strcmp(value, "false")))
            { q_refuse(r, "%s has no counterpart of the tuning option %s (--apalache-config); nothing was run", backend, tuning->keys[i]->s); return; }
        simulate = !strcmp(value, "true");
    }
    const char *why = q_init_predicate(source);
    if (why) { q_refuse(r, "%s: %s; nothing was run", backend, why); return; }
    CliBuf tla = {0}, ask = {0};
    put_string(&ask, "\x08\x04"), put_string(&ask, "\x12");
    CliBuf config = {0};
    put_string(&config, "{\"source\":"), cli_json_write(&config, source), put_string(&config, "}");
    q_put_varint(&ask, config.n), put(&ask, config.s, config.n);
    CliBuf reply = {0};
    if (!q_call(q_apalache_port, "run", ask.s, ask.n, &reply)) { q_refuse(r, "apalache's server did not answer; nothing was run"); return; }
    const unsigned char *p = (unsigned char *)reply.s, *e = p + reply.n;
    unsigned long num, v;
    const unsigned char *bytes;
    if (!q_field(&p, e, &num, &v, &bytes) || num != 1 || !bytes) {   /* the server's failure goes back as it is */
        put(r, reply.s, reply.n);
        return;
    }
    CliBuf quoted = {0};   /* Apalache gives the TLA+ as a JSON string */
    put(&quoted, (const char *)bytes, v);
    const char *q = quoted.s;
    CliJson *text = cli_json_parse(&q, 0);
    if (!text || text->kind != 's') { q_refuse(r, "apalache's answer to TLA is not the TLA+ of a model"); return; }
    put(&tla, text->s, (size_t)text->n);
    const char *m = strstr(tla.s, "MODULE ");
    if (!m) { q_refuse(r, "apalache's TLA+ of the model has no module"); return; }
    m += 7;
    size_t mn = strspn(m, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_");
    char *module = cli_strndup(m, mn);
    /* the depth: Quint's Apalache stops after `length` steps, of length + 1 states */
    CliJson *length = cli_json_get(checker, "length");
    CliBuf spec = {0}, cfg = {0};
    const char *last = strstr(tla.s, "\n====");
    put(&spec, tla.s, last ? (size_t)(last - tla.s) + 1 : tla.n);
    if (length && length->kind == 'n') put_format(&spec, "\nq_depth == TLCGet(\"level\") <= %d\n\n", (int)length->num);
    put_string(&spec, "================================================================================\n");
    const char *init = cli_json_str(checker, "init"), *next = cli_json_str(checker, "next");
    put_format(&cfg, "INIT %s\nNEXT %s\n", q_name(init ? init : "q::init"), q_name(next ? next : "q::step"));
    if (length && length->kind == 'n') put_string(&cfg, "CONSTRAINT q_depth\n");
    CliJson *inv = cli_json_get(checker, "inv"), *temporal = cli_json_get(checker, "temporal");
    for (int i = 0; inv && i < inv->n; i++) if (inv->v[i]->kind != 's') { q_refuse(r, "an invariant of the request is not a name"); return; }
    for (int i = 0; temporal && i < temporal->n; i++) if (temporal->v[i]->kind != 's') { q_refuse(r, "a temporal property of the request is not a name"); return; }
    for (int i = 0; inv && i < inv->n; i++) put_format(&cfg, "INVARIANT %s\n", q_name(inv->v[i]->s));
    for (int i = 0; temporal && i < temporal->n; i++) put_format(&cfg, "PROPERTY %s\n", q_name(temporal->v[i]->s));
    CliJson *nodl = cli_json_get(checker, "no-deadlock");
    for (int i = 0; i < 2 && strcmp(backend, "manyan"); i++) {   /* the modules Quint's TLA+ extends, which a checker of TLC's family has not */
        const char *name = i ? "Variants" : "Apalache", *text = manyan_builtin_module(name);
        FILE *lib = text ? fopen(tl_cat("%s/%s.tla", dir, name), "w") : NULL;
        if (lib) fputs(text, lib), fclose(lib);
    }
    FILE *f = fopen(tl_cat("%s/%s.tla", dir, module), "w");
    if (f) fwrite(spec.s, 1, spec.n, f), fclose(f);
    FILE *g = fopen(tl_cat("%s/%s.cfg", dir, module), "w");
    if (g) fwrite(cfg.s, 1, cfg.n, g), fclose(g);
    if (!f || !g) { q_refuse(r, "cannot write the model in %s", dir); return; }
    const char *args[16];
    int n = 0;
    args[n++] = q_self;
    if (strcmp(backend, "manyan")) args[n++] = "-backend", args[n++] = backend;
    if (nodl && nodl->kind == 't') args[n++] = "-deadlock";
    if (simulate) args[n++] = "-simulate", args[n++] = "num=100", args[n++] = "-depth", args[n++] = tl_cat("%d", length && length->kind == 'n' ? (int)length->num : 10);
    args[n++] = "-noTE", args[n++] = "-config", args[n++] = tl_cat("%s.cfg", module), args[n++] = module, args[n] = NULL;
    CliBuf out = {0};
    int status = q_exec((char **)args, dir, &out);
    put_string(&out, "");
    if (!status) { q_success(r, "{}"); return; }
    CliBuf trace = {0}, data = {0};
    if ((status == 11 || status == 12 || status == 13) && q_itf(out.s, tla.s, &trace)) {
        put_format(&data, "{\"pass_name\":\"BoundedChecker\",\"error_data\":{\"checking_result\":\"%s\",\"counterexamples\":[", status == 11 ? "Deadlock" : "Error");
        put(&data, trace.s, trace.n), put_format(&data, "],\"nerrors\":1},\"exit_code\":%d}", status);
        { q_failure(r, 0, data.s); return; }
    }
    size_t from = out.n > 1500 ? out.n - 1500 : 0;
    q_refuse(r, "%s exited %d: %s", backend, status, out.s + from);
}

/* What the stream asked, answered. */
static void q_serve_stream(QH2 *h, const char *backend) {
    CliBuf m = {0};
    while (q_take(h, &m)) {
        if (!strcmp(h->path, "/grpc.reflection.v1alpha.ServerReflection/ServerReflectionInfo")) {
            q_reflect(h, &m);
            continue;
        }
        if (strcmp(h->path, "/shai.cmdExecutor.CmdExecutor/run") && strcmp(h->path, "/shai.cmdExecutor.CmdExecutor/ping")) {
            q_finish(h, 12, "unimplemented");
            break;
        }
        int ping = !strcmp(h->path, "/shai.cmdExecutor.CmdExecutor/ping");
        const unsigned char *p = (unsigned char *)m.s, *e = p + m.n;
        unsigned long num, v, cmd = 0;
        const unsigned char *bytes, *config = NULL;
        unsigned long config_n = 0;
        while (q_field(&p, e, &num, &v, &bytes)) {
            if (num == 1 && !bytes) cmd = v;
            else if (num == 2 && bytes) config = bytes, config_n = v;
        }
        CliBuf reply = {0};
        if (!ping && cmd == 1 && strcmp(backend, "apalache")) {
            CliBuf text = {0};
            put(&text, (const char *)config, config_n), put_string(&text, "");
            const char *t = text.s;
            CliJson *request = cli_json_parse(&t, 0);
            char dir[4096];
            snprintf(dir, sizeof dir, "%s/check-XXXXXX", q_scratch);
            if (!request || request->kind != 'o') q_refuse(&reply, "the request has no JSON config");
            else if (!mkdtemp(dir)) q_refuse(&reply, "cannot make a directory in %s", q_scratch);
            else q_check(backend, request, dir, &reply), cli_remove(dir);
            q_free(text.s);
        } else if (!q_call(q_apalache_port, ping ? "ping" : "run", m.s, m.n, &reply)) {
            q_finish(h, 14, "apalache's server did not answer");
            break;
        }
        q_reply(h), q_message(h, reply.s, reply.n, 0), q_finish(h, 0, NULL);
        q_free(reply.s);
        break;
    }
    q_free(m.s);
}

/* One connection: the peer's preface, then frames until it goes. */
static void q_serve_conn(int fd, const char *backend) {
    QH2 h;
    q_h2_init(&h, fd);
    char preface[24];
    if (!q_readn(fd, preface, 24) || memcmp(preface, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", 24) || !q_settings(&h)) return;
    do {
        if (h.path[0] && !h.done) q_serve_stream(&h, backend);
        if (h.ended && !h.done) q_finish(&h, 0, NULL);
    } while (q_pump(&h));
}

/* manyan -quint-server [-backend NAME[@VERSION]] [-port N] */
static int quint_serve(int argc, char **argv) {
    const char *backend = "apalache", *version = NULL;
    long port = 8822;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-backend") && i + 1 < argc) backend = argv[++i];
        else if (!strcmp(argv[i], "-port") && i + 1 < argc) {
            char *end;
            port = strtol(argv[++i], &end, 10);
            if (*end || port < 0 || port > 65535) bk_die("not a port: %s", argv[i]);
        } else bk_die("usage: manyan -quint-server [-backend NAME[@VERSION]] [-port N]");
    }
    char *name = cli_strdup(backend);
    if ((version = strchr(name, '@'))) *strchr(name, '@') = 0, version++;
    if (!bk_word(name) || (version && !bk_word(version))) bk_die("not a checker NAME[@VERSION]: %s", backend);
    if (strcmp(name, "manyan")) bk_resolve("", name, version, 1);   /* installed before the first request */
    char self[4096];
    ssize_t k = readlink("/proc/self/exe", self, sizeof self - 1);
    q_self = k > 0 ? (self[k] = 0, cli_strdup(self)) : argv[0];
    q_scratch = bk_tmp();
    q_owner = getpid();
    atexit(q_stop), manyan_scratch_on_signal(q_stop);
    q_apalache_start(q_scratch, strcmp(name, "apalache") ? NULL : version);
    int s = socket(AF_INET, SOCK_STREAM, 0), on = 1;
    struct sockaddr_in a = {0};
    socklen_t len = sizeof a;
    a.sin_family = AF_INET, a.sin_port = htons((unsigned short)port), a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &on, sizeof on);
    if (s < 0 || bind(s, (struct sockaddr *)&a, sizeof a) || listen(s, 16) || getsockname(s, (struct sockaddr *)&a, &len))
        bk_die("cannot listen on 127.0.0.1:%ld", port);
    printf("manyan: Quint's endpoint is 127.0.0.1:%d, checking with %s\n", ntohs(a.sin_port), backend), fflush(stdout);
    signal(SIGCHLD, SIG_IGN);
    for (;;) {
        int fd = accept(s, NULL, NULL);
        if (fd < 0) {
            if (errno != EINTR) break;
            continue;
        }
        if (!fork()) {
            close(s);
            signal(SIGCHLD, SIG_DFL), signal(SIGPIPE, SIG_IGN);
            q_serve_conn(fd, name);
            _exit(0);
        }
        close(fd);
    }
    return MANYAN_ERROR;
}
