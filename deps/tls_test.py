#!/usr/bin/env python3
"""TLS verification of the linked curl, against servers on this machine.

  tls_test.py certs OPENSSL DIR     make a test CA and server certificates
  tls_test.py run DIR CMD...        CMD is link_test: with the CA given by
                                    file, only the good certificate passes;
                                    with the system's trust, none does
  tls_test.py run --trusted DIR CMD...
                                    the system trusts DIR/ca.pem by now, so
                                    with no file the good one passes too

SSL_CERT_FILE naming the CA passes the good one with no file argument. Naming
another file, it leaves the system's trust where that is not a file itself.
"""

import http.server
import os
import ssl
import subprocess
import sys
import threading

PEER_FAILED_VERIFICATION = 60
# name: (subject's host name, signed by the CA, notBefore, notAfter)
CERTS = {
    "good": ("localhost", True, None, None),
    "wrong-host": ("other.example", True, None, None),
    "expired": ("localhost", True, "20240101000000Z", "20240201000000Z"),
    "self-signed": ("localhost", False, None, None),
}


def certs(openssl, out):
    os.makedirs(out, exist_ok=True)
    # no configuration file of the machine's
    conf = os.path.join(out, "openssl.cnf")
    with open(conf, "w") as f:
        f.write("[req]\ndistinguished_name = dn\n[dn]\n")

    def run(*args):
        subprocess.run([openssl, *args], cwd=out, check=True, capture_output=True)

    def key_and_request(name, subject):
        run("req", "-new", "-config", "openssl.cnf", "-newkey", "rsa:2048", "-nodes",
            "-keyout", f"{name}.key", "-out", f"{name}.csr", "-subj", f"/CN={subject}")

    def sign(name, ext, signer, start=None, end=None):
        with open(os.path.join(out, f"{name}.ext"), "w") as f:
            f.write(ext)
        when = ["-not_before", start, "-not_after", end] if start else ["-days", "90"]
        run("x509", "-req", "-in", f"{name}.csr", "-extfile", f"{name}.ext",
            "-out", f"{name}.pem", "-set_serial", str(int.from_bytes(os.urandom(8), "big")),
            *signer, *when)

    key_and_request("ca", "manyan test CA")
    sign("ca", "basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign,cRLSign\n",
         ["-signkey", "ca.key"])
    for name, (host, by_ca, start, end) in CERTS.items():
        key_and_request(name, host)
        ext = f"subjectAltName=DNS:{host}\nextendedKeyUsage=serverAuth\n"
        signer = ["-CA", "ca.pem", "-CAkey", "ca.key"] if by_ca else ["-signkey", f"{name}.key"]
        sign(name, ext, signer, start, end)


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def log_message(self, *args):
        pass


class Server(http.server.ThreadingHTTPServer):
    # TLS on each connection: Cygwin's Python cannot wrap a listening socket
    context = None

    def get_request(self):
        connection, address = self.socket.accept()
        return self.context.wrap_socket(connection, server_side=True,
                                        do_handshake_on_connect=False), address

    def handle_error(self, request, client_address):
        pass  # a client refusing the certificate is the test


def serve(out, name):
    server = Server(("127.0.0.1", 0), Handler)
    server.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    server.context.load_cert_chain(os.path.join(out, f"{name}.pem"), os.path.join(out, f"{name}.key"))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return f"https://localhost:{server.server_address[1]}/"


def run(out, command, trusted):
    ca = os.path.join(out, "ca.pem")
    other = os.path.join(out, "expired.pem")  # a certificate that vouches for no other
    native = sys.platform in ("darwin", "cygwin")
    env = {k: v for k, v in os.environ.items() if k != "SSL_CERT_FILE"}
    failures = 0
    for name in CERTS:
        url = serve(out, name)
        for how, args, cert_file, passes in (
            ("CA file", [url, ca], None, name == "good"),
            ("system trust", [url], None, trusted and name == "good"),
            ("SSL_CERT_FILE", [url], ca, name == "good"),
            ("another SSL_CERT_FILE", [url], other, trusted and native and name == "good"),
        ):
            done = subprocess.run([*command, *args], capture_output=True, text=True, timeout=60,
                                  env=env | ({"SSL_CERT_FILE": cert_file} if cert_file else {}))
            want = 0 if passes else PEER_FAILED_VERIFICATION
            ok = done.returncode == want
            failures += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {name}, {how}: exit {done.returncode}, "
                  f"want {want}. {done.stderr.strip()}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    args = sys.argv[1:]
    if args[:1] == ["certs"] and len(args) == 3:
        certs(args[1], args[2])
    elif args[:2] == ["run", "--trusted"] and len(args) > 3:
        run(args[2], args[3:], True)
    elif args[:1] == ["run"] and len(args) > 2:
        run(args[1], args[2:], False)
    else:
        sys.exit(__doc__)
