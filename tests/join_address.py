"""What `-join HOST:PORT` connects to, and what it refuses.

usage: join_address.py MANYAN

Every spelling of 127.0.0.1 that getaddrinfo reads must connect, in the
release's executable too, which looks names up with c-ares (#1663). A port
that is no port is refused at once, not after a minute of tries (#1683).
"""
import socket
import subprocess
import sys

manyan = sys.argv[1]
failed = 0


def check(name, ok, said):
    global failed
    failed += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {said.strip()}")


for host in ["127.0.0.1", "127.1", "0x7f000001"]:
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        listener.settimeout(20)
        join = subprocess.Popen([manyan, "-join", f"{host}:{listener.getsockname()[1]}"],
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        try:
            listener.accept()[0].close()   # no coordinator: the worker says so and leaves
            said = join.communicate(timeout=20)[0]
            check(host, said == "manyan: the coordinator sent no model\n", said)
        except (TimeoutError, subprocess.TimeoutExpired):
            join.kill()
            check(host, False, "did not connect: " + join.communicate()[0])

for port in ["abc", "1x", "70000", "0", "-1", ""]:
    try:
        run = subprocess.run([manyan, "-join", f"localhost:{port}"], capture_output=True, text=True, timeout=20)
        said = run.stdout + run.stderr
        check(f"port {port!r}", run.returncode != 0 and said == f"manyan: -join takes a port, not {port}\n", said)
    except subprocess.TimeoutExpired:
        check(f"port {port!r}", False, "still trying after 20 s")

sys.exit(failed != 0)
