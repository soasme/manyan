"""What `-join HOST:PORT` connects to, and what it refuses.

usage: join_address.py MANYAN

Every spelling of 127.0.0.1 that getaddrinfo reads must connect, in the
release's executable too, which looks names up with c-ares (#1663). A port
that is no port is refused at once, not after a minute of tries (#1683).
A -partitions search joined by name links its partitions, which look the
name up again (#1823): a.localhost, which the release's c-ares reads and a
static getaddrinfo does not. No network is needed.
"""
import os
import socket
import subprocess
import sys
import tempfile

manyan = os.path.abspath(sys.argv[1])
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


def reads(name):
    """Whether -join connects to name: not every system's getaddrinfo reads it."""
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        listener.settimeout(10)
        join = subprocess.Popen([manyan, "-join", f"{name}:{listener.getsockname()[1]}"],
                                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            listener.accept()[0].close()
            return True
        except TimeoutError:
            return False
        finally:
            join.kill()
            join.wait()


if not reads("a.localhost"):
    print("skip partitions: -join does not read a.localhost here")
else:
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "P.tla"), "w") as f:
            f.write("---- MODULE P ----\nEXTENDS Naturals\nVARIABLES a, b\nInit == a = 0 /\\ b = 0\n"
                    "Next == \\/ a < 99 /\\ a' = a + 1 /\\ b' = b\n        \\/ b < 99 /\\ b' = b + 1 /\\ a' = a\n====\n")
        with open(os.path.join(d, "P.cfg"), "w") as f:
            f.write("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coordinator = subprocess.Popen([manyan, "-coordinator", str(port), "-partitions", "2", "P"], cwd=d,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        workers = [subprocess.Popen([manyan, "-join", f"a.localhost:{port}"], cwd=d,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) for _ in range(2)]
        try:
            out, err = coordinator.communicate(timeout=120)
            check("partitions linked by name", coordinator.returncode == 0 and "10000 distinct states found" in out
                  and "linked to each other" in err, err)
        except subprocess.TimeoutExpired:
            check("partitions linked by name", False, "no end after 120 s")
        finally:
            for p in [coordinator, *workers]:
                p.kill()
                p.wait()

sys.exit(failed != 0)
