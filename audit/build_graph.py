"""Build the exact import closure in dependency order with bounded concurrency."""
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import time

base = Path.cwd() / 'build/v432'
root = base / 'original'
out = Path(os.environ.get('CHECK_OUT', base / 'check'))
names = (base / 'deps').read_text().splitlines()
def deps(n):
    src = (root / (n + '.lean')).read_text()
    return {s.replace('.', '/') for s in re.findall(r'^import ([\w.]+)', src, re.M)
            if not s.startswith('Mathlib')}
graph = {n: deps(n) for n in names}
def build(n):
    output = out / (n + '.olean')
    output.parent.mkdir(exist_ok=True, parents=True)
    print(time.strftime('%T', time.gmtime()), 'start', n, flush=True)
    start = time.monotonic()
    subprocess.run(['lean', '-j1', '-DmaxHeartbeats=0', '-DmaxRecDepth=4096',
                    '-o', str(output), n+'.lean'], cwd=root, check=True)
    print(time.strftime('%T', time.gmtime()), 'done', n, round(time.monotonic()-start), flush=True)

pending = [n for n in names if not (out / (n+'.olean')).exists()]
done = set(names) - set(pending)
depth = {}
for n in reversed(names):
    depth[n] = 1 + max([0]+[depth[m] for m in depth if n in graph[m]])
pending.sort(key=lambda n: -depth[n])
running = {}
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    while pending or running:
        jobs = int((base/'jobs').read_text()) if (base/'jobs').exists() else 2
        for n in list(pending):
            if len(running) >= jobs:
                break
            if graph[n] <= done:
                pending.remove(n)
                running[pool.submit(build,n)] = n
        if not running:
            if jobs == 0:
                time.sleep(3)
                continue
            raise RuntimeError(pending)
        for f in concurrent.futures.wait(running, timeout=5,return_when=concurrent.futures.FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
print('Completed',len(done),flush=True)
