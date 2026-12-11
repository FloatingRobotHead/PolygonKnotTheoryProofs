#!/usr/bin/env python3
"""Incremental Lean 4.36 development build, retaining the complete output."""
from pathlib import Path
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
module, label = sys.argv[1:]
env = dict(os.environ)
env['PATH'] = str(root / 'environment/runtime/lean-4.36.0-linux/bin') + os.pathsep + env['PATH']
env['LEAN_NUM_THREADS'] = '3'
for name in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_HOME']:
    env.pop(name, None)
out = root / 'evidence_round3'
out.mkdir(exist_ok=True)
result = subprocess.run(['lake', 'build', '+' + module + ':olean'], cwd=root / 'Trexagon',
                        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
log = out / (label + '.log')
log.write_text(result.stdout)
lines = result.stdout.splitlines()
start = next((i for i, line in enumerate(lines) if line.startswith('error:')), max(0, len(lines)-12))
print('\n'.join(lines[start:])[-24000:])
print('Log:', log)
print('Exit:', result.returncode)
raise SystemExit(result.returncode)
