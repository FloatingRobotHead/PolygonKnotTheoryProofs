#!/usr/bin/env python3
"""Rebuild and audit this checkpoint with its pinned Lean/Mathlib versions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import tomllib
from datetime import datetime, timezone

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lake', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
env = dict(os.environ)
for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_HOME']:
    env.pop(key, None)
lake = str(args.lake.resolve()) if args.lake else shutil.which('lake')
if not lake:
    raise SystemExit('Install Lean 4.36.0 or supply --lake /absolute/path/to/lake.')
env['PATH'] = str(Path(lake).parent) + os.pathsep + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '4'
assert (root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
manifest = json.loads((root / 'lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name'] == 'mathlib')['rev'] == \
    'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
config = tomllib.loads((root / 'lakefile.toml').read_text())
stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
out = root / 'verification-runs' / stamp
out.mkdir(parents=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

sources = {str(p.relative_to(root)): digest(p) for p in root.rglob('*.lean')
           if '.lake' not in p.relative_to(root).parts}
record = {'status': 'running', 'started_utc': stamp,
          'toolchain_pin': 'leanprover/lean4:v4.36.0',
          'mathlib_pin': 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842',
          'source_sha256': sources, 'stages': []}

def save():
    (out / 'result.json').write_text(json.dumps(record, indent=2) + '\n')

commands = [
    ('compiler', [lake, 'env', 'lean', '--version']),
    ('build', [lake, '--no-ansi', '--fail-fast', 'build', '+HopfOneSimplexExtraction:olean']),
    ('audit', [lake, 'env', 'lean', *config.get('moreLeanArgs', []), 'Audit.lean']),
]
save()
for label, command in commands:
    start = time.monotonic()
    log = out / (label + '.log')
    with log.open('w') as handle:
        result = subprocess.run(command, cwd=root, env=env, stdout=handle, stderr=subprocess.STDOUT)
    stage = {'name': label, 'command': command, 'exit_code': result.returncode,
             'elapsed_seconds': round(time.monotonic() - start, 3), 'log_sha256': digest(log)}
    record['stages'].append(stage)
    save()
    if result.returncode or (label == 'compiler' and 'version 4.36.0,' not in log.read_text()):
        record['status'] = 'failed'
        save()
        print(log.read_text())
        raise SystemExit(result.returncode or 1)
changed = [name for name, sha in sources.items() if digest(root / name) != sha]
record['changed_sources_during_verification'] = changed
record['status'] = 'passed' if not changed else 'failed'
record['finished_utc'] = datetime.now(timezone.utc).isoformat()
save()
print('Evidence:', out)
if changed:
    raise SystemExit('Source files changed during verification.')
print('Build and recursive axiom audit passed, including the full continuous Hopf-triangle theorem.')
