from pathlib import Path
import hashlib, json, time, urllib.request

root = Path(__file__).resolve().parent
asset = json.loads((root / 'compiler_asset.json').read_text())
url = asset['browser_download_url']
assert url.startswith('https://github.com/leanprover/lean4/releases/download/v4.36.0/')
expected_digest = asset['digest'].removeprefix('sha256:')
target = root / asset['name']
partial = target.with_suffix(target.suffix + '.part')
if target.exists() or partial.exists():
    raise RuntimeError('Refusing to overwrite an existing compiler download')
start = time.monotonic()
last = start
count = 0
digest = hashlib.sha256()
req = urllib.request.Request(url, headers={'User-Agent': 'Lean-environment-recovery'})
with urllib.request.urlopen(req, timeout=30) as response, partial.open('xb') as f:
    if response.status != 200:
        raise RuntimeError(f'Unexpected download HTTP status {response.status}')
    while True:
        chunk = response.read(1024 * 1024)
        if not chunk:
            break
        f.write(chunk)
        digest.update(chunk)
        count += len(chunk)
        now = time.monotonic()
        if now - start > 600:
            raise TimeoutError('Compiler download exceeded 600 seconds')
        if now - last >= 15:
            print(json.dumps({'downloaded_bytes': count, 'expected_bytes': asset['size'], 'elapsed_seconds': round(now-start, 1)}), flush=True)
            last = now
actual_digest = digest.hexdigest()
if count != asset['size'] or actual_digest != expected_digest:
    raise RuntimeError(f'Compiler size or SHA256 mismatch: {count}, {actual_digest}')
partial.replace(target)
receipt = {'name': asset['name'], 'path': str(target), 'bytes': count, 'sha256': actual_digest,
           'expected_sha256_source': 'official GitHub release API', 'url': url,
           'elapsed_seconds': round(time.monotonic()-start, 1)}
(root/'compiler_download_receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt), flush=True)
