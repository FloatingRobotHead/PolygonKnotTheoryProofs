from pathlib import Path
import concurrent.futures, json, subprocess, time

base = Path(__file__).resolve().parent.parent
project = base / 'Trexagon'
root = project / '.lake' / 'packages'
root.mkdir(parents=True, exist_ok=True)
manifest = json.loads((project / 'lake-manifest.json').read_text())
records = []

def recover(pkg):
    name, revision, url = pkg['name'], pkg['rev'], pkg['url']
    if not url.startswith('https://github.com/') or len(revision) != 40:
        raise RuntimeError(f'Unexpected package source {name}')
    destination = root / name
    destination.mkdir(exist_ok=False)
    log = base / 'environment' / f'provision_{name}.log'
    start = time.monotonic()
    result = {'name': name, 'url': url, 'required_revision': revision, 'path': str(destination)}
    cmds = [['git', 'init', '-q'], ['git', 'remote', 'add', 'origin', url],
            ['git', 'fetch', '--depth', '1', 'origin', revision], ['git', 'checkout', '--detach', '-q', 'FETCH_HEAD']]
    with log.open('w') as out:
        for command in cmds:
            out.write(json.dumps(command)+'\n');out.flush()
            run = subprocess.run(command, cwd=destination, stdout=out, stderr=out, timeout=300)
            if run.returncode:
                result.update(status='FAILED', failed_command=command, exit_code=run.returncode)
                break
        else:
            head = subprocess.check_output(['git','rev-parse','HEAD'], cwd=destination,text=True).strip()
            status = subprocess.check_output(['git','status','--porcelain'],cwd=destination,text=True)
            result.update(observed_revision=head, clean=not status,
                          status='SOURCE_IDENTITY_PASS' if head==revision and not status else 'FAILED')
    result['elapsed_seconds'] = round(time.monotonic()-start,1)
    result['log'] = str(log)
    print(json.dumps(result), flush=True)
    return result

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
    futures={executor.submit(recover,p):p for p in manifest['packages']}
    for f in concurrent.futures.as_completed(futures):
        try:
            records.append(f.result())
        except Exception as e:
            record={'name':futures[f]['name'],'status':'FAILED','error':repr(e)}
            records.append(record);print(json.dumps(record),flush=True)
(base/'environment'/'source_provision_receipt.json').write_text(json.dumps(records,indent=2)+'\n')
if any(r['status']!='SOURCE_IDENTITY_PASS' for r in records):
    raise SystemExit(1)
