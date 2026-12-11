from pathlib import Path
import json,os,subprocess,time
base=Path(__file__).resolve().parent
project=base.parent/'Trexagon'
runtime=base/'runtime'/'lean-4.36.0-linux'
env=os.environ.copy()
for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_HOME']:
    env.pop(key,None)
env['PATH']=str(runtime/'bin')+os.pathsep+env['PATH']
env['MATHLIB_CACHE_DIR']=str(base/'mathlib_cache')
env['MATHLIB_CACHE_PARALLEL_MAX']='16'
roots=json.loads((base/'cache_roots.json').read_text())
cmd=[str(runtime/'bin'/'lake'),'exe','cache','get',*roots]
(base/'cache_command.json').write_text(json.dumps({'cwd':str(project),'command':cmd,'cache_directory':env['MATHLIB_CACHE_DIR']},indent=2)+'\n')
start=time.monotonic()
with (base/'cache_get.log').open('w') as log:
    p=subprocess.Popen(cmd,cwd=project,env=env,stdout=log,stderr=subprocess.STDOUT)
    while p.poll() is None:
        try:p.wait(timeout=20)
        except subprocess.TimeoutExpired:
            print(json.dumps({'status':'RUNNING','elapsed_seconds':round(time.monotonic()-start,1),'log':str(base/'cache_get.log')}),flush=True)
        if time.monotonic()-start>1800:
            p.terminate();p.wait(timeout=30);raise TimeoutError('Cache retrieval exceeded 1800 seconds')
    result={'exit_code':p.returncode,'elapsed_seconds':round(time.monotonic()-start,1)}
    (base/'cache_result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
raise SystemExit(p.returncode)
