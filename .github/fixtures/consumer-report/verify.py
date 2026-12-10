"""Compare installed and original consumers with the authenticated 218-module seed."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess

workspace = Path(os.environ['GITHUB_WORKSPACE'])
temp = Path(os.environ['RUNNER_TEMP'])
host = workspace/'historical'
seed = workspace/'seed-source'
fixture = Path(__file__).resolve().parent
area = temp/'bench'
artifact = temp/'reference'
out = workspace/'consumer-results'
out.mkdir()
preparation = area / 'report-prepare.json'
area.mkdir(exist_ok=preparation.is_file())

def read(path):
    return json.loads(path.read_bytes())

def digest(data):
    return hashlib.sha256(data).hexdigest()

def canon(value):
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())

def save(name, data):
    (out/name).write_text(json.dumps(data,indent=2)+'\n')

def run(*args, cwd=host, **opts):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,**opts)

def git(*args, **opts):
    return run('git',*args,**opts)

summary = read(artifact/'summary.json')
identity = read(artifact/'comparison.json')
ref = read(artifact/'reference.json')
original_plan = read(artifact/'plan.json')
head = identity['historical_head']
base = identity['historical_base']
seed_head = os.environ['SEED_HEAD']
assert summary['scope']==218 and summary['system']==platform.system() and summary['machine']==platform.machine()
assert identity==summary['comparison'] and ref==summary['reference']
assert summary['head']==identity['controller_sha']==identity['candidate_sha']==seed_head
assert identity['candidate_lock']=='retired'
assert git('rev-parse','HEAD').decode().strip()==head and git('rev-parse','HEAD^1').decode().strip()==base
assert git('rev-parse','HEAD',cwd=seed).decode().strip()==seed_head and not git('ls-tree','HEAD','Meta/tools-release.json',cwd=seed)
assert original_plan['base']==identity['paired_base']
report = artifact/'reference/scoped-lean-report.json'
for suffix,value in ref['outputs'].items():
    assert digest(Path(str(report)+suffix).read_bytes())==value,suffix
assert set(ref['outputs'])=={'','.sha256','.input.attestation','.provenance.json','.materials.zip'}
for key in ('roots','documents','targets','changed'):
    data=(artifact/key).read_bytes()
    assert digest(data)==identity['manifest_sha256'][key]
    (area/key).write_bytes(data)

env=os.environ|dict(GITHUB_WORKSPACE=str(host),MISE_CEILING_PATHS=str(temp),MISE_TRUSTED_CONFIG_PATHS=f'{temp}:{workspace}',MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_GCConserveMemory='9')
def install(profile,package,exe):
    return Path(run('mise','-C',profile,'exec','http:'+package,'--','/usr/bin/which',exe,env=env).decode().strip())
def profile(label, source):
    target=temp/('profile-'+label)
    target.mkdir()
    (target/'mise.toml').write_bytes(source.read_bytes())
    return target
# Reproduce the writing runner's selected Git blobs and the exact original commit.
import runpy
pair=runpy.run_path(str(fixture/'pair.py'))
if preparation.is_file():
    replayed=read(area/'comparison.json')
else:
    legacy=seed/'Meta/benchmark-reference-comparison'
    production=seed/'Meta/benchmark-producer-inputs'
    project=install(legacy if (legacy/'mise.toml').is_file() else production,'trureturing-benchmark-producer-inputs','trureturing-benchmark-producer-inputs')
    chrono=install(seed/'Meta/local-ci-paths','chrono-ci','chrono-ci')
    replayed=pair['project_tree'](host,seed,area,project,chrono,identity,original_plan,env)
pair['restore_pair'](host,area,identity,replayed,(artifact/'paired-base.commit').read_bytes(),(artifact/'plan.json').read_bytes(),env)
git('read-tree','--reset','-u',identity['paired_head_tree'])
assert git('write-tree').decode().strip() == identity['paired_head_tree']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()

consumer=install(fixture/'package','trureturing-benchmark-consumers','trureturing-benchmark-consumers')
released=read(fixture/'release.json')
arch='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
assert digest(consumer.read_bytes())==released['files']['trureturing-benchmark-consumers-'+arch]
def selected(folder,pkg,exe):
    return install(profile(folder,seed/('Meta/'+folder+'/mise.toml')),pkg,exe)
admission_profile = fixture/'admission/mise.toml'
if not admission_profile.is_file():
    admission_profile = seed/'Meta/current-admission/mise.toml'
admission = install(profile('current-admission',admission_profile),'trureturing-admission','trureturing-admission')
projection=selected('ci-unit-definition','trureturing-scribe-lean-inputs','trureturing-scribe')
content=selected('scribe-content','trureturing-scribe-content','trureturing-scribe')
runtime=install(profile('managed',seed/'.config/mise/conf.d/compiled-judge-runtime.toml'),'trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')
reader=selected('scoped-report-workspace','trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')
dotnet=Path(shutil.which('dotnet'))
scribe=content.parent.parent/'tools/StrataLint.Scribe'
project_file=scribe/'StrataLint.Scribe.csproj'
run(dotnet,'restore',project_file,'--locked-mode',env=env)
run(dotnet,'build',project_file,'--no-restore','-c','Release',env=env)
dll=scribe/'bin/Release/net10.0/StrataLint.Scribe.dll'
env.update(SCRIBE_DOTNET=str(dotnet),TRURETURING_SCRIBE_PROJECTION=str(projection),TRURETURING_DELTA_SCRIBE_PROJECTION=str(projection),
           TRURETURING_SCRIBE_CONTENT=str(content),TRURETURING_ENGINEERING_PROJECT_FILES=str(runtime.parent/'engineering-project-files.txt'),
           TRURETURING_ADMISSION_REPORT_WORKSPACE=str(reader),TRURETURING_LEAN_MANAGED_RUNTIME=str(runtime.parent),TRURETURING_SCRIBE_REPORT_WORKSPACE=str(reader.parent),
           TRURETURING_DELTA_ADMISSION=str(admission))
if preparation.is_file():
    env['TRURETURING_REG_CONFIG_DIR']=str(seed/'.config/mise/conf.d')
reg_binding=None
binding_receipt=fixture/'binding-host.json'
if binding_receipt.is_file() or seed_head=='5626fc037311511b8b0b87fd771be31a8e2aa74d':
    binding_host=read(binding_receipt)['host'] if binding_receipt.is_file() else '464d1bfe1bfdef45820fc1f8c5c8b9bfee02a144'
    git('fetch','--no-tags','--depth=1','--filter=blob:none','--no-write-fetch-head','origin',binding_host,cwd=seed)
    release_workflow=git('show',binding_host+':.github/workflows/ci-scoped-report-benchmark.yml',cwd=seed)
    step_name=b'      - name: Measure ordinary requests and run the scoped consumers\n'
    body=release_workflow.split(step_name,1)[1].split(b'\n      - ',1)[0]
    binding,=[line.strip().decode() for line in body.splitlines() if line.strip().startswith(b'TRURETURING_REG_MANIFEST=$(')]
    assert 'mise -C "$TRURETURING_REG_CONFIG_DIR" which trureturing-reg-manifest --tool http:trureturing-interface-inventory' in binding
    controller=temp/'benchmark-controller'
    assert controller.resolve()==seed.resolve()
    received=run('bash','-e','-c',binding+'\nprintf "%s" "$TRURETURING_REG_MANIFEST"',env=env).decode()
    executable=Path(received)
    assert executable.is_absolute() and executable.is_file() and os.access(executable,os.X_OK)
    owner_config='.config/mise/conf.d/reg-interface.toml'
    assert (seed/owner_config).read_bytes()==git('show',binding_host+':'+owner_config,cwd=seed)
    env['TRURETURING_REG_MANIFEST']=received
    reg_binding=dict(host=binding_host,command=binding,path=received,sha256=digest(executable.read_bytes()),profile_sha256=digest((seed/owner_config).read_bytes()))
inspector_manifests=None
if preparation.is_file():
    manifest='Meta/inspector-manifests/mise.toml'
    source_workflow=(seed/'.github/workflows/ci-scoped-report-benchmark.yml').read_text()
    install_line,=[line.strip() for line in source_workflow.splitlines() if 'mise -q -C "$control/Meta/inspector-manifests" install ' in line]
    assert not (host/'Meta/tools-release.json').exists() and (host/manifest).read_bytes()==(seed/manifest).read_bytes()
    run('bash','-e','-c','control="$1"\n'+install_line,'bash',seed,env=env)
    inspector_manifests=dict(profile=manifest,profile_sha256=digest((seed/manifest).read_bytes()),install=install_line)
    save('installed-inspector-manifests.json',inspector_manifests)
reports=area/'reports'
reports.write_bytes(os.fsencode(report)+b'\0')
arguments=['--changed-paths-from',area/'changed','--scoped-reports-from',reports]
scribe_args=['content-check','--scoped','--report',report,'--targets-from',area/'roots','--paths-from',area/'documents']
delta_args=['check-delta','--protected-base',identity['paired_base'],*arguments]
rows={}
def invoke(label,cmd,environment=env):
    result=subprocess.run(list(map(str,cmd)),cwd=host,env=environment,capture_output=True)
    (out/(label+'.stdout')).write_bytes(result.stdout)
    (out/(label+'.stderr')).write_bytes(result.stderr)
    rows[label]=dict(exit=result.returncode,stdout_sha256=digest(result.stdout))
    save('commands.json',rows)
    print(label,result.returncode,flush=True)
    return result

def direct(label,commands,environment):
    results=[invoke(label+'-'+suffix,cmd,environment) for suffix,cmd in zip(('scribe','current','delta'),commands)]
    evidence=[digest(results[0].stdout)]
    for result in results[1:]:
        values=[json.loads(s) for s in result.stdout.splitlines() if s.startswith(b'{"executed":')]
        evidence.append(canon(values[0]) if len(values)==1 else None)
    return [r.returncode for r in results],evidence

def wrapped(label,delta,base=identity['paired_base']):
    output=area/(label+'.json')
    outcome=invoke(label,[consumer,dotnet,dll,admission,delta,report,area/'roots',area/'documents',area/'changed',base,output])
    if not output.exists():
        return outcome.returncode,None
    data=read(output)
    return outcome.returncode,(data['codes'],[data['scribe_sha256'],canon(data['current']),canon(data['delta'])])

config = host/'tools/lean-inspector-reg/.lake/config'
if preparation.is_file():
    shutil.copytree(area/'prepared-lake-config',config)
current=direct('installed',[[dotnet,dll,*scribe_args],[admission,'check-current',*arguments],[admission,*delta_args]],env)
first=wrapped('selected',admission)
withdrawn=wrapped('withdraw-delta',area/'missing-delta')
restored=wrapped('restored',admission)
if preparation.is_file():
    shutil.rmtree(config)
    tree=host/'tools'
    assert not tree.is_symlink() and not git('ls-files','--','tools')
    assert not (tree/'.release-sha256').exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
    files={}
    for item in sorted(tree.rglob('*')):
        key=item.relative_to(host).as_posix()
        if item.is_symlink():
            files[key]=dict(link=os.readlink(item))
        elif item.is_file():
            with item.open('rb') as source:
                files[key]=dict(size=item.stat().st_size,sha256=hashlib.file_digest(source,'sha256').hexdigest())
    save('consumer-tool-materials.json',files)
    # Keep any independently materialized inputs separate from the next, historically pinned installation.
    # The destination is owned by this disposable runner. The inventory and hashes remain in its artifact.
    tree.rename(temp/'retired-consumer-tool-materials')
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
# Restore the original installed commands on the same historical content to reproduce the original three calls.
pin=git('show',os.environ['ORIGINAL_HOST']+':Meta/tools-release.json',cwd=workspace/'original-host')
registry_proof=None
historical_files={}
filemap_proof=None
if (fixture/'historical-registry.json').is_file():
    control=read(fixture/'historical-registry.json')
    assert (seed_head,identity['historical_head'],identity['historical_base'],os.environ['ORIGINAL_HOST']) == tuple(control[k] for k in ('seed','historical_head','historical_base','original_host'))
    path=control['registry']
    assert path=='Meta/engineering-projects.json'
    original_registry=git('show',control['original_host']+':'+path,cwd=workspace/'original-host')
    assert original_registry==git('show',identity['historical_head']+':'+path)==git('show',identity['historical_base']+':'+path)
    selected_registry=(host/path).read_bytes()
    assert digest(selected_registry)==control['selected_registry_sha256']==identity['candidate_files_sha256'][path]
    assert digest(original_registry)==control['historical_registry_sha256']
    declared=json.loads(original_registry)
    member,=[entry for entry in declared['projects'] if entry['path']==control['member']]
    declared['projects'].remove(member)
    assert declared==json.loads(selected_registry)
    historical_files[path]=(selected_registry,original_registry)
    registry_proof=dict(control,reproduced_originals=True)
if (fixture/'historical-filemap.json').is_file():
    control=read(fixture/'historical-filemap.json')
    assert registry_proof and all(control[k]==registry_proof[k] for k in ('seed','historical_head','historical_base','original_host'))
    assert json.loads(pin)['source_sha']==control['tools_source'] and digest(pin)==control['pin_sha256']
    path='Meta/FILEMAP.toml'
    current_map=(host/path).read_bytes()
    edition_map=git('show',control['original_host']+':'+path,cwd=workspace/'original-host')
    assert digest(edition_map)==control['edition_filemap_sha256']
    assert digest(current_map)==control['paired_filemap_sha256']==identity['paired_filemap_sha256']
    filemap=runpy.run_path(str(fixture/'historical_filemap.py'))
    restored_map, additions=filemap['restore'](current_map,edition_map)
    assert digest(restored_map)==control['restored_filemap_sha256'] and additions==control['restored_selectors']
    fragment_rows=[]
    import tomllib
    for name in tomllib.loads(current_map.decode())['include']:
        contents=(host/'Meta'/name).read_bytes()
        assert digest(contents)==control['fragments'][name]
        fragment_rows.extend(filemap['records'](contents))
    filemap['check_coverage'](current_map,restored_map,fragment_rows,additions,control['restored_members'])
    historical_files[path]=(current_map,restored_map)
    filemap_proof=dict(control,reproduced_originals=True)
locked_base=pair['add_historical_lock'](host,area,identity,pin,env,historical_files)
delta_args=['check-delta','--protected-base',locked_base,*arguments]
assert json.loads(pin)['source_sha']=='a7985b1df1fda32edec2877343d7bd0494961163'
historical_env=os.environ|dict(GITHUB_WORKSPACE=str(host),DOTNET_GCConserveMemory='9')
run('make','install-tools',env=historical_env)
if filemap_proof:
    for member, expected_digest in filemap_proof['restored_members'].items():
        assert digest((host/member).read_bytes())==expected_digest,member

if preparation.is_file():
    shutil.copytree(area/'prepared-lake-config',config)

for project_name in ('StrataLint.Scribe','StrataLint.Cli','StrataLint.Lean'):
    run('make','-C','tools','dotnet','DOTNET_PROJECT=tools/'+project_name+'/'+project_name+'.csproj',env=historical_env)
tools_dir=host/'tools'
original_dll=tools_dir/'StrataLint.Cli/bin/Release/net10.0/StrataLint.dll'
original_scribe=tools_dir/'StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
original=direct('original',[[dotnet,original_scribe,*scribe_args],[dotnet,original_dll,'check-current',*arguments],[dotnet,original_dll,*delta_args]],historical_env)
pinned=wrapped('restored-pin',admission,locked_base)
save('comparison-result.json',dict(pinned=pinned,seed=seed_head,platform=arch,release=released['source'],paired_base=identity['paired_base'],
     comparison_inputs=identity,qualification_controller=os.environ['GITHUB_SHA'],reg_manifest=reg_binding,inspector_manifests=inspector_manifests,
     locked_base=locked_base,historical_registry=registry_proof,historical_filemap=filemap_proof,admission_profile_sha256=digest(admission_profile.read_bytes()),report=ref['outputs'][''],installed=current,wrapped=first,withdrawn=withdrawn,restored=restored,original=original))
assert withdrawn[0] and withdrawn[1] is None and restored==first
assert current[0] in ([0,0,0],[0,0,3]) and first==(0,current) and pinned==(0,original) and original==current
