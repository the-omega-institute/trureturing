"""Run the real analysis key step with historical Tools, the installed pins and their rollbacks."""
import hashlib,json,os,re,shutil,subprocess,sys,tempfile,tomllib
from pathlib import Path

here=Path(__file__).resolve().parent
workflow='.github/workflows/lean-analysis-fixtures.yml'
profile='Meta/analysis-cache-keys/mise.toml'
fields={'elan_key','dependency_key','dependency_restore_prefix','dependency_archive_path','project_key','project_restore_prefix','project_archive_path'}
oldtool='tools/scripts/worktree/lean_actions.py'
files=(workflow,profile,'Meta/FILEMAP.toml','Meta/ci-cache-paths.json','lake-manifest.json','lean-toolchain','.github/scripts/install-tools.py','.gitignore')
def step(text):
    data=text.split('      - name: Resolve optional cache partitions\n')[1].split('\n      - name: Restore the pinned Lean toolchain\n')[0]
    assert data.count('        run: |\n')==1
    return '\n'.join(line[10:] for line in data.split('        run: |\n')[1].splitlines() if line.strip())+'\n'
def output(file):
    lines=iter(file.read_text().splitlines())
    values={}
    for line in lines:
        if '<<' in line:
            key,token=line.split('<<',1)
            words=[]
            for s in lines:
                if s==token:break
                words.append(s)
            else:raise ValueError('unterminated output '+key)
            value='\n'.join(words)
        else:key,value=line.split('=',1)
        assert key not in values
        values[key]=value
    return values
def run_entries(root,dest,config,original,former,env,aggregate):
    root=root.resolve();dest.mkdir(parents=True,exist_ok=True)
    production=step((root/workflow).read_text())
    profile_path=root/profile;present=profile_path.read_bytes()
    observed={}
    def execute(label,script,code):
        result=dest/(label+'.actions');result.write_bytes(b'')
        p=subprocess.run(['bash','--noprofile','--norc','-eo','pipefail','-c',script],cwd=root,env=env|dict(GITHUB_OUTPUT=str(result),GITHUB_WORKSPACE=str(root),MISE_ACTIVATE_AGGRESSIVE='1'),capture_output=True)
        (dest/(label+'.stderr')).write_bytes(p.stderr)
        (dest/(label+'.stdout')).write_bytes(p.stdout)
        assert p.returncode==code,(label,p.returncode,p.stderr[-900:])
        all_values=output(result)
        if code==0:
            assert fields<=all_values.keys()
        else:
            assert not all_values
        observed[label]=dict(exit=code,fields={k:v for k,v in all_values.items() if k in fields})
    env=env|dict(PYTHONDONTWRITEBYTECODE='1')
    manifest=root/'Meta/ci-cache-paths.json'
    raw=manifest.read_bytes()
    def validate(script,prefix):
        for case in ('normal','ordered','bad-project','bad-dependency','duplicate','malformed'):
            value=json.loads(raw)
            key={'bad-project':'project','bad-dependency':'dependency'}.get(case)
            if key:value['layers'][key]=['.lake/packages' if key=='project' else '.lake/build']
            if case=='ordered':
                value['layers']['project']=['.lake/build/reg','.lake/build/bin']
                value['layers']['dependency']=['.lake/packages/z','.lake/packages/a']
            if case=='duplicate':value['layers']['project']=['.lake/build']*2
            manifest.write_bytes(b'{' if case=='malformed' else json.dumps(value).encode())
            execute(prefix+'-'+case,script,0 if case in ('normal','ordered') else 2)
        manifest.write_bytes(raw)
    try:
        validate(original,'prior-with-pin')
        validate(production,'selected')
        profile_path.unlink()
        execute('prior-withdraw-pin',original,0 if aggregate else 2)
        execute('selected-withdraw-pin',production,1)
        profile_path.write_bytes(former)
        execute('single-prior-pin',production,2)
        profile_path.write_bytes(present)
        validate(production,'restored-pin')
    finally:
        manifest.write_bytes(raw)
        profile_path.write_bytes(present)
    for case in ('normal','ordered','bad-project','bad-dependency','duplicate','malformed'):
        assert observed['prior-with-pin-'+case]==observed['selected-'+case]==observed['restored-pin-'+case]
    if aggregate:assert observed['prior-withdraw-pin']==observed['selected-normal']
    accepted=dict(aggregate=aggregate,cases=observed,head=config['candidate'],retired=config['retired'])
    (dest/'result.json').write_text(json.dumps(accepted,indent=2)+'\n')
    return accepted
def installed(root,pin,archive):
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin['sha256']
    run=subprocess.run([sys.executable,'-B',root/'.github/scripts/install-tools.py','--archive-only','--archive',archive],cwd=root,capture_output=True)
    assert run.returncode==0,run.stderr[-900:]
    assert (root/oldtool).is_file() and (root/'tools/.release-sha256').read_text().strip()==pin['sha256']
def get_archive(pin,dest):
    asset=dest/(pin['sha256']+'.tar.gz')
    if not asset.exists():
        subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p','trureturing-tools.tar.gz','-O',asset],check=True)
    return asset
def hosted():
    conf=json.loads((here/'selection.json').read_bytes())
    root=Path.cwd();dest=Path(os.environ['RUNNER_TEMP'])/'analysis-keys'
    if not dest.exists():dest.mkdir()
    env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root),MISE_OVERRIDE_CONFIG_FILENAMES='mise.toml')
    pin=json.loads((here/'historical-pin.json').read_bytes())
    former=(here/'former.toml').read_bytes();original=(here/'original.sh').read_text()
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==conf['retired']
    assert not (root/'Meta/tools-release.json').exists() and not (root/'tools').exists()
    before=run_entries(root,dest/'retired',conf,original,former,env,False)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        work=Path(tmp)/'aggregate';work.mkdir()
        for f in files:
            target=work/f;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(root/f,target)
        (work/'Meta/tools-release.json').write_text(json.dumps(pin))
        # Restore the historical FILEMAP from the candidate for the real aggregate installer.
        (work/'Meta/FILEMAP.toml').write_bytes((here/'aggregate-filemap.toml').read_bytes())
        subprocess.run(['git','init','-q',work],check=True)
        archive=get_archive(pin,dest)
        installed(work,pin,archive)
        after=run_entries(work,dest/'aggregate',conf,original,former,env|dict(MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_CEILING_PATHS=str(work)),True)
        assert before['cases']['selected-normal']==after['cases']['selected-normal']
    with open(os.environ['GITHUB_OUTPUT'],'ab') as dst:
        dst.write((dest/'retired/selected-normal.actions').read_bytes())
if __name__=='__main__':hosted()
