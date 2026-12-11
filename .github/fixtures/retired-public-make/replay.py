"""Measure real Make commands on one frozen retirement tree and its controls."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import runpy
import signal
import sys
import subprocess
import tarfile
import time

origin = runpy.run_path(str(Path(__file__).with_name('provenance.py')))
root = Path.cwd()
out = Path(os.environ['RUNNER_TEMP'])/'retirement-results'
out.mkdir(exist_ok=True)
config = json.loads(os.environ['RETIREMENT_REFS'])
case = os.environ['RETIREMENT_CASE']
expected = config[case] if case in ('historical','rollback','restored') else config['retired']
product = Path('.lake/build/lib/lean/D5Checks/CompareLocalDecls.olean')
input_file = Path('src/D5Checks/CompareLocalDecls.lean')
lock = 'Meta/tools-release.json'
cache = Path('build/tools-releases')
env_keys = ('BASE','CHECK_BASE','PURPOSE','FULL_BUILD','STRATALINT_ACCEPT_COLD_BUILD','LAKE_CACHE_DIR','LAKE_RESTORE_ARTIFACTS','LEAN_NUM_THREADS')

def git(*args):
    return subprocess.check_output(['git',*args], text=True).strip()

def save():
    temp = out/'results.part'
    temp.write_text(json.dumps(result,indent=2)+'\n')
    temp.replace(out/'results.json')

def digest(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def hash_artifacts():
    names = ['.lake/build/stratalint/scoped-lean-report.json','build/stratalint-ci/local-gate.json',str(product)]
    found = {p:digest(Path(p)) for p in names if Path(p).is_file()}
    for folder in (Path('.lake/build/lean-inspector'), Path('.lake/build/lib/lean/D5Checks')):
        if folder.is_dir():
            found.update({str(p):digest(p) for p in folder.rglob('*.olean') if p.is_file()})
    return found

def run(label, command):
    row = {'argv':command,'exit':None,'timed_out':False,'markers':[]}
    result['commands'][label] = row
    save()
    started=time.monotonic()
    with (out/(label+'.log')).open('wb') as log:
        proc=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
        for data in proc.stdout:
            log.write(data)
            log.flush()
            line=data.decode(errors='replace').rstrip()
            if line.startswith(('CI_','LEAN_INSPECTOR_STAGE ','LEAN_CACHE ','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','make: ***','error:','Usage: trureturing-compiled-judge-runtime','Installed tools')):
                row['markers'].append(line[:1600])
                print(line[:4000],flush=True)
                save()
        row['exit']=proc.wait()
    row['seconds']=round(time.monotonic()-started,2)
    row['log_sha256']=digest(out/(label+'.log'))
    installer = re.compile(rb'(?:python[0-9.]*\s+(?:-[IB]\s+)*|/)[^\n ]*\.github/scripts/install-tools\.py[^\n]*')
    with (out/(label+'.log')).open('rb') as lines:
        indicators = {match.group()[:600].decode(errors='replace') for line in lines
                      for pattern in (origin['AGGREGATE_LOG'], installer) for match in pattern.finditer(line)}
    row['aggregate_indicators'] = sorted(indicators)
    save()
    return row

if sys.argv[1:] == ['--warm-public-make']:
    result = json.loads((out/'results.json').read_bytes())
    assert result['refs'] == config and result['revision'] == config['retired'] == git('rev-parse','HEAD')
    assert result['tree'] == config['tree'] == git('rev-parse','HEAD^{tree}') and result['initial_clean']
    assert git('status','--porcelain') == '' and not Path('Meta/tools-release.json').exists()
    assert result['compiler_scope']['plan_sha256'] == digest(out/'current-lean-plan.json')
    native = json.loads((out/'native-seed.json').read_bytes())
    command = native['commands']['registered-restore']
    assert native['end_clean'] and native['source']==config and command['exit']==0 and '--version' not in command['argv']
    assert all(native['commands']['after-'+name]['exit']==0 for name in native['entries'])
    inventory = [json.loads(line.removeprefix('LEAN_CACHE ')) for line in (out/'restored-inventory.log').read_text().splitlines() if line.startswith('LEAN_CACHE ')]
    assert any(r['mathlib_olean_state'] == 'warm' and r['mathlib_missing_olean_files'] == 0 for r in inventory)
    pin = json.loads(subprocess.check_output(['git','show',config['base']+':Meta/tools-release.json']))
    archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
    assert not archive.exists()
    before_cache=Path('tools').exists()
    first=run('protected-prefetch',['python3','.github/scripts/install-tools.py','--cache-revision',config['base']])
    assert first['exit']==0 and digest(archive)==pin['sha256']
    result['protected_archive']={'bytes':archive.stat().st_size,'sha256':digest(archive),'tools_before_cache':before_cache,'tools_after_cache':Path('tools').exists()}
    save()
    entry = os.environ['PUBLIC_COMMAND']
    assert entry in ('test','gate')
    observed = run(entry,['make',entry])
    print('PUBLIC_MAKE_EXIT', observed['exit'], flush=True)
    sys.exit(0 if observed['exit'] == 0 else 1)

revision=git('rev-parse','HEAD')
assert revision==expected and git('status','--porcelain')==''
assert not any(Path(name).exists() for name in ['tools','.lake',str(cache)])
assert all(key not in os.environ for key in env_keys)
assert git('rev-parse','origin/dev')==config['base']
assert (case=='historical')==Path(lock).is_file()
result={'case':case,'refs':config,'revision':revision,'tree':git('rev-parse','HEAD^{tree}'),
        'platform':platform.system(),'arch':platform.machine(),'origin_dev':git('rev-parse','origin/dev'),
        'initial_clean':True,'env':{key:os.environ.get(key) for key in env_keys},'commands':{}}
save()
event_file=out/'aggregate-events.jsonl'
event_file.touch()
watcher=subprocess.Popen(['node',Path(__file__).with_name('watch.cjs'),root,event_file],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
assert watcher.stdout.readline()==b'ready\n'
source=None
try:
    if case=='historical':
        pin=json.loads(Path(lock).read_bytes())
        assert pin==config['historical_pin']
        install=run('install',['make','install-tools'])
        if install['exit']==0:
            archive=cache/(pin['sha256']+'.tar.gz')
            assert digest(archive)==pin['sha256']==Path('tools/.release-sha256').read_text().strip()
            member='tools/lean-inspector/build_inputs.py'
            with tarfile.open(archive) as tar:
                raw=tar.extractfile(member).read()
            assert raw==Path(member).read_bytes()
            result['installed_member']={'path':member,'sha256':digest(Path(member))}
            toolchain=run('historical-toolchain',['bash','tools/scripts/workflow/install-lean-toolchain.sh','lean-toolchain'])
            if toolchain['exit']==0:
                os.environ['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+os.environ['PATH']
                run('historical-test',['make','test','BASE=HEAD'])
    elif case=='cache-contract-filemap':
        profile=Path('Meta/cache-publish-contracts/mise.toml')
        assert digest(profile)==config['cache_contract_filemap_sha256']
        run('filemap',['make','filemap-conform'])
        run('unit',['make','ci-unit','UNIT=filemap'])
        assert digest(profile)==config['cache_contract_filemap_sha256']
    elif case=='tool-source-headroom':
        import sys
        directory=Path(__file__).resolve().parent
        sys.path.insert(0,str(directory))
        try:
            probe=runpy.run_path(str(directory/'cold_replay.py'))
            result['headroom']=probe['replay'](root,out,config['headroom_reference'])
        finally:
            sys.path.remove(str(directory))
        save()
    elif case == 'documented-compiled-judge':
        definition = config[case]
        observer = Path(__file__).with_name('cold_compiled_judge.py')
        assert digest(observer) == definition['verifier_sha256']
        assert digest(root/definition['profile_path']) == definition['profile']
        probe = runpy.run_path(str(observer))
        result[case] = probe['qualify_checkout'](root, out/case, definition['reference'])
        save()
    elif case == 'six-path-test-projects':
        probe = runpy.run_path(str(Path(__file__).with_name('six_path')/'cold_test_project.py'))
        assert digest(root/probe['PROFILE']) == config[case]['profile']
        result[case] = probe['qualify_checkout'](root, out/case, config[case]['reference'])
        save()
    elif case == 'nyx-broker':
        probe = runpy.run_path(str(Path(__file__).with_name('cold_nyx.py')))
        result[case] = probe['replay'](root, out, config[case])
        save()
    elif case in ('documented-selftest','documented-compile-proof','documented-check-fast','documented-search-brief','documented-manifest-route','documented-serial-lean','documented-test-project','documented-contribution-queue', 'contribution-queue-xunit', 'documented-transcript-selfaudit', 'documented-tools-help', 'documented-managed-build-reference'):
        command = case.removeprefix('documented-').replace('-', '_')
        script = 'cold_queue_xunit.py' if case == 'contribution-queue-xunit' else 'cold_' + command + '.py'
        probe = runpy.run_path(str(Path(__file__).with_name(script)))
        assert digest(root/probe['PROFILE']) == config[case]['profile']
        result[case] = probe['qualify_checkout'](root, out/case, config[case]['reference'])
        save()
    elif case == 'documented-solution-test':
        directory = Path(__file__).with_name('solution-test')
        probe = runpy.run_path(str(directory/'cold_solution_test.py'))
        assert digest(root/'docs/CONTRIBUTING.md') == config[case]['profile']
        phase=os.environ.get('SOLUTION_PHASE')
        if phase:
            result[case]=probe['qualify_checkout'](root,out/case,config[case]['reference'],phase)
        else:
            for name in ('current','rollback','restored'):
                record=json.loads((out/case/name/'host-observation.json').read_bytes())
                assert record['case']==case and record['revision']==revision and record['tree']==result['tree']
                assert record['refs']==config and record['origin_dev']==result['origin_dev'] and record['initial_clean']
                assert (record['platform'],record['arch'])==(result['platform'],result['arch'])
                assert not record['final']['git_status'] and not record['final']['lock']
                received=json.loads((out/case/name/'phase-receipt.json').read_bytes())
                assert record[case]==received and set(received['phases'])=={name}
                def required(ok,message):
                    if not ok: raise ValueError(message)
                origin['check_active_materials'](record,name,{config[k]['sha256'] for k in ('base_pin','historical_pin')},required)
            result[case]=probe['finish_phases'](out/case,config[case]['reference'])
        save()
    elif case == 'allocator-low-space-remedy':
        folder = Path(__file__).with_name('allocator-remedy')
        sys.path.insert(0, str(folder))
        try:
            from worktree_admission import restricted_volume
            from verify_remedy import verify
            probe = runpy.run_path(str(folder/'verify_final.py'))
            assert {name: digest(root/name) for name in config[case]['profiles']} == config[case]['profiles']
            output = out/case
            output.mkdir()
            with restricted_volume() as point:
                (output/'low-volume.json').write_text(json.dumps(str(point)))
                payload = probe['qualify_checkout'](root, output=output)
            verify(payload, output)
            result[case] = payload
            save()
        finally:
            sys.path.pop(0)
    elif case in ('documented-clean-all', 'documented-clean-lanes'):
        if case == 'documented-clean-all':
            profile, script = 'Meta/host-clean-all/mise.toml', 'verify_final.py'
        else:
            profile, script = 'Meta/clean-lanes/mise.toml', 'cold_clean_lanes.py'
        assert digest(root/profile) == config[case]['profile']
        probe = runpy.run_path(str(Path(__file__).with_name(script)))
        result[case] = probe['qualify_checkout'](root, output=out/case)
        save()
    elif case=='protected-report':
        probe=runpy.run_path(str(Path(__file__).with_name('retired_report.py')))
        reference=Path(__file__).with_name('protected-report-reference.json')
        assert digest(reference)==config['protected_reference_sha256']
        result['protected_report']=probe['exercise'](run,out,reference)
        save()
    elif case == 'worktree-protocol':
        result['protocol']={}
        reference=Path(__file__).with_name('existing-worktree-reference.json')
        assert digest(reference)==config['existing_worktree_reference_sha256']
        reference=Path(__file__).with_name('fresh-worktree-reference.json')
        assert digest(reference)==config['fresh_worktree_reference_sha256']
        for operation, source in [('pending','worktree_pending.py'),('checkpoint','worktree_checkpoint.py'),('stale','stale_service.py'),
                                  ('publish','worktree_publish.py'),('finalize','finalize_service.py'),
                                  ('admission','worktree_admission.py'),('resume','worktree_resume.py'),
                                  ('existing-tools','worktree_existing_tools.py'),('fresh','worktree_fresh.py'),
                                  ('pool','worktree_pool.py'),('first','worktree_fresh.py'),('peer','worktree_fresh.py'),('named','worktree_fresh.py'),('registered-base','worktree_registered_base.py'),('destination','worktree_destination.py'),('fresh-base','worktree_fresh_base.py'),('named-removal','worktree_named_removal.py'),('explicit-sweep','worktree_explicit_sweep.py')]:
            probe=runpy.run_path(str(Path(__file__).with_name(source)))
            result['protocol'][operation]=probe['exercise'](run,out,**({'implicit':operation!='named','peer':operation!='first'} if operation in ('first','peer','named') else {}))
            key='revision' if operation in ('stale','publish','finalize') else 'head'
            assert result['protocol'][operation][key]==revision
            save()
    elif case == 'worktree-service':
        probe = runpy.run_path(str(Path(__file__).with_name('worktree_service.py')))
        result['service'] = probe['exercise'](run, out)
    elif case.startswith('gate-'):
        purpose=case.removeprefix('gate-')
        args=[] if purpose=='pull-request' else ['PURPOSE=push']
        run('plan',['make','gate-plan',*args])

        preparation = run('production-dependencies', [
            'env', 'STRATALINT_ACCEPT_COLD_BUILD=1', 'bash',
            '.github/actions/lean-compile-layer/prepare-dependencies.sh'])
        if preparation['exit'] != 0:
            raise RuntimeError('production compiler dependency preparation failed')
        inventory = run('restored-inventory', [
            'env', 'STRATALINT_ACCEPT_COLD_BUILD=1', 'make', 'lean-cache-ensure', 'FULL_BUILD=1'])
        inventories = [json.loads(line.removeprefix('LEAN_CACHE ')) for line in
            (out/'restored-inventory.log').read_text(errors='replace').splitlines() if line.startswith('LEAN_CACHE ')]
        assert inventory['exit'] == 0 and any(
            item.get('mathlib_olean_state') == 'warm' and item.get('mathlib_missing_olean_files') == 0
            for item in inventories), 'compiler dependency inventory is still cold'
        def component(profile,tools):
            return ['env','MISE_ACTIVATE_AGGRESSIVE=1','mise','-C','Meta/'+profile,'exec',*tools,'--','/usr/bin/env','-C',str(root)]
        changed = str(out/'changed')
        plan = str(out/'current-lean-plan.json')
        targets = str(out/'compiler-targets.txt')
        commands = [
            ('reg-interface',['make','install-reg-interface']),
            ('reg-lake-sources',['lake','-d','Reg','env','true']),
            ('changed', component('local-gate',['http:chrono-ci']) +
                ['chrono-ci','worktree-paths',config['base'],changed]),
            ('write-lean-plan', component('local-gate',['http:trureturing-ci-check','http:trureturing-scribe-lean-inputs']) +
                ['CI_BASE='+config['base'],'trureturing-ci-check','write-lean-plan',changed,plan]),
            ('compiler-scope',['bash','-ec','destination=$1; shift; exec "$@" > "$destination"','sh',targets] +
                component('hosted-lean-cache-scope',['http:trureturing-compiled-judge-runtime']) +
                ['trureturing-compiled-judge-runtime','cache-scope',str(root),plan]),
        ]
        for name,command in commands:
            assert run(name,command)['exit'] == 0, name
        selected = json.loads(Path(plan).read_bytes())
        assert (len(selected['targets']),len(selected['programs'])) == (7245,142)
        assert Path(targets).stat().st_size > 0
        result['compiler_scope'] = dict(reports=len(selected['targets']),programs=len(selected['programs']),
            targets=len(Path(targets).read_text().split()),sha256=digest(Path(targets)),plan_sha256=digest(Path(plan)))
        save()
    elif case=='test':
        run('test',['make','test'])
    else:
        assert case in ('program','rollback','restored') and not product.exists()
        source=input_file.read_bytes()
        input_file.write_bytes(source+b'\n-- Rebuild the actual host program.\n')
        run('program',['make','test','BASE=HEAD'])
finally:
    if source is not None:
        input_file.write_bytes(source)
    watcher.stdin.close()
    assert watcher.wait(timeout=10)==0
    result['events']=[json.loads(line) for line in event_file.read_text().splitlines()]
    result['final']={'tools':Path('tools').exists(),'stamp':Path('tools/.release-sha256').exists(),
                     'lock':Path(lock).is_file(),'git_status':git('status','--porcelain'),
                     'archives':{p.name:digest(p) for p in cache.glob('*.tar.gz')}}
    save()
    if case!='historical':
        try:
            archives=origin['archive_observations'](result['events'],result['final']['archives'])
            result['provenance']=origin['attribution'](Path('tools'),archives)
        except (ValueError,OSError,RuntimeError,subprocess.SubprocessError,tarfile.TarError) as error:
            result['provenance']={'files':{},'links':{},'verified_files':{},'verified_links':{},
                                  'component_archives':{},'unattributed_files':[],'unattributed_links':[],
                                  'verification_errors':[{'message':str(error),'type':type(error).__name__}]}
        save()
    result['artifacts']=hash_artifacts()
    if product.is_file():
        (out/'CompareLocalDecls.olean').write_bytes(product.read_bytes())
    log=out/'program.log'
    result['rollback_diagnostic']=log.is_file() and b'Usage: trureturing-compiled-judge-runtime' in log.read_bytes()
    assert not git('diff','HEAD','--name-only')
    save()
