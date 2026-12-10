"""Run the selected, previous and restored published Git sources against one retired host."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import runpy
import subprocess
import tempfile
from zipfile import Path as ArchivePath

HERE=Path(__file__).resolve().parent
# The issuer copies measure.py alongside this script in the hosted fixture.
measure=HERE/'measure.py'
if not measure.is_file():measure=HERE.parent/'host-delivery/measure.py'
execute=runpy.run_path(str(measure))['execute']
evidence=runpy.run_path(str(HERE/'solution_evidence.py'))

RUNNERS={('Linux','aarch64'):'ubuntu-24.04-arm',('Darwin','arm64'):'macos-26'}

def digest(data):return hashlib.sha256(data).hexdigest()
def canonical(value):return digest(json.dumps(value,sort_keys=True,separators=(',',':')).encode())

class DirectoryEvidence:
    def __init__(self,root):self.root=root
    def read(self,name):return (self.root/name).read_bytes()
    def open(self,name):return (self.root/name).open('rb')
    def namelist(self):
        if isinstance(self.root,ArchivePath):
            return [name.removeprefix(self.root.at) for name in self.root.root.namelist()
                    if name.startswith(self.root.at) and not name.endswith('/')]
        return [str(p.relative_to(self.root)) for p in self.root.rglob('*') if p.is_file()]

def commands(command,reference):
    current=reference['editions'][reference['current']]['release']
    prior=reference['editions'][reference['previous']]['release']
    first='tools_tag='+current['version']+'\ntools_revision='+current['source_sha']+'\n'
    assert command.startswith(first)
    previous='tools_tag='+prior['version']+'\ntools_revision='+prior['source_sha']+'\n'+command[len(first):]
    return [('current',reference['current'],command),('rollback',reference['previous'],previous),('restored',reference['current'],command)]

def capture_marker(fixture,folder,edition,source,tree):
    marker=fixture/edition['marker']
    if edition['marker_sha256'] is None:
        tracked=subprocess.check_output(['git','-C',fixture,'ls-tree',source,'--',edition['marker']])
        staged=subprocess.check_output(['git','-C',fixture,'ls-files','--stage','--',edition['marker']])
        assert not tracked and not staged and not os.path.lexists(marker)
        absent={'source':source,'tree':tree,'path':edition['marker'],'tracked':False,'staged':False,'on_disk':False}
        (folder/'selected-source-marker-absent.json').write_text(json.dumps(absent,indent=2)+'\n')
        return None
    contents=marker.read_bytes()
    actual=digest(contents)
    assert actual==edition['marker_sha256']
    (folder/'selected-source-marker').write_bytes(contents)
    return actual

def qualify_checkout(root,output,reference,phase_name=None):
    root=Path(root).resolve();dest=Path(output).resolve();dest.mkdir(parents=True,exist_ok=True)
    rev=subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
    assert rev==reference['retired']
    assert not subprocess.check_output(['git','-C',root,'ls-tree','HEAD','--','Meta/tools-release.json','tools'])
    for name in ('tools','Meta/tools-release.json','build/tools-releases'):assert not os.path.lexists(root/name)
    inputs={p:digest((root/p).read_bytes()) for p in reference['inputs']}
    assert inputs==reference['inputs']
    section,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',(root/'docs/CONTRIBUTING.md').read_text())
    snippet,=re.findall(r'(?ms)^```sh\n(.*?)\n```$',section)
    assert snippet+'\n'==reference['command']
    phases={}
    versions = {tool: subprocess.check_output([tool, '--version'], cwd=root, text=True).strip()
                for tool in ('dotnet', 'mise', 'elan', 'lean', 'lake')}
    payload={'revision':rev,'system':platform.system(),'arch':platform.machine(),'reference_sha256':canonical(reference),'inputs':inputs,'phases':phases,'tool_versions':versions}
    variants=commands(reference['command'],reference)
    if phase_name is not None:
        assert phase_name in {phase for phase,_,_ in variants}
    host_tree=subprocess.check_output(['git','-C',root,'rev-parse','HEAD^{tree}'],text=True).strip()
    assert host_tree==reference['tree']
    assert not subprocess.check_output(['git','-C',root,'status','--porcelain'])
    payload['host_tree']=host_tree
    payload['workflow_run']=os.environ.get('GITHUB_RUN_ID')
    payload['workflow_attempt']=os.environ.get('GITHUB_RUN_ATTEMPT')
    for phase,edition,cmd in variants:
        if phase_name is not None and phase!=phase_name:
            continue
        data=reference['editions'][edition];selected=data['release']['source_sha']
        path=dest/phase;path.mkdir()
        # Each phase gets fresh source, artifacts and result files, and runs in
        # the same host checkout. Raw failed executions remain available.
        with tempfile.TemporaryDirectory(prefix='full-solution-') as directory:
            tmp=Path(directory)
            record=execute(root,path,tmp,cmd.rstrip('\n'),rev,selected,timeout_seconds=19800)
            fixture,=tmp.glob('trureturing-solution.*')
            marker_digest=capture_marker(fixture,path,data,selected,record['source_tree'])
            phases[phase]={'edition':edition,'source':record['source'],'marker_sha256':marker_digest,'execution_sha256':digest((path/'result.json').read_bytes())}
        receipt={k:v for k,v in payload.items() if k!='phases'}
        receipt['phases']={phase:phases[phase]}
        (path/'phase-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    if phase_name is not None:
        return receipt
    return finish_phases(dest,reference)

def finish_phases(dest,reference):
    dest=Path(dest)
    for name in ('solution-test-verified.json','solution-test-measured.json','solution-test-observed.json'):
        (dest/name).unlink(missing_ok=True)
    phases={}
    common=None
    for phase,edition,_ in commands(reference['command'],reference):
        receipt=json.loads((dest/phase/'phase-receipt.json').read_bytes())
        observed=receipt.pop('phases')
        assert set(observed)=={phase} and observed[phase]['edition']==edition
        assert receipt['revision']==reference['retired'] and receipt['reference_sha256']==canonical(reference)
        assert receipt['host_tree']==reference['tree'] and receipt['inputs']==reference['inputs']
        assert receipt['workflow_run']==os.environ.get('GITHUB_RUN_ID') and receipt['workflow_attempt']==os.environ.get('GITHUB_RUN_ATTEMPT')
        if common is None:
            common=receipt
        assert receipt==common, 'phase runner, toolchain, workflow or checkout differs'
        phases.update(observed)
    payload=common|{'phases':phases}
    (dest/'solution-test-observed.json').write_text(json.dumps(payload,indent=2)+'\n')
    measured = verify_evidence(payload, dest, reference, measurements=True)
    (dest/'solution-test-measured.json').write_text(json.dumps(measured,indent=2)+'\n')
    verify_evidence(payload,dest,reference)
    (dest/'solution-test-verified.json').write_text(json.dumps(payload,indent=2)+'\n')
    return payload

def verify_evidence(payload,output,reference,*,measurements=False):
    dest=output if isinstance(output,ArchivePath) else Path(output)
    assert payload['revision']==reference['retired'] and payload['inputs']==reference['inputs']
    assert payload['reference_sha256']==canonical(reference)
    assert payload['host_tree']==reference['tree']
    assert set(payload['phases'])=={'current','rollback','restored'}
    runner=RUNNERS[payload['system'],payload['arch']]
    assert all(runner in reference['lanes'][lane]['qualifications'] for lane in ('fixed','ordinary'))
    assert set(payload['tool_versions']) == {'dotnet','mise','elan','lean','lake'} and all(payload['tool_versions'].values())
    assert len(reference['historical']['platforms'])==6
    anchor=reference['rollback_adoption']
    assert (reference['current'],reference['previous'])==(anchor['current'],anchor['previous'])
    for edition in (reference['current'],reference['previous']):
        pin=reference['editions'][edition]['release']
        assert anchor['editions'][edition]['source']==pin['source_sha'] and anchor['editions'][edition]['sha256']==pin['sha256']
    assert anchor['previous_pin_blob']==reference['editions'][reference['current']]['release']['previous_pin']==anchor['editions'][reference['previous']]['blob']
    candidate={'head':reference['retired'],'inputs':reference['inputs']}
    facts={}
    for phase,edition,command in commands(reference['command'],reference):
        data=reference['editions'][edition];release=data['release'];folder=dest/phase;observed=payload['phases'][phase]
        individual=json.loads((folder/'phase-receipt.json').read_bytes())
        assert individual==payload|{'phases':{phase:observed}}
        assert observed['edition']==edition and observed['source']==release['source_sha']
        assert observed['marker_sha256']==data['marker_sha256']
        if data['marker_sha256'] is None:
            absent=json.loads((folder/'selected-source-marker-absent.json').read_bytes())
            assert absent=={'source':release['source_sha'],'tree':data['tools_tree'],'path':data['marker'],'tracked':False,'staged':False,'on_disk':False}
            assert not (folder/'selected-source-marker').exists()
        else:
            assert data['marker_sha256']==digest((folder/'selected-source-marker').read_bytes())
        assert observed['execution_sha256']==digest((folder/'result.json').read_bytes())
        old={'makefile':data['makefile'],'sln':data['sln'],'tests':data['test_projects'],'tools_tree':data['tools_tree']}
        raw = DirectoryEvidence(folder)
        expected = data['test_inventories'][runner]
        measured = evidence['measured_suite'](raw, command, candidate, release, old)
        measured['matches_original_tests'] = (
            measured['cases'] == expected['cases']
            and measured['test_inventory_sha256'] == expected['test_inventory_sha256']
        )
        if measurements:
            facts[phase] = measured
        else:
            assert measured['matches_original_tests'] and measured['all_projects_executed'], (phase, measured, expected)
            facts[phase] = evidence['complete_suite'](raw, command, candidate, release, old, data['owners'])
            facts[phase]['test_inventory_sha256'] = measured['test_inventory_sha256']
    assert facts['current']['source']==facts['restored']['source']!=facts['rollback']['source']
    return facts

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=('phase','finish'))
    parser.add_argument('reference',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('phase',nargs='?',choices=('current','rollback','restored'))
    args=parser.parse_args()
    selection=json.loads(args.reference.read_bytes())
    if args.mode=='phase':
        assert args.phase is not None
        qualify_checkout(Path.cwd(),args.output,selection,args.phase)
    else:
        assert args.phase is None
        finish_phases(args.output,selection)
