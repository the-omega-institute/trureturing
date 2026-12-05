"""Compare actual release entries to the published bundle and retain bound source coordinates."""
from pathlib import Path
import hashlib,json,os,subprocess,tarfile
fixture=json.loads(os.environ['TRUTH_REPLAY_PAIR'])
assert os.environ['GITHUB_EVENT_NAME']=='workflow_dispatch' and os.environ['GITHUB_REF'].startswith('refs/heads/integration-ci-truth-protected-report-comparison-')
assert os.environ['PREVIEW_ADMISSION']=='failure'
source=fixture['source']['tagCommit']['oid']
tag=fixture['source']['tagName']
tmp=Path(os.environ['RUNNER_TEMP']);assets=tmp/'truth-assets'
release=tmp/'truth-public-mirror';assert release.is_dir()
repo=os.environ['GITHUB_REPOSITORY']

def digest(blob):
    return 'sha256:'+hashlib.file_digest(blob,'sha256').hexdigest()
def sums(archive):
    with tarfile.open(archive,'r|gz') as tar:
        result={}
        for member in tar:
            if not member.isfile():continue
            name=member.name.removeprefix('./')
            assert '/' not in name and name and name not in result
            with tar.extractfile(member) as data:result[name]=(member.size,digest(data))
    return result
for name,expected in fixture['assets'].items():
    p=release/name;assert p.stat().st_size==expected['bytes']
    with p.open('rb') as f:assert digest(f)==expected['digest']
pub='truth-release-publication.v1.json'
old=json.loads((release/pub).read_bytes());new=json.loads((assets/pub).read_bytes())
assert old['source_commit']==source and 'truth-release-'+old['release_digest'][7:]==tag and old['producer_commit']==os.environ['SIGNED_PRODUCER']
assert os.environ['SIGNED_REFERENCE'].startswith('ghcr.io/the-omega-institute/trureturing/truth-release@sha256:')
assert new['source_commit']==os.environ['TRUTH_REPLAY_CHECKOUT'] and new['producer_commit']==os.environ['TRUTH_TOOLS_COMMIT']
a=sums(next(release.glob('*.tar.gz')));b=sums(next(assets.glob('*.tar.gz')))
assert a.keys()==b.keys()
assert a['raw-lean-report.json']==b['raw-lean-report.json']
with (assets/'DAG.md').open('rb') as f:assert digest(f)==fixture['assets']['DAG.md']['digest']
used=tmp/'truth-base'/'reuse.json'
assert used.is_file()
reused=len(json.loads(used.read_bytes()))
assert reused>0
if os.environ['TRUTH_REPLAY_ROLE']=='standalone':
    assert not Path('Meta/tools-release.json').exists() and not Path('tools/StrataLint.Scribe/StrataLint.Scribe.csproj').exists()
    modules=json.loads(Path(os.environ['TRUTH_RELEASE_REPORT_MODULES']).read_bytes())
    assert len(modules)>=reused>0
else:
    assert Path('Meta/tools-release.json').is_file() and (Path('tools/StrataLint.Scribe/StrataLint.Scribe.csproj')).is_file()
    modules=None
summary={'reference':old,'produced':new,'counts':{'modules':len(modules) if modules else None,'reused':reused},'baseline_members':a,'candidate_members':b,'identical_members':[k for k in a if a[k]==b[k]],'signed_reference':os.environ['SIGNED_REFERENCE'],'signed_record_sha256':os.environ['SIGNED_RECORD'],'record_sha256':os.environ['TRUTH_VERIFIED_RECORD'],'role':os.environ['TRUTH_REPLAY_ROLE']}
assert len(summary['record_sha256'].removeprefix('sha256:'))==64
(tmp/'replay-proof').mkdir(exist_ok=True)
(tmp/'replay-proof'/'result.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
print(summary['role'],summary['counts'],summary['identical_members'],flush=True)
