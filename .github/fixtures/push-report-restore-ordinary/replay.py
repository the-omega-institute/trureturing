import hashlib,json,os,subprocess,sys
from pathlib import Path
root=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'report-results';out.mkdir(exist_ok=True)
mode=os.environ['REPORT_MODE'];cfg=json.loads(os.environ['REPORT_INPUT']);sha=cfg['refs'][mode]
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==sha
good=mode not in ('original','withdrawn')
def snapshot():
    base=root/'.lake/build'
    products={str(p.relative_to(base)):hashlib.sha256(p.read_bytes()).hexdigest() for p in base.glob('lean-inspector/modules/*') if p.suffix in ('.zip','.hash','.trace')}
    assert not list(base.glob('lib/lean/**/*.olean'))
    return products
if sys.argv[1]=='prepare':
    historical=mode in ('selected','historical');assert (root/'Meta/tools-release.json').exists()==historical
    if historical:subprocess.run(['make','install-tools'],check=True)
    else:subprocess.run(['make','install-inspector-manifests'],check=True)
    text=(root/'.github/workflows/ci-current.yml').read_text().split('      - id: report_cache\n',1)[1].split('\n      - ',1)[0]
    assert 'uses: ./.github/actions/lean-report-cache' in text and "github.event_name == 'pull_request' && 'restore-pr-reports' || 'restore'" in text
    (out/'real').write_text('D5.S0.Conventions.TotalCode\nD5.S3.Analytic.Fourier.ThetaDifferentialKernel\nD5.S3.Analytic.Dilation.ScalarUnitDressing\n')
    (out/'empty').write_text('');(out/'unknown').write_text('D5.NoSuchModuleForReportReplay\n')
    assert not snapshot()
elif sys.argv[1]=='products':
    (out/'cold.json').write_text(json.dumps(snapshot(),sort_keys=True))
else:
    results=json.loads(os.environ['STEP_RESULTS']);cold=json.loads((out/'cold.json').read_bytes());products=snapshot()
    (out/'result.json').write_text(json.dumps(dict(head=sha,mode=mode,head_candidate=cfg['head'],steps=results,products=cold),indent=2)+'\n')
    if good:
        assert results==dict(real='success',warm='success',empty='success',missing='failure',unknown='success'),results
        assert cold==products and any(k.endswith('TotalCode.zip') for k in products)
        assert all(k+'.hash' in products and k+'.trace' in products for k in products if k.endswith('.zip'))
    else:
        assert results['real']=='failure' and not cold and not products,results
    if mode not in ('selected','historical'):assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
