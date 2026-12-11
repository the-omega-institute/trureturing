def stage_ordinary_candidates(out,row,provenance,config):
    import hashlib
    import json
    import os
    import re
    import shutil
    import subprocess
    import tarfile
    from pathlib import Path
    import tempfile

    assert row['case']=='admission' and row['revision']==config['ordinary'] and row['platform']=='Linux' and row['arch']=='aarch64'
    folder=Path(os.environ['RUNNER_TEMP'])/'verified-ordinary-reports'
    checkpoint=json.loads((folder/'checkpoint.json').read_bytes())
    identity=checkpoint['identity']
    assert identity==config['identity'] and checkpoint['stage']==1 and identity['os']=='Linux' and identity['arch']=='aarch64'
    assert identity['issuer']==provenance['component_sha256'] and identity['report_index']==provenance['report_candidates']['index']
    assert provenance['producer']==config['producer'] and provenance['index_digest']==config['index']
    assert [p['sha256'] for p in checkpoint['batches']]==config['batches']
    packed=folder/'delta.tar.zst'
    with packed.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==checkpoint['sha256']
    files=set(checkpoint['files'])
    pattern=re.compile(r'(?:Reg/)?\.lake/build/lean-inspector/modules/([A-Za-z_][A-Za-z0-9_.]*)\.zip\Z')
    selected={}
    destination_names=set()
    changes=set(config['changed'])
    for name in files:
        match=pattern.fullmatch(name)
        if match is None or match[1] in changes:continue
        suffixes=('', '.hash', '.trace')
        if all(name+suffix in files for suffix in suffixes):
            for suffix in suffixes:
                target='.lake/build/lean-inspector/report-candidates/'+match[1]+'.zip'+suffix
                assert target not in destination_names
                destination_names.add(target)
                selected[name+suffix]=target
    wanted=dict(selected)
    assert len(wanted)>3*6000 and len(wanted)%3==0
    with subprocess.Popen(['zstd','-q','-dc',packed],stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout,mode='r|') as archive:
            for member in archive:
                if member.name not in wanted:continue
                assert member.isreg()
                dest=safe_output(wanted.pop(member.name))
                dest.parent.mkdir(exist_ok=True,parents=True)
                with tempfile.NamedTemporaryFile(dir=dest.parent,delete=False) as target:
                    shutil.copyfileobj(archive.extractfile(member),target)
                Path(target.name).replace(dest)
        while process.stdout.read(1024*1024):pass
        assert process.wait()==0 and not wanted
    packed.unlink()
    row['ordinary_report_candidates']=dict(id=config['asset'],digest=config['digest'],fixed=identity['revision'],
         modules=len(selected)//3,excluded=len(config['changed']),ordinary=row['revision'],producer=provenance['producer'],
         fixed_plan=identity['plan'],ordinary_plan=provenance['plan_sha256'],index=provenance['report_candidates']['index'],
         paths_sha256=hashlib.sha256(('\n'.join(sorted(selected))+'\n').encode()).hexdigest())
    print('Rechecking same-plan ordinary reports with the ordinary native classifier',row['ordinary_report_candidates'],flush=True)
    result=row['ordinary_report_candidates']
    assert result['modules']==config['triplets'] and result['paths_sha256']==config['paths_sha256'] and not result['excluded']


"""Transfer only generated Lake outputs between preparation jobs on the same macOS checkout."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tarfile

LAKE_OUTPUTS = (Path('.lake/build'), Path('Reg/.lake/build'))


def disk_digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def safe_output(name):
    path = Path(name)
    if (str(path) != name or path.is_absolute() or '..' in path.parts
            or not any(path.is_relative_to(root) and path != root for root in LAKE_OUTPUTS)):
        raise ValueError('Unexpected Lake output '+name)
    if path.resolve() != Path.cwd() / path:
        raise ValueError('Lake output crosses a symlink '+name)
    return path


def inventory():
    result = {}
    for root in LAKE_OUTPUTS:
        for directory, _, names in os.walk(root):
            for name in names:
                path = Path(directory) / name
                meta = path.lstat()
                if stat.S_ISREG(meta.st_mode):
                    result[path.as_posix()] = (meta.st_size, meta.st_mtime_ns, meta.st_mode)
    return result


def write_delta(destination, names):
    with destination.open('wb') as stream:
        codec = subprocess.Popen(['zstd','-q','-1','-T2','-c'], stdin=subprocess.PIPE, stdout=stream)
        try:
            with tarfile.open(fileobj=codec.stdin, mode='w|', dereference=True) as archive:
                for name in sorted(names):
                    archive.add(safe_output(name), arcname=name, recursive=False)
        finally:
            codec.stdin.close()
            if codec.wait():
                raise RuntimeError('Failed to compress macOS preparation')


def apply_delta(source, names):
    codec = subprocess.Popen(['zstd','-q','-d','-c',source],stdout=subprocess.PIPE)
    remaining = set(names)
    try:
        with tarfile.open(fileobj=codec.stdout, mode='r|') as archive:
            for member in archive:
                if member.name not in remaining or not member.isreg():
                    raise ValueError('Unexpected preparation archive member '+member.name)
                remaining.remove(member.name)
                path = safe_output(member.name)
                path.parent.mkdir(parents=True,exist_ok=True)
                with path.open('wb') as sink:
                    shutil.copyfileobj(archive.extractfile(member),sink)
                path.chmod(member.mode & 0o777)
                os.utime(path,(member.mtime,member.mtime))
        # Consume the tar trailer before checking the decompressor.
        while codec.stdout.read(1024*1024):
            pass
    finally:
        codec.stdout.close()
        if codec.wait():
            raise RuntimeError('Failed to read macOS preparation')
    if remaining:
        raise ValueError('Incomplete macOS preparation')


def restore_checkpoint(folder, identity, stage, out, row):
    record = json.loads((folder / 'checkpoint.json').read_bytes())
    assert record['identity'] == identity and record['stage'] == stage
    archive = folder / 'delta.tar.zst'
    assert disk_digest(archive) == record['sha256']
    for name in record['removed']:
        safe_output(name).unlink(missing_ok=True)
    apply_delta(archive,record['files'])
    archive.unlink()
    archived = record['batches']
    assert [batch['index'] for batch in archived] == list(range(len(archived)))
    for batch in archived:
        assert batch['driver'] == 'direct' and batch['exit'] == 0
        name = 'prewarm-'+str(batch['index'])+'-direct.log'
        assert disk_digest(folder/name) == batch['log_sha256']
        shutil.copyfile(folder/name,out/name)
    parked, = record['parked']
    listing = 'generated-report-tools-after-prewarm.json'
    assert disk_digest(folder/listing) == parked['sha256']
    shutil.copyfile(folder/listing,out/listing)
    row['prepare_portions'] = record['prepare_portions']
    assert len(row['prepare_portions']) == stage+1
    row['direct_prewarm'] = archived
    row['parked_report_workspaces'] = [parked]
    return set(record['files']), set(record['removed'])


def stage_fixed_candidates(out,row,provenance,config):
    import hashlib
    import json
    import os
    import re
    import shutil
    import subprocess
    import tarfile
    from pathlib import Path
    import tempfile

    assert row['case']=='admission' and row['revision']==config['ordinary'] and row['platform']=='Linux' and row['arch']=='aarch64'
    folder=Path(os.environ['RUNNER_TEMP'])/'verified-fixed-reports'
    checkpoint=json.loads((folder/'checkpoint.json').read_bytes())
    identity=checkpoint['identity']
    assert identity==config['identity'] and checkpoint['stage']==7 and identity['os']=='Linux' and identity['arch']=='aarch64'
    assert identity['issuer']==provenance['component_sha256'] and identity['report_index']==provenance['report_candidates']['index']
    assert provenance['producer']==config['producer'] and provenance['index_digest']==config['index']
    assert [p['sha256'] for p in checkpoint['batches']]==config['batches']
    packed=folder/'delta.tar.zst'
    with packed.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==checkpoint['sha256']
    files=set(checkpoint['files'])
    pattern=re.compile(r'(?:Reg/)?\.lake/build/lean-inspector/modules/([A-Za-z_][A-Za-z0-9_.]*)\.zip\Z')
    selected={}
    destination_names=set()
    changes=set(config['changed'])
    for name in files:
        match=pattern.fullmatch(name)
        if match is None or match[1] in changes:continue
        suffixes=('', '.hash', '.trace')
        if all(name+suffix in files for suffix in suffixes):
            for suffix in suffixes:
                target='.lake/build/lean-inspector/report-candidates/'+match[1]+'.zip'+suffix
                assert target not in destination_names
                destination_names.add(target)
                selected[name+suffix]=target
    wanted=dict(selected)
    assert len(wanted)>3*6000 and len(wanted)%3==0
    with subprocess.Popen(['zstd','-q','-dc',packed],stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout,mode='r|') as archive:
            for member in archive:
                if member.name not in wanted:continue
                assert member.isreg()
                dest=safe_output(wanted.pop(member.name))
                dest.parent.mkdir(exist_ok=True,parents=True)
                with tempfile.NamedTemporaryFile(dir=dest.parent,delete=False) as target:
                    shutil.copyfileobj(archive.extractfile(member),target)
                Path(target.name).replace(dest)
        while process.stdout.read(1024*1024):pass
        assert process.wait()==0 and not wanted
    packed.unlink()
    row['fixed_report_candidates']=dict(id=config['asset'],digest=config['digest'],fixed=identity['revision'],
         modules=len(selected)//3,excluded=len(config['changed']),ordinary=row['revision'],producer=provenance['producer'],
         fixed_plan=identity['plan'],ordinary_plan=provenance['plan_sha256'],index=provenance['report_candidates']['index'],
         paths_sha256=hashlib.sha256(('\n'.join(sorted(selected))+'\n').encode()).hexdigest())
    print('Rechecking fixed reports with the ordinary native classifier',row['fixed_report_candidates'],flush=True)

def prepare_mac_reports(out,row,plan,save,producer):
    phase = int(os.environ['HISTORY_PREPARE_PHASE'])
    assert os.uname().sysname == 'Linux' and phase in range(39)
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip() == row['revision']
    project = row['project_cache']
    identity = dict(case=row['case'],revision=row['revision'],base=row['base'],pin=row['pin'],
                    plan=project['plan_sha256'],plan_artifact=project['plan_artifact'],
                    run=os.environ['GITHUB_RUN_ID'],attempt=os.environ['GITHUB_RUN_ATTEMPT'],
                    controller=os.environ['GITHUB_SHA'],report_index=project['report_candidates']['index'],
                    issuer=project['component_sha256'],os=row['platform'],arch=row['arch'])
    tmp = Path(os.environ['RUNNER_TEMP'])
    before = inventory() if phase < 38 else {}
    if phase==0:
        stage_fixed_candidates(out,row,project,{'asset': 16391749411, 'digest': 'sha256:ed3a181755670b819fd98d203c946b6dae8b95b27953a9e6441863bd6aaaaa4f', 'producer': '09fc31286a7ac791a9777f02bca7f1c99af95abd', 'index': 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657', 'identity': {'case': 'admission', 'revision': '1c607bcf3c4e7c40ff1319bd7633f25409f00a29', 'base': 'd22b9bf770a552f17f23a714c0ca3d79df71db6f', 'pin': {'version': 'v0.1.1-pr.164.359.g8be98d7c26f0', 'sha256': 'c329d93098e252c95cc2014c9c08b43ad32c74737283a3c8dbd84c01c08a4065', 'source_sha': '8be98d7c26f034d2b2fc3cf52b021f2b5e6c9d73', 'previous_pin': '542926765c75d71196d2041ca94f157a1a358863'}, 'plan': 'fbd06d7c21f3f11b99b9a3325f147da0d0f93452229f9cb386622627cd12645f', 'plan_artifact': 16358947852, 'run': '48456792095', 'attempt': '1', 'controller': '108c42f46e971d95cf2d0940966d23059c92f4f8', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'os': 'Linux', 'arch': 'aarch64'}, 'batches': ['c9422a8a8ed41b25fb0c91f8439423b2a662d6b4cdf0ae895ac8d44091d59074', 'cc719bd2f797dbfc43bd04908610af7f700f136c43f3c08c6d27e8836547dbf0', '0413d940dd1b9a26e114828a08c73e6980d3c7f8a21f440c63a825f2b0b0e5b8', 'dad392e1fc157669323a60540bdc974fa1dc2e8b43063a5ba5f58fc5b5f315c8', '67eb8b958a9c5bceddbb1abed5001c0af6e9ebf796e46dcdcf8d9e8d326e334a', 'bd11ecced9e04b5c2d3bbf62bc2d1e5ebaa78383231c48d414c64977b5c78f5e', 'd860cf8989483bfe0e93b2b3714bd4d27097813a605bb6318e08635ca782da2c', 'a0e03bc7826065c1b7e0feb1daaf9302c75035d8f76cae29728f23dc9c9108a5'], 'ordinary': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'changed': ['D5.S0.Rewriting.Quotients.SplitSurjectionFactorization', 'D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence', 'D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic', 'D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance', 'D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Cycles', 'D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation', 'D5.S1.FixedPoints.CyclicFiniteChainExactPeriods', 'D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts', 'D5.S1.FixedPoints.CyclicFiniteChains', 'D5.S1.FixedPoints.FairPruningStabilization', 'D5.S1.FixedPoints.OddCyclicFiniteChains', 'D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness', 'D5.S1.Phase.CharacteristicPalindromeContinuants', 'D5.S3.Analysis.SingularIntegratingFactor', 'D5.S3.Analytic.Convexity.PointwiseDerivativeLimit', 'D5.S3.Analytic.Convexity.PositiveWeightConeCriterion', 'D5.S3.Analytic.FiniteReadoutEnvelope', 'D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy', 'D5.S3.Analytic.Fourier.CauchyWindowSincTrace', 'D5.S3.Analytic.Fourier.CauchyWindowTraceSquare', 'D5.S3.Analytic.GoldenTomography.ShortMomentInvariance', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree27', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree29', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree31', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree33', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree35', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree37', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree39', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree41', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree43', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree45', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree47', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree49', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree51', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree53', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree55', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree57', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree59', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch1', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch2', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch3', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch4', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Replay', 'D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Tables', 'D5.S3.Analytic.Polynomial.DencilEndpointFinite67To71', 'D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75', 'D5.S3.Analytic.Polynomial.DencilEndpointStagedBatch', 'D5.S3.Analytic.Polynomial.DencilEvenDiskMap', 'D5.S3.Analytic.Polynomial.DencilLeftMiddle77', 'D5.S3.Analytic.Polynomial.DencilLeftMiddleComparison', 'D5.S3.Analytic.Polynomial.DencilLimitingSecant', 'D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients', 'D5.S3.Analytic.Polynomial.DencilOscillatoryComparison', 'D5.S3.Analytic.Polynomial.DencilOscillatoryDisk', 'D5.S3.Analytic.Polynomial.DencilSmoothCorrelation', 'D5.S3.Analytic.Polynomial.DencilSmoothDisk', 'D5.S3.Analytic.Polynomial.DencilSmoothEndpoint', 'D5.S3.Analytic.Polynomial.DencilThreshold77', 'D5.S3.Analytic.RecordLinkedTidalTrace', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedAnchorOnlyInfimum', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter', 'D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition', 'D5.S3.Arith.DirichletLValue.EffectiveEndpoint', 'D5.S3.Arith.FibonacciAtomic.Dyadic.WhiteboxDyadicPrefixTail', 'D5.S3.Arith.FiniteFields.ProjectiveSidon11', 'D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder', 'D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound', 'D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive', 'D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFour', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Checker', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.MaskedTrace', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.FirstTriple', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second10', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second2', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second8', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size3Second9', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second2', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size4Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second10', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second2', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second8', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size5Second9', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second2', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Size6Second8', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second2', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size3Second8', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second3', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second4', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second5', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second6', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Size5Second7', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.TraceSymmetry', 'D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.AnchoredPermutations', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleFactorIdentities', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleGeneratingFunctions', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleIndex', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.DemandAssembly', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.FactorCoefficients', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.FixedDemand', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.PrincipalFactors', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.CloneFibers', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.GroupedClones', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.HallTreeEmbedding', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.HallTreeSurjection', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.RootedTree', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.RootedTreeFlow', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.SquarefreeDegrees', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.TransportationFeasibility', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.TransportationMargins', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.TreeDemands', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.WeightedHall', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Problem64', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.BinomialConvolution', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.BlockChoices', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.CycleChoices', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DecorationCardinality', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DecorationFactors', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DiagonalNeighborhoods', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.EhrhartPolynomial', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.GlobalDecorations', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.HallCounts', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MagicBasis', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MagicCoefficients', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MinkowskiSums', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.NeighborhoodFamilies', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.PolynomialRegrouping', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.PrunedDemands', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.SourceFamilies', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.SquarefreeCount', 'D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.WeightedLatticeCount', 'D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity', 'D5.S3.Combinatorics.Golomb.EqualityReplay', 'D5.S3.Combinatorics.Golomb.NotikSubtreeReplay', 'D5.S3.Combinatorics.Golomb.NotikSubtrees10A', 'D5.S3.Combinatorics.Golomb.NotikSubtrees10B', 'D5.S3.Combinatorics.Golomb.NotikSubtrees8A', 'D5.S3.Combinatorics.Golomb.NotikSubtrees8B', 'D5.S3.Combinatorics.Golomb.NotikSubtrees9A', 'D5.S3.Combinatorics.Golomb.NotikSubtrees9B', 'D5.S3.Combinatorics.Golomb.Replay', 'D5.S3.Combinatorics.Graph.Conductance.ConnectedDensity', 'D5.S3.Combinatorics.Graph.Conductance.LowerCertificate', 'D5.S3.Combinatorics.Graph.Conductance.LowerInterval', 'D5.S3.Combinatorics.Graph.Conductance.LowerRounding', 'D5.S3.Combinatorics.Graph.Conductance.LowerStructure', 'D5.S3.Combinatorics.Graph.Conductance.SortedPairCuts', 'D5.S3.Combinatorics.Graph.Conductance.UpperInterval', 'D5.S3.Combinatorics.Graph.ForkExactness.ExactHost', 'D5.S3.Combinatorics.Graph.ForkExactness.Threshold', 'D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching', 'D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility', 'D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9WeightedRatioCycle', 'D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.WeightedEightCycleTensor', 'D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation.Q9SignedCutMass', 'D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.BroomCertificate', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.BroomInitial', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.BroomNine', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.DoubleStarCertificate', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.SpiderCertificate', 'D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold', 'D5.S3.Combinatorics.Graph.Kneser.Distance', 'D5.S3.Combinatorics.Graph.Kneser.LayerArithmetic', 'D5.S3.Combinatorics.Graph.Kneser.Matching', 'D5.S3.Combinatorics.Graph.Kneser.Tameness', 'D5.S3.Combinatorics.Graph.Kneser.Transport', 'D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction', 'D5.S3.Combinatorics.Graph.SpecialPartition.CliquePadding', 'D5.S3.Combinatorics.Graph.SpecialPartition.ForcingTree', 'D5.S3.Combinatorics.Graph.SpecialPartition.Partition', 'D5.S3.Combinatorics.Graph.SpecialPartition.RootedAttachment', 'D5.S3.Combinatorics.Graph.SpecialPartition.UniformSubdivision', 'D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay', 'D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced', 'D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedObstructions', 'D5.S3.Combinatorics.Graph.SpiderExactness.Threshold', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesAxiom', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesCertificate', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesCharacteristic', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesCommonTip', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesField', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesMatroidBridge', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesSigns', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesSupport', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesTipDeletion', 'D5.S3.Combinatorics.Matroids.Spikes.MoralesTwelveElement', 'D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation', 'D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ExactBijection', 'D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedPartitions', 'D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaHalving', 'D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.WrightCorrespondence', 'D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixDuality', 'D5.S3.Combinatorics.Poset.EhrhartZeta.RootedTransportation', 'D5.S3.Combinatorics.Poset.PreorderPolytope.ColumnWords', 'D5.S3.Combinatorics.Poset.PreorderPolytope.CoverTable', 'D5.S3.Combinatorics.Poset.PreorderPolytope.GreedyVertices', 'D5.S3.Combinatorics.Poset.PreorderPolytope.LayerIsomorphism', 'D5.S3.Combinatorics.Poset.PreorderPolytope.LayerOrder', 'D5.S3.Combinatorics.Poset.PreorderPolytope.RankSpecification', 'D5.S3.Combinatorics.Poset.PreorderPolytope.Recoding', 'D5.S3.Combinatorics.Poset.PreorderPolytope.RemarkPosets', 'D5.S3.Combinatorics.Poset.PreorderPolytope.TwoRowChains', 'D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection', 'D5.S3.Combinatorics.Poset.PreorderPolytope.VertexWords', 'D5.S3.Combinatorics.SetFamily.SequentialRestriction', 'D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity', 'D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity', 'D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes', 'D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles', 'D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid', 'D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.CenteredMatrices', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.EdgeTraces', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.EdgeWords', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.ExactMoments', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.ExpectationLimits', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.GraphLaw', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.IncidentCount', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.MomentSums', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.RealTraceExpectations', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.SecondMoment', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.TraceNormalization', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.WordCovariance', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.WordPatterns', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Section6Question2', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.ComparisonEstimates', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.ComparisonEvent', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.EnergyTransfer', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.FixedCliques', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.GraphSpectra', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.HermitianMatrices', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.MomentComparison', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.NormalizedSpectra', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.PositiveEnergy', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.RankOneInterlacing', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.RealTraceMoments', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.TopEigenvalue', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.TraceProbability', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.TraceVariance', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordBounds', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordCounting', 'D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordSupport', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Balance', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Bundle', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.ChainSuppression', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Decomp', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Endpoint', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Finite', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Forward', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Incidence', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Layout', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Metric', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.ModeRealization', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Order', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Orientation', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Profiles', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Refine', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.RefinedKirchhoff', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.RefinedValues', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Restrict', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Reverse', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Segment', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Slots', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Spine', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.SuppressionBridge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Theorem', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.VertexConditions', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Assembly', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Branches', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Classical', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Interval', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Layout', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Midpoint', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.MidpointPoints', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Mode', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Points', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Realization', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Signed', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Strict', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.Geometry', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.GluingBridge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.IntrinsicMetric', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.LayoutBridge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.MetricBridge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.PathBridge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.SourceGeometry', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.SpinalRealization', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.L2', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.L2Domain', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Physical', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Regularity', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Sobolev', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Topology', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Edge', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Extrema', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Kirchhoff', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Midpoint', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Reversal', 'D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Shooting', 'D5.S3.Combinatorics.Transportation.SupportedWeightedCycles', 'D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection', 'D5.S3.ConceptDynamics.Gluing.WeightedGluingCharacterization', 'D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection', 'D5.S3.ConceptDynamics.Observation.HistoryPayloadFactorization', 'D5.S3.FiniteGroups.Projective.FiniteDifferenceGroup', 'D5.S3.Geometry.AngularReadouts.FoldedAngleDrift', 'D5.S3.Geometry.FiniteGateOrbit.Covering', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.Binding', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.Certificates', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction0', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction1', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction10', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction11', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction12', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction13', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction14', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction15', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction16', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction17', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction18', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction19', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction2', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction20', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction21', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction22', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction23', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction24', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction25', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction26', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction27', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction28', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction29', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction3', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction30', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction31', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction32', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction33', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction34', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction35', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction36', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction37', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction38', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction39', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction4', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction40', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction41', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction42', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction43', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction44', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction45', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction46', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction47', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction48', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction49', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction5', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction50', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction51', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction52', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction53', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction54', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction55', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction56', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction57', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction58', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction59', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction6', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction60', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction61', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction62', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction63', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction64', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction65', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction66', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction67', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction68', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction69', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction7', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction70', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction71', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction72', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction73', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction74', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction75', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction76', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction77', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction78', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction79', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction8', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction80', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction81', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction82', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction83', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction84', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction85', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction86', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction87', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction88', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction89', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.FastReduction9', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part01', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part02', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part03', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part04', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part05', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part06', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part07', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part08', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.Binding', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.Certificates', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction0', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction1', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction10', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction11', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction12', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction13', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction14', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction15', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction16', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction17', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction18', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction19', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction2', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction20', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction21', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction22', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction23', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction24', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction25', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction26', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction27', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction28', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction29', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction3', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction30', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction31', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction32', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction33', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction34', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction35', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction36', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction37', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction4', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction5', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction6', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction7', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction8', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.FastReduction9', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part01', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part02', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part03', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark1.TermPaths.Part04', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Binding', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Certificates', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction0', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction1', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction10', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction11', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction12', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction13', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction14', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction15', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction16', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction17', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction18', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction19', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction2', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction20', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction21', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction22', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction23', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction24', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction25', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction26', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction27', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction28', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction29', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction3', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction30', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction31', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction32', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction33', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction34', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction4', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction5', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction6', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction7', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction8', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.FastReduction9', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths.Part01', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths.Part02', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark2.Paths.Part03', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Binding', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates.Part01', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates.Part02', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates.Part03', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates.Part04', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates.Part05', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction0', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction1', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction10', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction11', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction12', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction13', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction14', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction15', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction16', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction17', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction18', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction19', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction2', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction20', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction21', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction22', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction23', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction24', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction25', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction26', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction27', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction28', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction29', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction3', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction30', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction31', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction32', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction33', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction34', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction35', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction36', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction37', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction38', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction39', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction4', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction40', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction41', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction42', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction43', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction44', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction45', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction46', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction47', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction48', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction49', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction5', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction50', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction51', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction52', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction53', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction54', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction55', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction56', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction57', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction6', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction7', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction8', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.FastReduction9', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part01', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part02', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part03', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part04', 'D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths.Part05', 'D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion', 'D5.S3.Geometry.LineAllEvenTenPoint.EightPointProjection', 'D5.S3.Geometry.LineAllEvenTenPoint.ExactDeficitSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.ExactSpatialLiftSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.Exclusion', 'D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions', 'D5.S3.Geometry.LineAllEvenTenPoint.FourPointProjection', 'D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSlice', 'D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSliceEvent', 'D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSlicePlanar', 'D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSliceSchedules', 'D5.S3.Geometry.LineAllEvenTenPoint.IsolatedMarkedTriple', 'D5.S3.Geometry.LineAllEvenTenPoint.LiftSweepDeficit', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedCertificate', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedCertificateGeometry', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedCoverage', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightDeterminantRows', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightPointProjection', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedEightWithoutFour', 'D5.S3.Geometry.LineAllEvenTenPoint.MarkedRankedLift', 'D5.S3.Geometry.LineAllEvenTenPoint.QuotientSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.RealSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.RepeatedSecants', 'D5.S3.Geometry.LineAllEvenTenPoint.SimultaneousLiftSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantExclusion', 'D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantRows', 'D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantSchedules', 'D5.S3.Geometry.LineAllEvenTenPoint.SixPointSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.SpatialLiftDeficit', 'D5.S3.Geometry.LineAllEvenTenPoint.WeightedQuotientSweep', 'D5.S3.Geometry.LineAllEvenTenPoint.WeightedSixPointSweep', 'D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate', 'D5.S3.Geometry.Lorentz.RadialWardTide', 'D5.S3.Geometry.Lorentz.ScalarRotationCompensation', 'D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization', 'D5.S3.Geometry.Polygons.Roldan.ChordBound', 'D5.S3.Geometry.Polygons.Roldan.ChordSymmetry', 'D5.S3.Geometry.Polygons.Roldan.DefectBounds', 'D5.S3.Geometry.Polygons.Roldan.Interfaces', 'D5.S3.Geometry.Polygons.Roldan.InteriorTriple', 'D5.S3.Geometry.Polygons.Roldan.Lattice', 'D5.S3.Geometry.Polygons.Roldan.Main', 'D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple', 'D5.S3.Geometry.Polygons.Roldan.Noncongruence', 'D5.S3.Geometry.Polygons.Roldan.TripleIncidenceChecker', 'D5.S3.Geometry.Polygons.Roldan.YBound', 'D5.S3.Geometry.Polygons.Roldan.YForms', 'D5.S3.Geometry.Projective.CentralProjectionWords', 'D5.S3.Geometry.Projective.NormalizedProjectionWords', 'D5.S3.Geometry.Projective.SkewPlaneCoordinates', 'D5.S3.Geometry.Riemannian.SphericalHeightBasin', 'D5.S3.Geometry.Riemannian.SphericalHeightRates', 'D5.S3.Geometry.Riemannian.SphericalHeightRetraction', 'D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate', 'D5.S3.Geometry.Rotations.TwoAxisPaidRotation', 'D5.S3.Geometry.Rotations.TwoAxisUniformRotation', 'D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow', 'D5.S3.Geometry.TwoAxisFiniteRotation', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.AlgebraicCommutants', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDegree', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OctantGeometry', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OperatorExtension', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCategoricalTesting', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCopyTesting', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound', 'D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse', 'D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram', 'D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants', 'D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign', 'D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularForwardDiscrimination', 'D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthMoment', 'D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthTable', 'D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask', 'D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseQuery', 'D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.BoundedObstruction', 'D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.OptimalDecoder', 'D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.PrefixModel', 'D5.S3.HilbertOperators.BalancedRecordCodes', 'D5.S3.HilbertOperators.CenteredUnitaryConjugation', 'D5.S3.HilbertOperators.ComplementaryRecordCodes', 'D5.S3.HilbertOperators.CriticalRecordComplement', 'D5.S3.HilbertOperators.DenseMovingInputConvergence', 'D5.S3.HilbertOperators.HilbertBasisRayleighGap', 'D5.S3.HilbertOperators.MonotonePositiveOperator', 'D5.S3.HilbertOperators.PositiveLaplaceSupport', 'D5.S3.HilbertOperators.ReciprocalLaurentGreen', 'D5.S3.HilbertOperators.TimeStampedRecordCocycle', 'D5.S3.HilbertOperators.TransportedResidualGram', 'D5.S3.HilbertOperators.WeakInnerProductDefect', 'D5.S3.HilbertOperators.WeightedHermitianFlux', 'D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct', 'D5.S3.LinearAlgebra.Matrix.OddHermitianLine', 'D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane', 'D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo', 'D5.S3.LinearAlgebra.QuadraticSchurContraction', 'D5.S3.LinearAlgebra.RootSystem.ExceptionalEightMoments', 'D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation', 'D5.S3.QuadraticForms.RationalSchurPivots', 'D5.S3.Quantum.AURICOmega.Hurwitz.NativeBalancedMask', 'D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax', 'D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzRealOverlap', 'D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum', 'D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations', 'D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.CompletelyPositive', 'D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.EdgeFlipGroup', 'D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation', 'D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation.Attainment', 'D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry', 'D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression', 'D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk', 'D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk', 'D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns', 'D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.Realification', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GramRelations', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ProjectionAlgebra', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RankLowerBound', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RealTetrahedralLower', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.SymmetricFamily', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralLimit', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.Axes', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.FullAxisObstruction', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.RankTwoAxisObstruction', 'D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.SupportProjection', 'D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator', 'D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision', 'D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress', 'D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds', 'D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure', 'D5.S3.Quantum.Analysis.TraceClass.TruncationCount', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.AbelianWalk', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.CayleyProduct', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.QuaternionGroupRing', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.QuaternionWalk', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongClassification', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongQuestion4', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSmall', 'D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Witness', 'D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization', 'D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer', 'D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations', 'D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder', 'D5.S3.Quantum.Dynamics.SongRealization.CosineWeights', 'D5.S3.Quantum.Dynamics.SongRealization.IntegralCoordinates', 'D5.S3.Quantum.Dynamics.SongRealization.RationalOrbit', 'D5.S3.Quantum.Dynamics.SongRealization.RegularMixedTransfer', 'D5.S3.Quantum.Dynamics.SongRealization.WeightedSelection', 'D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity', 'D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose', 'D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram', 'D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity', 'D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit', 'D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix', 'D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum', 'D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix', 'D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix', 'D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess', 'D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Diagonal', 'D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary', 'D5.S3.Quantum.Measurement.OverlapLowRankDistance', 'D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback', 'D5.S3.Quantum.PureState.TraceDistance', 'D5.S3.Quantum.Schatten.NikiforovS6.AllWitnesses', 'D5.S3.Quantum.Schatten.NikiforovS6.Assemble', 'D5.S3.Quantum.Schatten.NikiforovS6.Refutation', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B00', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B01', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B02', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B03', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B04', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B05', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B06', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B07', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B08', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B09', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B10', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B11', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B12', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B13', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B14', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B15', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B16', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B17', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B18', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B19', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B20', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B21', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B22', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B23', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B24', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B25', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B26', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B27', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B28', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B29', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B30', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B31', 'D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B32', 'D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning', 'D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions', 'D5.S3.Quantum.Walks.VirenP8.CentersFirst', 'D5.S3.Quantum.Walks.VirenP8.CentersLast', 'D5.S3.Quantum.Walks.VirenP8.Certificate', 'D5.S3.Quantum.Walks.VirenP8.DensityMoments', 'D5.S3.Quantum.Walks.VirenP8.DensitySpectrum', 'D5.S3.Quantum.Walks.VirenP8.ExplicitDensity', 'D5.S3.Quantum.Walks.VirenP8.ExponentialBounds', 'D5.S3.Quantum.Walks.VirenP8.Physical', 'D5.S3.Quantum.Walks.VirenP8.Support', 'D5.S3.QuantumBounds.SpectralTracePrefix', 'D5.S3.Topology.Antipodal.HopfStiefelLowDimensions', 'D5.S3.Topology.Antipodal.PairedSphereChains', 'D5.S3.Topology.Measures.SphericalFourthPairTail', 'D5.S3.Topology.Measures.SphericalFourthStrictTail', 'D5.S3.Topology.Measures.SphericalFourthTail', 'D5.S3.Topology.QuadraticGauss.DegenerateGaussSquare', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.CompanionChargeReadout', 'D5.S3.VertexAlgebra.TwistedGround.FiniteMode.TwoRadiusFloor', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Calibration', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.CharacterCertificate', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Coefficients', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.ProbabilityInstability', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Stability', 'D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold', 'D5.S3.Zeros.PochhammerDeformation.HalfPlanePolarization', 'D5.S3.Zeros.PochhammerDeformation.NegativeKernel', 'D5.S3.Zeros.PochhammerDeformation.Numerator', 'D5.S3.Zeros.PochhammerDeformation.ProductIdentity', 'D5.S3.Zeros.PochhammerDeformation.TwoFactor', 'Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic', 'Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance', 'Reg.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation', 'Reg.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods', 'Reg.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts', 'Reg.D5.S1.FixedPoints.CyclicFiniteChains', 'Reg.D5.S1.FixedPoints.FairPruningStabilization', 'Reg.D5.S1.FixedPoints.OddCyclicFiniteChains', 'Reg.D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness', 'Reg.D5.S3.Analysis.SingularIntegratingFactor', 'Reg.D5.S3.Analytic.Convexity.PointwiseDerivativeLimit', 'Reg.D5.S3.Analytic.FiniteReadoutEnvelope', 'Reg.D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy', 'Reg.D5.S3.Analytic.Fourier.CauchyWindowSincTrace', 'Reg.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare', 'Reg.D5.S3.Analytic.GoldenTomography.ShortMomentInvariance', 'Reg.D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne', 'Reg.D5.S3.Analytic.Polynomial.DencilEndpointFinite67To75', 'Reg.D5.S3.Analytic.Polynomial.DencilLeftMiddle77', 'Reg.D5.S3.Analytic.Polynomial.DencilThreshold77', 'Reg.D5.S3.Analytic.RecordLinkedTidalTrace', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedAnchorOnlyInfimum', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterOnlyInfimum', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExpansion', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceFirstOrder', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceJointSaturationCurvature', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor', 'Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance', 'Reg.D5.S3.Arith.DirichletLValue.EffectiveEndpoint', 'Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder', 'Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargestCoordinateBound', 'Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive', 'Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFour', 'Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching', 'Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility', 'Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees', 'Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay', 'Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold', 'Reg.D5.S3.Combinatorics.Graph.Kneser.Tameness', 'Reg.D5.S3.Combinatorics.Graph.Kneser.Transport', 'Reg.D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction', 'Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay', 'Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced', 'Reg.D5.S3.Combinatorics.Graph.SpiderExactness.Threshold', 'Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.VertexPosetBijection', 'Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity', 'Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes', 'Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles', 'Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid', 'Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles', 'Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92', 'Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase', 'Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection', 'Reg.D5.S3.Geometry.AngularReadouts.FoldedAngleDrift', 'Reg.D5.S3.Geometry.FiniteGateOrbit.Covering', 'Reg.D5.S3.Geometry.LineAllEvenTenPoint.CoordinateExclusion', 'Reg.D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate', 'Reg.D5.S3.Geometry.Lorentz.RadialWardTide', 'Reg.D5.S3.Geometry.Lorentz.ScalarRotationCompensation', 'Reg.D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization', 'Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds', 'Reg.D5.S3.Geometry.Polygons.Roldan.Main', 'Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin', 'Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadialRecurrence', 'Reg.D5.S3.Geometry.Riemannian.SphericalHeightRates', 'Reg.D5.S3.Geometry.Riemannian.SphericalHeightRetraction', 'Reg.D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate', 'Reg.D5.S3.Geometry.Rotations.TwoAxisPaidRotation', 'Reg.D5.S3.Geometry.Rotations.TwoAxisUniformRotation', 'Reg.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow', 'Reg.D5.S3.Geometry.TwoAxisFiniteRotation', 'Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion', 'Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram', 'Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign', 'Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask', 'Reg.D5.S3.HilbertOperators.BalancedRecordCodes', 'Reg.D5.S3.HilbertOperators.CenteredUnitaryConjugation', 'Reg.D5.S3.HilbertOperators.ComplementaryRecordCodes', 'Reg.D5.S3.HilbertOperators.CriticalRecordComplement', 'Reg.D5.S3.HilbertOperators.DenseMovingInputConvergence', 'Reg.D5.S3.HilbertOperators.HilbertBasisRayleighGap', 'Reg.D5.S3.HilbertOperators.MonotonePositiveOperator', 'Reg.D5.S3.HilbertOperators.PositiveLaplaceSupport', 'Reg.D5.S3.HilbertOperators.ReciprocalLaurentGreen', 'Reg.D5.S3.HilbertOperators.TimeStampedRecordCocycle', 'Reg.D5.S3.HilbertOperators.TransportedResidualGram', 'Reg.D5.S3.HilbertOperators.WeakInnerProductDefect', 'Reg.D5.S3.HilbertOperators.WeightedHermitianFlux', 'Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct', 'Reg.D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane', 'Reg.D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo', 'Reg.D5.S3.QuadraticForms.RationalSchurPivots', 'Reg.D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax', 'Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry', 'Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression', 'Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk', 'Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk', 'Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid', 'Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension', 'Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower', 'Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator', 'Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision', 'Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress', 'Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationQuarticThresholds', 'Reg.D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure', 'Reg.D5.S3.Quantum.Analysis.TraceClass.TruncationCount', 'Reg.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongSix', 'Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization', 'Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer', 'Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations', 'Reg.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder', 'Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity', 'Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose', 'Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram', 'Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity', 'Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit', 'Reg.D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefixCrossBlock', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularFifthPrefix', 'Reg.D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix', 'Reg.D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess', 'Reg.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary', 'Reg.D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback', 'Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning', 'Reg.D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions', 'Reg.D5.S3.Topology.Antipodal.HopfStiefelLowDimensions', 'Reg.D5.S3.Topology.Antipodal.PairedSphereChains', 'Reg.D5.S3.Topology.Measures.SphericalFourthPairTail', 'Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail.OrbitWitnesses', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairArithmetic', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairMeasure', 'Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfiles', 'Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction', 'Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters', 'Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered', 'Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples', 'Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Threshold', 'Reg.D5.S3.Zeros.PochhammerDeformation.Numerator', 'Reg.D5.S3.Zeros.PochhammerDeformation.TwoFactor', 'Reg.Support.PairedSphere.AdditiveWitnesses', 'Reg.Support.PairedSphere.ExtensionWitnesses', 'Reg.Support.PairedSphere.InducedWitnesses', 'Reg.Support.PairedSphere.MapChainWitnesses', 'Reg.Support.PairedSphere.PointWitnesses', 'Reg.Support.PairedSphere.TangentWitnesses']})
        save()
    inherited, removed = set(), set()
    if phase:
        previous_identity=identity
        if phase==4:
            assert identity['plan']=='1af753b289f040bb45d3ed37478c67eaee186af371ea87603bd8fcec97008c77' and identity['case']=='admission'
            previous_identity=identity | dict(run='48665207173',attempt='1',controller='172880f7f8db4d5dbc28eb210aea09ded34a588e',plan_artifact=16464213222)
        inherited,removed = restore_checkpoint(tmp/'previous-preparation',previous_identity,phase-1,out,row)
        if phase==4:
            stage_ordinary_candidates(out,row,project,{'asset': 16468074734, 'digest': 'sha256:0d8fbdb4e5a7d6b6f4af14a91cbeac6c8667b07d486346e33233a1e1885dcfe2', 'identity': {'case': 'restored_admission', 'revision': 'd84253df11c347a685e2225156e37dfe0f3695cf', 'base': '2f945e7926e9d7c2263f3690c56fe4a70d03b8a2', 'pin': {'version': 'v0.1.1-pr.164.391.g96d80f5096c1', 'sha256': 'c11368ef8ac46a73a0f98a72e84e35a8f3561ae8451c3841fe86dfddc13d9191', 'source_sha': '96d80f5096c1b6a360b6e944fea832152b8a0a3f', 'previous_pin': '6a2b7fff58335302f52c53b37d8e9e8e523a782b'}, 'plan': '1af753b289f040bb45d3ed37478c67eaee186af371ea87603bd8fcec97008c77', 'plan_artifact': 16448425872, 'run': '48630913602', 'attempt': '1', 'controller': 'ca6f2d89d5ecc73faefd6784ad4d1fe3dd956d66', 'report_index': 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291', 'issuer': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'os': 'Linux', 'arch': 'aarch64'}, 'batches': ['319c4c6b1d3f54e221c4a9ce53f2ce71171d3f70c56e09e9c8f333e46495b003', '002fafea09bc8f71477dc7822097c6aed1f596a0c1af06bdc7953d7c7e046671'], 'ordinary': 'b1214d0cc744a43aa1c485768cb336e68d9c344c', 'changed': [], 'triplets': 7519, 'paths_sha256': '89a474cd31f0d930b8436693fca591ef77ae1c33215592e4faf574c7ca965972', 'producer': '09fc31286a7ac791a9777f02bca7f1c99af95abd', 'index': 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657'})
        save()
    if phase == 38:
        assert len(row['direct_prewarm']) == 1 + max(b['index'] for b in row['direct_prewarm'])
        assert sum(b['roots'] for b in row['direct_prewarm']) == len(plan['targets'])
        assert len(row['prepare_portions']) == 38 and sum(part['end']-part['start'] for group in row['prepare_portions'] for part in group) == len(plan['targets'])
        assert not any(os.path.lexists(path) for path in ['tools','Meta/tools-release.json','build/tools-releases'])
        return
    producer(out,row,plan,save)
    after = inventory()
    paths = {name for name, value in after.items() if before.get(name) != value}
    paths.update(inherited.intersection(after))
    removed = (removed | (before.keys() - after.keys())) - after.keys()
    dest = tmp/'next-preparation'
    dest.mkdir()
    packed = dest/'delta.tar.zst'
    write_delta(packed,paths)
    for path in [*out.glob('prewarm-*-direct.log'),out/'generated-report-tools-after-prewarm.json']:
        shutil.copyfile(path, dest/path.name)
    record = dict(identity=identity,stage=phase,files=sorted(paths),removed=sorted(removed),
                  sha256=disk_digest(packed),prepare_portions=row['prepare_portions'],batches=row['direct_prewarm'],parked=row['parked_report_workspaces'])
    (dest/'checkpoint.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    print('Prepared macOS phase',phase,'batches',len(record['batches']),'delta bytes',packed.stat().st_size,flush=True)
    raise SystemExit(0)

"""Stage verified public report ZIPs for the scoped producer's independent input check."""
from collections import defaultdict
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time


def stage_report_candidates(binary, plan, provenance, sample=None):
    root = Path.cwd()
    issuer = binary.resolve().parent.parent / 'lib/lake-seed/3965a19507e1736dfd1a6239cd9b0d0b4c12df32/tools/scripts/worktree'
    source_hashes = {
        'lean_module_cache.py': '83aee85c57129828df0c0e2ec28cea220e78379325a4d56a25adcb5d6442fd90',
        'lean_module_shards.py': '9355bf26a58cd40a7c4aa275e34adb0512f1de0c0df5bf07ef7120c10cfd19db',
        'lean_module_remote.py': 'e355aaf0143a0d730563e55634996b344a4268758faf04c00db17b8c54174796',
        'lean_artifact_inventory.py': '0f42eec918128ecefceaf20ab3eb16ca5fae428c0bff153968c0568aafe30487',
    }
    for name, digest in source_hashes.items():
        assert hashlib.sha256((issuer / name).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(issuer))
    from lean_module_cache import downloaded_shards
    from lean_module_remote import Remote
    from lean_module_shards import Module, restore_shard
    report_sha = 'c1827058bb51fb6e0c8f6bd1cbc397074ef61e07e2c8d9e8e3194b573a41a291'
    tag = provenance['tag'] + '-report'
    repository = 'repos/the-omega-institute/trureturing/'
    release = json.loads(subprocess.check_output(['gh', 'api', repository + 'releases/tags/' + tag]))
    asset, = [a for a in release['assets'] if a['name'] == 'index.json']
    assert release['id'] == 471532189 and release['tag_name'] == tag
    assert asset['id'] == 842618216 and asset['label'] == 'verified-report-index' and asset['digest'] == 'sha256:' + report_sha
    payload = subprocess.check_output(['gh', 'api', '-H', 'Accept: application/octet-stream', repository + 'releases/assets/' + str(asset['id'])])
    assert hashlib.sha256(payload).hexdigest() == report_sha
    index = json.loads(payload)
    assert index['kind'] == 'report' and index['version'] == tag
    assert index['source'] == provenance['producer'] and index['compiler_version'] == provenance['tag']
    targets = index['targets']
    roots = [sample] if sample else plan['targets']
    assert not sample or sample in plan['targets']
    pending = list(set(roots) & targets.keys())
    names = set()
    while pending:
        name = pending.pop()
        if name in names:
            continue
        names.add(name)
        pending.extend(dep for dep in targets[name]['deps'] if dep in targets and dep not in names)
    assert names and (not sample or names == {sample})
    source_paths = set(subprocess.check_output(['git', 'ls-files', '-z', '--', 'D5', 'Reg', 'Trureturing.lean']).decode().split('\0'))
    modules = {}
    selected = defaultdict(list)
    for name in sorted(names):
        assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', name)
        source = Path(*name.split('.')).with_suffix('.lean')
        assert source.as_posix() in source_paths and (root / source).is_file()
        package = 'reg' if source.parts[0] == 'Reg' else 'trureturing'
        modules[name] = Module(package, source, Path('.'), report=True)
        selected[targets[name]['shard']].append(name)
    dest = root / '.lake/build'
    stage = dest / 'lean-inspector/report-candidates'
    remote = Remote(root, time.monotonic() + 7200, kind='report')
    rows = []
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        for shard, members, desc, archive, transport, byte_count, _ in downloaded_shards(index, selected, 'report', remote, temp):
            # Candidate-only mode exposes ZIPs to the native source, export, trace and projection check.
            result = restore_shard(archive, desc, members, modules, dest, root=root, kind='report',
                                   report_candidates=members, projection_receipts=True)
            assert not result and all((stage / (name + '.zip')).is_file() for name in members)
            rows.append(dict(shard=shard, sha256=desc['sha256'], count=len(members), bytes=archive.stat().st_size, transport=transport))
            archive.unlink()
    receipt = dict(source=index['source'], tag=tag, index=report_sha, issuer=source_hashes,
                   current_source=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                   modules=len(modules), by_shard=rows)
    assert len(modules) == sum(row['count'] for row in rows) == len(names)
    if sample:
        assert len(rows) == 1 and rows[0]['bytes'] == index['shards'][targets[sample]['shard']]['bytes']
    else:
        assert set(selected) == {row['shard'] for row in rows} and len(rows)==len(selected)
        assert sum(row['bytes'] for row in rows) == sum(index['shards'][k]['bytes'] for k in selected)
    return receipt

"""Use the released direct producer to validate and install current-tree Lake report triplets."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess
import tempfile
import time


def check_report_workspace():
    assert not any(os.path.lexists(path) for path in (
        'tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git', 'ls-tree', 'HEAD', '--', 'tools'])
    assert not subprocess.check_output(['git', 'diff', '--name-only', 'HEAD'])


def park_report_workspace(out, label):
    tools = Path('tools')
    cache = Path('build/tools-releases')
    entries = []
    for root in (tools, cache):
        if not os.path.lexists(root):
            continue
        assert root.is_dir() and not root.is_symlink(), root
        for path in sorted(root.rglob('*')):
            entries.append([path.as_posix(), stat.filemode(path.lstat().st_mode)])
    receipt = out / ('generated-report-tools-' + label + '.json')
    receipt.write_text(json.dumps(entries) + '\n')
    assert not os.path.lexists(tools / '.release-sha256'), 'historical installation stamp'
    assert not os.path.lexists('Meta/tools-release.json'), 'historical checkout lock'
    if os.path.lexists(cache):
        lock = cache / 'install.lock'
        assert list(cache.iterdir()) == [lock], entries
        assert stat.S_ISREG(lock.lstat().st_mode) and lock.stat().st_size == 0, entries
    for root in (tools, cache):
        if os.path.lexists(root):
            destination = Path(os.environ['RUNNER_TEMP']) / ('generated-' + root.name + '-' + label)
            assert not os.path.lexists(destination) and not destination.resolve().is_relative_to(Path.cwd())
            root.rename(destination)
    check_report_workspace()
    return dict(label=label, entries=len(entries), sha256=hashlib.sha256(receipt.read_bytes()).hexdigest())


def produce_current_reports(out, row, plan, save, sample=False):
    check_report_workspace()
    sample_name = 'D5.S0.Conventions.TotalCode'
    assert sample_name in plan['targets'] and not plan['definitions'] and not plan['paths']
    roots = [sample_name] if sample else plan['targets']
    batches = [[]]
    chars = 0
    for name in roots:
        amount = len(name) + 1
        if chars + amount > 60000:
            batches.append([])
            chars = 0
        batches[-1].append(name)
        chars += amount
    if not sample:
        assert [name for batch in batches for name in batch] == plan['targets'] and all(batches)
    collected = row.get('direct_prewarm', [])
    row['direct_prewarm'] = collected
    row['parked_report_workspaces'] = []
    phase = int(os.environ['HISTORY_PREPARE_PHASE'])
    assert not sample
    roots=len(plan['targets'])
    schedule=[]
    for slot in range(38):
        first=slot*roots//38
        last=(slot+1)*roots//38
        parts=[]
        offset=0
        for idx,values in enumerate(batches):
            lo,hi=max(first-offset,0),min(last-offset,len(values))
            if lo<hi:
                selected_roots=values[lo:hi]
                digest=hashlib.sha256(('\n'.join(selected_roots)+'\n').encode()).hexdigest()
                parts.append(dict(batch=idx,start=lo,end=hi,roots=digest))
            offset+=len(values)
        schedule.append(parts)
    done=row.setdefault('prepare_portions',[])
    assert done==schedule[:phase]
    current=[]
    done.append(current)
    for selected in schedule[phase]:
        i=selected['batch']
        batch=batches[i]
        assert len(collected)==i
        with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as folder:
            cwd = Path(folder)
            targets = 'LEAN_TARGETS=' + ' '.join(sorted(set(batch)))
            threads = min(4, os.cpu_count() or 1)
            env = dict(os.environ, FULL_BUILD='0', LEAN_NUM_THREADS=str(threads))
            assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env
            subset = batch[selected['start']:selected['end']]
            row['preparation'] = dict(selected,phase=phase,threads=threads)
            save()
            print('Preparing report roots',i,selected['start'],selected['end'],'of',len(batch),flush=True)
            for start in range(0,len(subset),24):
                piece=subset[start:start+24]
                subprocess.run(['make','lean-report-prepare','LEAN_TARGETS='+' '.join(sorted(piece))],env=env,check=True)
            current.append(selected)
            save()
            if selected['end'] < len(batch):
                continue
            modes = ['direct', 'installed'] if sample else ['direct']
            tables = {}
            for driver in modes:
                if driver == 'installed':
                    row['parked_report_workspaces'].append(park_report_workspace(out, 'direct-sample'))
                    save()
                    subprocess.run(['make','lean-report-prepare',targets],env=env,check=True)
                event = dict(index=i, driver=driver, roots=len(batch))
                collected.append(event)
                save()
                report = cwd / (driver + '.json')
                logs = cwd / (driver + '-logs')
                private = env | dict(LEAN_REPORT=str(report),STRATALINT_LEAN_REPORT_LOG_DIR=str(logs))
                if driver == 'direct':
                    private['STRATALINT_SCOPED_REPORT_DRIVER'] = 'direct'
                started = time.monotonic()
                with (out / f'prewarm-{i}-{driver}.log').open('w') as log:
                    child = subprocess.run(['make','lean-report-scoped',targets],env=private,stdout=log,stderr=subprocess.STDOUT)
                event.update(exit=child.returncode, seconds=time.monotonic()-started)
                save()
                if child.returncode:
                    print((out / f'prewarm-{i}-{driver}.log').read_text(errors='replace')[-1500:],flush=True)
                    child.check_returncode()
                data = json.loads(report.read_bytes())
                assert data['modules'] and len({m['module'] for m in data['modules']}) == len(data['modules'])
                event['modules'] = len(data['modules'])
                with report.open('rb') as stream:
                    event['sha256'] = hashlib.file_digest(stream, 'sha256').hexdigest()
                if sample:
                    tables[driver] = {m['module']: m for m in data['modules']}
                del data
                counts = Counter()
                module_work = logs/'module-work.jsonl'
                if module_work.is_file():
                    for line in module_work.read_text().splitlines():
                        value=json.loads(line)
                        counts[(value.get('operation'), value.get('source',''))] += 1
                event['work'] = {'/'.join(k):v for k,v in counts.items() if k[0]}
                source_log = (out / f'prewarm-{i}-{driver}.log').read_text(errors='replace')
                event['log_sha256'] = hashlib.sha256((out / f'prewarm-{i}-{driver}.log').read_bytes()).hexdigest()
                scoped = [json.loads(l.split(' ',1)[1]) for l in source_log.splitlines() if l.startswith('LEAN_INSPECTOR_SCOPED_WORK ')]
                if scoped:
                    event['extracted'] = scoped[-1]['extracted_modules']
                save()
                print('FIXED_PRODUCER_PREWARM '+json.dumps(event,sort_keys=True),flush=True)
            if sample:
                assert tables['direct'] == tables['installed']
                assert collected[0]['sha256'] == collected[1]['sha256']
                assert collected[0]['work'].get('reuse/staged',0) > 0
                assert collected[1].get('extracted') == 0
    row['parked_report_workspaces'].append(park_report_workspace(out, 'after-prewarm'))
    save()
    return collected

"""Run one plain Make default on an independently clean fixed host."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import time

out=Path(os.environ['RUNNER_TEMP'])/'fixed-prefetch-result'
out.mkdir()
refs=json.loads(os.environ['HISTORY_STRICT_REFS'])
case=os.environ['HISTORY_STRICT_CASE']
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save():
    p=out/'result.part';p.write_text(json.dumps(row,indent=2)+'\n');p.replace(out/'result.json')
keys=('BASE','CHECK_BASE','FULL_BUILD','STRATALINT_ACCEPT_COLD_BUILD','LEAN_NUM_THREADS','LAKE_ARTIFACT_CACHE','LAKE_RESTORE_ARTIFACTS','LAKE_CACHE_DIR','STRATALINT_CACHE_WRITES')
assert not any(key in os.environ for key in keys)
assert git('rev-parse','HEAD')==refs[case] and git('rev-parse','origin/dev')==refs['origin'] and git('status','--porcelain')==''
assert not any(Path(s).exists() for s in ('tools','Meta/tools-release.json','.lake','build/tools-releases'))
pin=json.loads(git('show',refs['origin']+':Meta/tools-release.json'))
row={'case':case,'revision':refs[case],'base':refs['origin'],'pin':pin,'argv':['make','test'],'env':{key:os.environ.get(key) for key in keys},'platform':os.uname().sysname,'arch':os.uname().machine,'markers':[],'downstream':[],'timed_out':False,'exit':None}
save()

manifest = json.loads(Path('lake-manifest.json').read_bytes())
mathlib, = [pkg for pkg in manifest['packages'] if pkg['name'] == 'mathlib']
assert mathlib['rev'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
subprocess.run(['lake', 'exe', 'cache', 'get', 'Mathlib'], check=True)
mathlib_dir = Path('.lake/packages/mathlib')
assert git('-C', str(mathlib_dir), 'rev-parse', 'HEAD') == mathlib['rev']
assert (mathlib_dir / '.lake/build/lib/lean/Mathlib/Init.olean').is_file()
assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
assert not list(Path('.lake/build').rglob('*.olean'))
assert not git('diff', '--name-only', 'HEAD')
row['mathlib_cache'] = {'source': mathlib['rev'], 'command': ['lake','exe','cache','get','Mathlib']}
save()

"""Install authenticated compiler products from the bound public release on the actual checkout."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile


def prepare(out, row, save):
    tmp = Path(os.environ['RUNNER_TEMP'])
    sha = lambda data: hashlib.sha256(data).hexdigest()
    artifact_id = int(os.environ['PLAN_ARTIFACT_ID'])
    archive_sha = os.environ['PLAN_ARTIFACT_SHA256'].removeprefix('sha256:')
    assert artifact_id > 0 and len(bytes.fromhex(archive_sha)) == 32
    original = Path(os.environ['RUNNER_TEMP']) / 'fixed-original-plan'
    raw = (original / 'plan.json').read_bytes()
    encoded_selection = (original / 'selection.json').read_bytes()
    assert sha(raw) == os.environ['PLAN_CONTENT_SHA256']
    assert sha(encoded_selection) == os.environ['PLAN_SELECTION_SHA256']
    selection = json.loads(encoded_selection)
    selected_plan = sha(raw)
    assert selection['plan_digest'] == selected_plan
    assert selection['candidate'] == refs['candidate'] and selection['origin'] == row['base']
    assert selection['tag'] == 'lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd' and selection['producer'] == 'lean-modules-09fc31286a7ac791a9777f02bca7f1c99af95abd'.removeprefix('lean-modules-')
    assert selection['index_digest'] == 'sha256:1fd274bfa63c175763e010834296f0bb38481a6cb843bc75fde3c2fc16bbb657'
    plan = json.loads(raw)
    roots = sorted(set(plan['targets']) | set(plan['programs']))
    assert roots and len(plan['targets']) == selection['fields']['targets']
    assert len(plan['programs']) == selection['fields']['programs']
    targets = tmp / 'fixed-compiler-targets'
    targets.write_text('\n'.join(roots) + '\n')

    # Install the released component outside the business checkout. Keep the two host pins in place.
    profile = tmp / 'fixed-project-cache-profile'
    profile.mkdir()
    mise = profile / 'mise.toml'
    mise.write_bytes((tmp / 'project-cache-profile.toml').read_bytes())
    assert sha(mise.read_bytes()) == 'c7279cb752fddebad628fc454706a68b3dba8a0c1de311f6acc7251e163e8190'
    env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS': str(profile), 'MISE_CEILING_PATHS': str(tmp)}
    tool = 'http:trureturing-compiler-cache'
    subprocess.run(['mise', '-C', profile, 'install', tool], env=env, check=True)
    binary = Path(subprocess.check_output(['mise', '-C', profile, 'which', 'trureturing-compiler-publication', '--tool', tool], text=True, env=env).strip())
    assert binary.is_absolute() and os.access(binary, os.X_OK)
    assert sha(binary.read_bytes()) == {'Linux': 'e7b5e7adfdf85a2d2261047f64a7db90a75a1dcb530fb002752968d51ba0f5b5', 'Darwin': 'f85ffdbf28c0249d6c124b841e3974236971fc9e98f3a69daab354cbdac89637'}[os.uname().sysname]
    subprocess.run(['make', 'install-reg-interface'], check=True)
    # The default root Lake manifest does not include Reg's separate git dependency.
    reg_manifest = json.loads(Path('Reg/lake-manifest.json').read_bytes())
    interface, = [pkg for pkg in reg_manifest['packages'] if pkg['name'] == 'leanInspectorInterface']
    assert reg_manifest['packagesDir'] == '../.lake/packages' and interface['type'] == 'git'
    assert interface['url'] == 'https://github.com/the-omega-institute/trureturing-harness-lean'
    assert interface['inputRev'] == interface['rev'] == '6d62d51d68b590b4d7aece5cfe095c9bd086d0fc'
    checkout = Path('.lake/packages') / interface['name']
    if not checkout.is_dir():
        subprocess.run(['git', 'init', '--quiet', checkout], check=True)
        subprocess.run(['git', '-C', checkout, 'remote', 'add', 'origin', interface['url']], check=True)
        subprocess.run(['git', '-C', checkout, 'fetch', '--depth=1', '--no-tags', 'origin', interface['rev']], check=True)
        subprocess.run(['git', '-C', checkout, 'checkout', '--quiet', '--detach', 'FETCH_HEAD'], check=True)
    assert subprocess.check_output(['git', '-C', checkout, 'rev-parse', 'HEAD'], text=True).strip() == interface['rev']
    assert subprocess.check_output(['git', '-C', checkout, 'remote', 'get-url', 'origin'], text=True).strip() == interface['url']
    assert not subprocess.check_output(['git', '-C', checkout, 'status', '--porcelain'])
    assert (checkout / interface['subDir'] / interface['configFile']).is_file()
    runtime = Path(subprocess.check_output(['mise', '-C', 'Meta/report-prepare-workspace', 'exec', 'http:trureturing-compiled-judge-runtime', '--', '/usr/bin/which', 'trureturing-compiled-judge-runtime'], text=True, env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1'}).strip())
    reader = runtime.parent / 'managed/StrataLint.Lean.dll'
    assert runtime.is_absolute() and reader.is_file()

    provenance = {
        'plan_run': int(os.environ['GITHUB_RUN_ID']), 'plan_artifact': artifact_id, 'plan_archive_sha256': archive_sha, 'plan_sha256': selected_plan,
        'component': 'compiler-cache-v0.1.0-alpha.25.pr.235', 'component_sha256': sha(binary.read_bytes()),
        'reg_interface': {'revision': interface['rev'], 'url': interface['url']}, 'reader_sha256': sha(reader.read_bytes()), 'index_digest': selection['index_digest'],
        'producer': selection['producer'], 'tag': selection['tag'], 'roots': len(roots),
        'free_before': shutil.disk_usage('.').free, 'transfers': 0, 'bytes': 0,
    }
    row['project_cache'] = provenance
    save()
    command = [binary, 'restore-lake-seed', '--repository', Path.cwd(), '--targets-file', targets,
               '--utility-reader', reader, '--version', selection['tag']]
    child = subprocess.Popen(command, env=os.environ | {'LEAN_CACHE_OBSERVE':'1','STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS':'10800'},
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    stats = None
    with (out / 'project-cache.log').open('w') as log:
        for line in child.stdout:
            log.write(line)
            if line.startswith('LEAN_CACHE_OBSERVATION '):
                continue
            if line.startswith('LEAN_CACHE_TRANSFER '):
                transfer = json.loads(line.split(' ', 1)[1])
                if transfer['status'] == 'completed':
                    provenance['transfers'] += 1
                    provenance['bytes'] += transfer['archive_bytes']
                save()
            if line.startswith('{'):
                result = json.loads(line)
                if 'requested' in result and 'source' in result:
                    stats = result
            print(line.rstrip()[:1600], flush=True)
    status = child.wait()
    provenance.update(exit=status, stats=stats, free_after=shutil.disk_usage('.').free,
                      project_oleans=sum(1 for _ in Path('.lake/build').rglob('*.olean')),
                      registry_oleans=sum(1 for _ in Path('Reg/.lake/build').rglob('*.olean')))
    save()
    assert status == 0 and stats and stats['source'] == selection['producer']
    assert provenance['transfers'] > 0 and provenance['project_oleans'] > 0, provenance
    provenance['report_candidates'] = stage_report_candidates(binary,plan,provenance)
    save()
    if 'HISTORY_PREPARE_PHASE' in os.environ:
        prepare_mac_reports(out,row,plan,save,produce_current_reports)
    else:
        produce_current_reports(out,row,plan,save)
    assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
    assert not subprocess.check_output(['git','diff','--name-only','HEAD'])

prepare(out,row,save)
started=time.monotonic()
with (out/'make.log').open('wb') as log:
    child=subprocess.Popen(row['argv'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
    def stop(*_):
        row['timed_out']=True
        save()
        os.killpg(child.pid,signal.SIGTERM)
        signal.signal(signal.SIGALRM,lambda *_:os.killpg(child.pid,signal.SIGKILL))
        signal.alarm(45)
    signal.signal(signal.SIGALRM,stop)
    signal.alarm(315*60)
    for line in child.stdout:
        log.write(line);log.flush()
        value=line.decode(errors='replace').rstrip()
        if value.startswith('CI_TEST_HISTORY '):row['markers'].append(value.removeprefix('CI_TEST_HISTORY '))
        elif value.startswith(('CI_PR_LEAN ','CI_LEAN ','CI_PLAN ','CI_CURRENT ','CI_READ_LEAN_PLAN ')):row['downstream'].append(value)
        if value.startswith(('CI_','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','LEAN_CACHE ','make: ***','error:')):
            print(value[:1150],flush=True);save()
    row['exit']=child.wait();signal.alarm(0)
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
row.update(seconds=round(time.monotonic()-started,2),after=sha(archive) if archive.is_file() else None,log_sha256=sha(out/'make.log'),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None)
save()
assert not row['timed_out'] and not git('diff','--name-only','HEAD')

assert row['exit']==0, row['exit']
