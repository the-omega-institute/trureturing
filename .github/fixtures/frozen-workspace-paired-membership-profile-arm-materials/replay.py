"""Replay the published frozen ledger on a host with only independent workspace bindings."""
from contextlib import ExitStack
from pathlib import Path
import fcntl
import hashlib
import json
import os
import runpy
import stat
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv)==1:
    host=Path.cwd(); out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,back=(os.environ[key] for key in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
else:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
    base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX)
out.mkdir(exist_ok=True,parents=True)
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host).decode().strip()
def sha(buf):
    return hashlib.sha256(buf).hexdigest()
def encode(data):
    return (json.dumps(data,ensure_ascii=False,separators=(",",":"))+"\n").encode()
def write(path,value):
    partial=path.with_suffix(".part")
    partial.write_text(json.dumps(value,indent=2)+"\n")
    partial.replace(path)
def park(path,stash):
    if path.is_symlink() or path.exists():
        path.rename(stash)
def restore(path,stash):
    if path.is_symlink() or path.exists():
        path.rename(stash.with_name(stash.name+".generated"))
    if stash.exists() or stash.is_symlink():
        stash.rename(path)
def isolated(stack,scratch,relative,short):
    path=host/relative;stash=scratch/short
    park(path,stash)
    stack.callback(restore,path,stash)
assert git("rev-parse",back+"^{tree}")==git("rev-parse",base+"^{tree}")
assert git("diff","--name-only",base,head)=="Meta/frozen-refresh-workspace/mise.toml"
original=git("rev-parse","HEAD")
assert not git("status","--porcelain")
# Exercise the separately installed reader through the command adopted by codex-formalize.
from contextlib import contextmanager
import re
import shlex
placeholder='D5/path/Module.lean'
member='D5/S3/Arith/EuclidLemma.lean'
absent='D5/S3/Arith/UnregisteredMembershipFixture.lean'
def state(name): return host/('Golden/Frozen/state/'+name+'.json')
def command(ref):
    doc=git('show',ref+':skills/codex-formalize/SKILL.md')
    source,=re.findall(r'check whether it is a frozen state member:\n\n```sh\n(.*?)\n```',doc,re.S)
    assert source.count(placeholder)==1 and 'membership '+placeholder in source
    return source
cases = [('member',member,0),('absent',absent,1),('invalid','D5/noncanonical.lean',2),
         ('damaged',member,2),('deleted',member,1),('untracked',absent,0),
         ('staged-addition',absent,0),('staged-deletion',member,1)]
@contextmanager
def change(case):
    target, fresh = state(member), state(absent)
    original = target.read_bytes()
    assert not fresh.exists() and not git('ls-files','--',fresh)
    try:
        if case=='damaged':target.write_bytes(b'bad frozen state\n')
        if case=='deleted':target.unlink()
        if case=='staged-deletion':git('rm','--quiet','--',target)
        if case in ('untracked','staged-addition'):
            fresh.write_bytes(original)
            if case=='staged-addition':git('add','--',fresh)
        yield
    finally:
        if git('ls-files','--',fresh):git('restore','--staged','--',fresh)
        fresh.unlink(missing_ok=True)
        git('restore','--source=HEAD','--staged','--worktree','--',target)
        assert target.read_bytes()==original
rows = {}

reader_rows=[]
reader_back=os.environ['TEST_HOST_OLD_READER']
assert git('diff','--name-only',head,reader_back)=='Meta/frozen-membership/mise.toml'
with tempfile.TemporaryDirectory(dir=out) as temp, ExitStack() as stack:
    stack.callback(git,'switch','--quiet','--detach',original)
    for path,leaf in [('tools','original-tools'),('build/tools-releases','original-cache')]:
        isolated(stack,Path(temp),path,leaf)
    for group,rev in [('previous',reader_back),('paired',head)]:
        git('switch','--quiet','--detach',rev)
        git('rm','--quiet','--','Meta/tools-release.json')
        tree=git('write-tree')
        removed=git('-c','user.name=Membership fixture','-c','user.email=fixture@localhost','commit-tree',tree,'-p',rev,'-m','Exercise the documented membership command on a retired aggregate')
        assert git('diff','--name-only',rev,removed)=='Meta/tools-release.json'
        git('switch','--quiet','--detach',removed)
        invocation=command(rev)
        for label,module,expected_status in cases:
            with change(label):
                process=subprocess.run(['/bin/bash','-c',invocation.replace(placeholder,shlex.quote(module))],cwd=host,capture_output=True)
                assert process.returncode==expected_status,(group,label,process.returncode,process.stderr[-700:])
                assert not process.stdout
                reader_rows.append(dict(group=group,case=label,status=process.returncode))
write(out/'membership.json',reader_rows)

REGISTERED_PATHS = """tools/Architecture/BannedSymbols.Determinism.txt
tools/Architecture/BannedSymbols.Guid.txt
tools/Architecture/BannedSymbols.txt
tools/StrataLint.Engine/Admission/Admission.cs
tools/StrataLint.Engine/Admission/BootstrapGate.cs
tools/StrataLint.Engine/Admission/BootstrapProtectionPolicy.cs
tools/StrataLint.Engine/Admission/LeanModels.cs
tools/StrataLint.Engine/Admission/RegManifestAgreement.cs
tools/StrataLint.Engine/Admission/ValidationProfile.cs
tools/StrataLint.Engine/Anchors/Anchor.cs
tools/StrataLint.Engine/Anchors/AnchorSchemes.cs
tools/StrataLint.Engine/Anchors/LeanImportClosure.cs
tools/StrataLint.Engine/AssemblyInfo.cs
tools/StrataLint.Engine/Authorization/HeartsAuthorizationLedger.cs
tools/StrataLint.Engine/Coordinates/Doi.cs
tools/StrataLint.Engine/Coordinates/DomainTypes.cs
tools/StrataLint.Engine/Coordinates/Gid.cs
tools/StrataLint.Engine/Coordinates/ProblemPoolPaths.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.ExperimentalMaterials.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.Paths.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.Reg.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.cs
tools/StrataLint.Engine/Coordinates/RepositoryPolicy.cs
tools/StrataLint.Engine/Coordinates/Routing.cs
tools/StrataLint.Engine/Coordinates/Target.cs
tools/StrataLint.Engine/Coverage/CiWorkflowDocument.cs
tools/StrataLint.Engine/Coverage/ScribeDescribeContract.cs
tools/StrataLint.Engine/Coverage/TowerManifest.cs
tools/StrataLint.Engine/Coverage/TowerManifestParser.cs
tools/StrataLint.Engine/Dag/LeanImportAdjacency.cs
tools/StrataLint.Engine/Dag/LeanTruthStates.cs
tools/StrataLint.Engine/FrozenState/FrozenStatePath.cs
tools/StrataLint.Engine/FrozenState/FrozenStateRecord.cs
tools/StrataLint.Engine/FrozenState/FrozenStateWriter.cs
tools/StrataLint.Engine/Ledger/Admission/FrozenLedgerDeltaPredicate.cs
tools/StrataLint.Engine/Ledger/Admission/LeanPropositionSourceExtractor.cs
tools/StrataLint.Engine/Ledger/Admission/LeanSourceTokenizer.cs
tools/StrataLint.Engine/Ledger/FrozenContentAddress.cs
tools/StrataLint.Engine/Ledger/FrozenContentModels.cs
tools/StrataLint.Engine/Ledger/FrozenStatementIndex.cs
tools/StrataLint.Engine/Metadata/GeneratedArtifactInventory.cs
tools/StrataLint.Engine/RepositoryIo/AdmissionPlanePolicy.cs
tools/StrataLint.Engine/RepositoryIo/EngineeringProjectRegistry.cs
tools/StrataLint.Engine/RepositoryIo/FileMapCanonicalWriter.cs
tools/StrataLint.Engine/RepositoryIo/FileMapDocuments.cs
tools/StrataLint.Engine/RepositoryIo/FileMapEvidence.cs
tools/StrataLint.Engine/RepositoryIo/FileMapGlob.cs
tools/StrataLint.Engine/RepositoryIo/FileMapManifest.cs
tools/StrataLint.Engine/RepositoryIo/FileMapSymlinkPolicy.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateDefinitionReference.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateEvidence.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateJson.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateSelection.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateTheoremSelection.cs
tools/StrataLint.Engine/RepositoryIo/LeanReportDependencySources.cs
tools/StrataLint.Engine/RepositoryIo/RegisteredCheckMaterials.cs
tools/StrataLint.Engine/RepositoryIo/ReportProducerScope.cs
tools/StrataLint.Engine/RepositoryIo/TestProjectTopologyPolicy.cs
tools/StrataLint.Engine/Rules/Anchors/AnchorReferenceRule.cs
tools/StrataLint.Engine/Rules/Capacity/RepositoryCapacityAudit.cs
tools/StrataLint.Engine/Rules/Capacity/RepositoryRules.LibraryCapacity.cs
tools/StrataLint.Engine/Rules/CurrentCapacity.cs
tools/StrataLint.Engine/Rules/ModuleStateGateRule.cs
tools/StrataLint.Engine/Rules/RegImplementationBoundary.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Admission.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Applicability.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Content.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Formulas.cs
tools/StrataLint.Engine/Rules/RepositoryRules.FrozenState.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Helpers.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Ledger.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Projections.cs
tools/StrataLint.Engine/Rules/RepositoryRules.RegManifest.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs
tools/StrataLint.Engine/Rules/RepositoryRules.StructuredScan.cs
tools/StrataLint.Engine/Rules/RepositoryRules.cs
tools/StrataLint.Engine/Rules/RuleCatalog.Source.cs
tools/StrataLint.Engine/Rules/RuleCatalog.cs
tools/StrataLint.Engine/Rules/RuleEngine.cs
tools/StrataLint.Engine/Rules/Scoping/RepositoryRules.Affected.cs
tools/StrataLint.Engine/Rules/Scoping/StrataLintEngineBuildInputs.cs
tools/StrataLint.Engine/Rules/ScribeBudget/RepositoryRules.ScribeBudget.cs
tools/StrataLint.Engine/Rules/ScribeBudget/ScribeLegacyConstructorScanner.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/RepositoryRules.ScribeNarrative.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/ScribeEmissionAttestation.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/ScribeNarrativeScanner.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/DeclaredTemplateBindingRule.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/DuplicateStatementAdvisory.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/LeanDeclarationSourceNames.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilityAdmissionRule.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilityDeclarationValidator.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilitySyntax.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitArguments.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitOptionTables.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitOptions.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceRevisionScanner.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceShellLexer.cs
tools/StrataLint.Engine/Rules/Trust/RepositoryRules.JudgeSurface.cs
tools/StrataLint.Engine/Runtime/GitRepositorySnapshotReader.cs
tools/StrataLint.Engine/Runtime/GitRepositoryTreeStream.cs
tools/StrataLint.Engine/Runtime/LeanCompiledArtifactReports.cs
tools/StrataLint.Engine/Runtime/MaintenanceLogAdapter.cs
tools/StrataLint.Engine/Runtime/SelfTestGovernancePolicy.cs
tools/StrataLint.Engine/Snapshot/CanonicalSnapshot.cs
tools/StrataLint.Engine/Snapshot/CanonicalStatementWriter.cs
tools/StrataLint.Engine/Snapshot/GitIndexRepositoryFiles.cs
tools/StrataLint.Engine/Snapshot/HistoricalTheoryPaths.cs
tools/StrataLint.Engine/Snapshot/LeanReportScope.cs
tools/StrataLint.Engine/Snapshot/RawLeanReportArtifact.cs
tools/StrataLint.Engine/Snapshot/RepositorySnapshot.cs
tools/StrataLint.Engine/Snapshot/ToolsRelease.cs
tools/StrataLint.Engine/StrataLint.Engine.csproj
tools/StrataLint.Engine/packages.lock.json
tools/StrataLint.Lean/CommandResult.cs
tools/StrataLint.Lean/Lean/CloneReceiptExit.cs
tools/StrataLint.Lean/Lean/DirectoryCloner.cs
tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs
tools/StrataLint.Lean/Lean/LeanCacheBudgetPolicy.cs
tools/StrataLint.Lean/Lean/LeanCacheCommandObservation.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.Dependencies.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.Ownership.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureReceipts.cs
tools/StrataLint.Lean/Lean/LeanCacheProvisioner.cs
tools/StrataLint.Lean/Lean/LeanCacheStateProbe.cs
tools/StrataLint.Lean/Lean/LeanDependencyLayerRestorer.cs
tools/StrataLint.Lean/Lean/LeanLakeExecutable.cs
tools/StrataLint.Lean/Lean/LeanMissingBuildProvisioner.cs
tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs
tools/StrataLint.Lean/Lean/LeanWorktreePins.cs
tools/StrataLint.Lean/Lean/RegWorkspaceCommand.cs
tools/StrataLint.Lean/Lean/WorktreeProcessRunner.cs
tools/StrataLint.Lean/LeanProgram.cs
tools/StrataLint.Lean/Properties/AssemblyInfo.cs
tools/StrataLint.Lean/StrataLint.Lean.csproj
tools/StrataLint.Lean/packages.lock.json
tools/Trureturing.Truth/Release/TruthReleaseBundleWriter.cs
tools/Trureturing.Truth/Release/TruthReleaseCompositionValidator.cs
tools/Trureturing.Truth/Release/TruthReleaseManifest.cs
tools/Trureturing.Truth/Release/TruthReleaseManifestJsonWriter.cs
tools/Trureturing.Truth/Release/TruthReleasePublication.cs
tools/Trureturing.Truth/Release/TruthReleasePublicationVerification.cs
tools/Trureturing.Truth/Release/TruthReleaseRawLeanReportValidator.cs
tools/Trureturing.Truth/Release/TruthReleaseVerification.cs
tools/Trureturing.Truth/Release/VerifiedTruthRelease.cs
tools/Trureturing.Truth/Sha256Sums.cs
tools/Trureturing.Truth/StrictOmegaMeasurement.cs
tools/Trureturing.Truth/StructuredCanonicalWriter.cs
tools/Trureturing.Truth/Trureturing.Truth.csproj
tools/Trureturing.Truth/TruthExport/TruthExportJson.cs
tools/Trureturing.Truth/TruthExport/TruthExportSchema.cs
tools/Trureturing.Truth/TruthExport/TruthExportValidation.cs
tools/Trureturing.Truth/TruthGraph/SourceSnapshot.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphJson.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphSchema.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphSnapshotIdentity.cs
tools/Trureturing.Truth/YamlSubsetParser.cs
tools/Trureturing.Truth/packages.lock.json
tools/lean-inspector/Inspector.lean
tools/lean-inspector/ReportWorkspace.lean
tools/lean-inspector/build_inputs.py
tools/lean-inspector/build_work.py
tools/lean-inspector/cached_roots.py
tools/lean-inspector/compiled_scope.py
tools/lean-inspector/direct_report.py
tools/lean-inspector/independent.py
tools/lean-inspector/lake-manifest.json
tools/lean-inspector/lakefile.lean
tools/lean-inspector/materials.py
tools/lean-inspector/native.py
tools/lean-inspector/program_inputs.py
tools/lean-inspector/projection_cache.py
tools/lean-inspector/publication.py
tools/lean-inspector/report_trace.py
tools/lean-inspector/report_workspace.py
tools/lean-inspector/scoped.py
tools/scripts/lean-report-pair.sh
tools/scripts/lib/resource-observation-lib.sh
tools/scripts/report/lean-report-input.sh
tools/scripts/report/lean-report-scoped.sh
tools/scripts/report/lean-report-selection.py
tools/scripts/report/report-consumer.sh
tools/scripts/report/report-supervisor.sh
tools/scripts/workflow/install-lean-toolchain.sh
tools/scripts/worktree/cache_material.py
tools/scripts/worktree/lean-cache-ensure.sh
tools/scripts/worktree/lean-cache-input.sh
tools/scripts/worktree/lean-cache-publish.sh
tools/scripts/worktree/lean-cache-run.sh
tools/scripts/worktree/lean-git/git
tools/scripts/worktree/lean_cache.py"""
ADDITIONAL_PATHS = """tools/Architecture/BannedSymbols.Determinism.txt
tools/Architecture/BannedSymbols.Guid.txt
tools/Architecture/BannedSymbols.txt
tools/StrataLint.Engine/Admission/Admission.cs
tools/StrataLint.Engine/Admission/BootstrapGate.cs
tools/StrataLint.Engine/Admission/BootstrapProtectionPolicy.cs
tools/StrataLint.Engine/Admission/LeanModels.cs
tools/StrataLint.Engine/Admission/RegManifestAgreement.cs
tools/StrataLint.Engine/Admission/ValidationProfile.cs
tools/StrataLint.Engine/Anchors/Anchor.cs
tools/StrataLint.Engine/Anchors/AnchorSchemes.cs
tools/StrataLint.Engine/Anchors/LeanImportClosure.cs
tools/StrataLint.Engine/AssemblyInfo.cs
tools/StrataLint.Engine/Authorization/HeartsAuthorizationLedger.cs
tools/StrataLint.Engine/Coordinates/Doi.cs
tools/StrataLint.Engine/Coordinates/DomainTypes.cs
tools/StrataLint.Engine/Coordinates/Gid.cs
tools/StrataLint.Engine/Coordinates/ProblemPoolPaths.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.ExperimentalMaterials.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.Paths.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.Reg.cs
tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.cs
tools/StrataLint.Engine/Coordinates/RepositoryPolicy.cs
tools/StrataLint.Engine/Coordinates/Routing.cs
tools/StrataLint.Engine/Coordinates/Target.cs
tools/StrataLint.Engine/Coverage/CiWorkflowDocument.cs
tools/StrataLint.Engine/Coverage/ScribeDescribeContract.cs
tools/StrataLint.Engine/Coverage/TowerManifest.cs
tools/StrataLint.Engine/Coverage/TowerManifestParser.cs
tools/StrataLint.Engine/Dag/LeanImportAdjacency.cs
tools/StrataLint.Engine/Dag/LeanTruthStates.cs
tools/StrataLint.Engine/FrozenState/FrozenStatePath.cs
tools/StrataLint.Engine/FrozenState/FrozenStateRecord.cs
tools/StrataLint.Engine/FrozenState/FrozenStateWriter.cs
tools/StrataLint.Engine/Ledger/Admission/FrozenLedgerDeltaPredicate.cs
tools/StrataLint.Engine/Ledger/Admission/LeanPropositionSourceExtractor.cs
tools/StrataLint.Engine/Ledger/Admission/LeanSourceTokenizer.cs
tools/StrataLint.Engine/Ledger/FrozenContentAddress.cs
tools/StrataLint.Engine/Ledger/FrozenContentModels.cs
tools/StrataLint.Engine/Ledger/FrozenStatementIndex.cs
tools/StrataLint.Engine/Metadata/GeneratedArtifactInventory.cs
tools/StrataLint.Engine/RepositoryIo/AdmissionPlanePolicy.cs
tools/StrataLint.Engine/RepositoryIo/EngineeringProjectRegistry.cs
tools/StrataLint.Engine/RepositoryIo/FileMapCanonicalWriter.cs
tools/StrataLint.Engine/RepositoryIo/FileMapDocuments.cs
tools/StrataLint.Engine/RepositoryIo/FileMapEvidence.cs
tools/StrataLint.Engine/RepositoryIo/FileMapGlob.cs
tools/StrataLint.Engine/RepositoryIo/FileMapManifest.cs
tools/StrataLint.Engine/RepositoryIo/FileMapSymlinkPolicy.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateDefinitionReference.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateEvidence.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateJson.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateSelection.cs
tools/StrataLint.Engine/RepositoryIo/InformationTemplateTheoremSelection.cs
tools/StrataLint.Engine/RepositoryIo/LeanReportDependencySources.cs
tools/StrataLint.Engine/RepositoryIo/RegisteredCheckMaterials.cs
tools/StrataLint.Engine/RepositoryIo/ReportProducerScope.cs
tools/StrataLint.Engine/RepositoryIo/TestProjectTopologyPolicy.cs
tools/StrataLint.Engine/Rules/Anchors/AnchorReferenceRule.cs
tools/StrataLint.Engine/Rules/Capacity/RepositoryCapacityAudit.cs
tools/StrataLint.Engine/Rules/Capacity/RepositoryRules.LibraryCapacity.cs
tools/StrataLint.Engine/Rules/CurrentCapacity.cs
tools/StrataLint.Engine/Rules/ModuleStateGateRule.cs
tools/StrataLint.Engine/Rules/RegImplementationBoundary.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Admission.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Applicability.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Content.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Formulas.cs
tools/StrataLint.Engine/Rules/RepositoryRules.FrozenState.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Helpers.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Ledger.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Projections.cs
tools/StrataLint.Engine/Rules/RepositoryRules.RegManifest.cs
tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs
tools/StrataLint.Engine/Rules/RepositoryRules.StructuredScan.cs
tools/StrataLint.Engine/Rules/RepositoryRules.cs
tools/StrataLint.Engine/Rules/RuleCatalog.Source.cs
tools/StrataLint.Engine/Rules/RuleCatalog.cs
tools/StrataLint.Engine/Rules/RuleEngine.cs
tools/StrataLint.Engine/Rules/Scoping/RepositoryRules.Affected.cs
tools/StrataLint.Engine/Rules/Scoping/StrataLintEngineBuildInputs.cs
tools/StrataLint.Engine/Rules/ScribeBudget/RepositoryRules.ScribeBudget.cs
tools/StrataLint.Engine/Rules/ScribeBudget/ScribeLegacyConstructorScanner.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/RepositoryRules.ScribeNarrative.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/ScribeEmissionAttestation.cs
tools/StrataLint.Engine/Rules/ScribeNarrative/ScribeNarrativeScanner.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/DeclaredTemplateBindingRule.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/DuplicateStatementAdvisory.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/LeanDeclarationSourceNames.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilityAdmissionRule.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilityDeclarationValidator.cs
tools/StrataLint.Engine/Rules/TheoryGeneration/UtilitySyntax.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitArguments.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitOptionTables.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitOptions.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceRevisionScanner.cs
tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceShellLexer.cs
tools/StrataLint.Engine/Rules/Trust/RepositoryRules.JudgeSurface.cs
tools/StrataLint.Engine/Runtime/GitRepositorySnapshotReader.cs
tools/StrataLint.Engine/Runtime/GitRepositoryTreeStream.cs
tools/StrataLint.Engine/Runtime/LeanCompiledArtifactReports.cs
tools/StrataLint.Engine/Runtime/MaintenanceLogAdapter.cs
tools/StrataLint.Engine/Runtime/SelfTestGovernancePolicy.cs
tools/StrataLint.Engine/Snapshot/CanonicalSnapshot.cs
tools/StrataLint.Engine/Snapshot/CanonicalStatementWriter.cs
tools/StrataLint.Engine/Snapshot/GitIndexRepositoryFiles.cs
tools/StrataLint.Engine/Snapshot/HistoricalTheoryPaths.cs
tools/StrataLint.Engine/Snapshot/LeanReportScope.cs
tools/StrataLint.Engine/Snapshot/RawLeanReportArtifact.cs
tools/StrataLint.Engine/Snapshot/RepositorySnapshot.cs
tools/StrataLint.Engine/Snapshot/ToolsRelease.cs
tools/StrataLint.Engine/StrataLint.Engine.csproj
tools/StrataLint.Engine/packages.lock.json
tools/StrataLint.Lean/CommandResult.cs
tools/StrataLint.Lean/Lean/CloneReceiptExit.cs
tools/StrataLint.Lean/Lean/DirectoryCloner.cs
tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs
tools/StrataLint.Lean/Lean/LeanCacheBudgetPolicy.cs
tools/StrataLint.Lean/Lean/LeanCacheCommandObservation.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.Dependencies.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.Ownership.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureCommand.cs
tools/StrataLint.Lean/Lean/LeanCacheEnsureReceipts.cs
tools/StrataLint.Lean/Lean/LeanCacheProvisioner.cs
tools/StrataLint.Lean/Lean/LeanCacheStateProbe.cs
tools/StrataLint.Lean/Lean/LeanDependencyLayerRestorer.cs
tools/StrataLint.Lean/Lean/LeanLakeExecutable.cs
tools/StrataLint.Lean/Lean/LeanMissingBuildProvisioner.cs
tools/StrataLint.Lean/Lean/LeanWorktreePins.cs
tools/StrataLint.Lean/Lean/RegWorkspaceCommand.cs
tools/StrataLint.Lean/Lean/WorktreeProcessRunner.cs
tools/StrataLint.Lean/LeanProgram.cs
tools/StrataLint.Lean/Properties/AssemblyInfo.cs
tools/StrataLint.Lean/StrataLint.Lean.csproj
tools/StrataLint.Lean/packages.lock.json
tools/Trureturing.Truth/Release/TruthReleaseBundleWriter.cs
tools/Trureturing.Truth/Release/TruthReleaseCompositionValidator.cs
tools/Trureturing.Truth/Release/TruthReleaseManifest.cs
tools/Trureturing.Truth/Release/TruthReleaseManifestJsonWriter.cs
tools/Trureturing.Truth/Release/TruthReleasePublication.cs
tools/Trureturing.Truth/Release/TruthReleasePublicationVerification.cs
tools/Trureturing.Truth/Release/TruthReleaseRawLeanReportValidator.cs
tools/Trureturing.Truth/Release/TruthReleaseVerification.cs
tools/Trureturing.Truth/Release/VerifiedTruthRelease.cs
tools/Trureturing.Truth/Sha256Sums.cs
tools/Trureturing.Truth/StrictOmegaMeasurement.cs
tools/Trureturing.Truth/StructuredCanonicalWriter.cs
tools/Trureturing.Truth/Trureturing.Truth.csproj
tools/Trureturing.Truth/TruthExport/TruthExportJson.cs
tools/Trureturing.Truth/TruthExport/TruthExportSchema.cs
tools/Trureturing.Truth/TruthExport/TruthExportValidation.cs
tools/Trureturing.Truth/TruthGraph/SourceSnapshot.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphJson.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphSchema.cs
tools/Trureturing.Truth/TruthGraph/TruthGraphSnapshotIdentity.cs
tools/Trureturing.Truth/YamlSubsetParser.cs
tools/Trureturing.Truth/packages.lock.json
tools/scripts/lean-report-pair.sh
tools/scripts/report/lean-report-scoped.sh
tools/scripts/report/report-consumer.sh
tools/scripts/workflow/install-lean-toolchain.sh
tools/scripts/worktree/lean-cache-publish.sh"""
rows=[]
module="D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json"
record=host/"Golden/Frozen/state"/module
old=json.loads(record.read_bytes())
seed={**old,"declarations":[{k:v for k,v in item.items() if k not in ("libraries","axioms","strict_omega")}
                           for item in old["declarations"]]}
assert set(seed)=={"statement_id","declarations"} and len(seed["declarations"])==76
initial=encode(seed)
expected="546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670"
expected_report="0ae06a59f71a60cc05c14fdcc57da98b7d000ade6d92801919928711b8bc4543"
scratch=Path(tempfile.mkdtemp(prefix="frozen-compare-",dir=out.parent))
with ExitStack() as stack:
    git("switch","--quiet","--detach",base)
    stack.callback(git,"switch","--quiet","--detach",original)
    for relative,short in [("tools","tools"),("Meta/tools-release.json","aggregate-pin"),("build/tools-releases","archive"),
                           ("Golden/Frozen/state","state"),(".lake/build/lean-inspector/modules","module-reports")]:
        isolated(stack,scratch,relative,short)
    record.parent.mkdir(parents=True)
    record.write_bytes(initial)
    shim=scratch/"bin";shim.mkdir()
    observe=shim/"dotnet"
    observe.write_text("""#!/usr/bin/env python3
import json,os,shutil,sys
from pathlib import Path
args=sys.argv[1:]
capture=Path(os.environ['FROZEN_CAPTURE'])
with (capture/'dotnet.jsonl').open('a') as stream:
    print(json.dumps(args),file=stream)
if 'ledger-align' in args:
    selection = ('TRURETURING_FROZEN_INTERFACE_INVENTORY','STRATALINT_FROZEN_REFRESH_MEASURER','STRATALINT_LEAN_PRODUCER_DLL',
                 'TRURETURING_REG_CONFIG_DIR','TRURETURING_INTERFACE_INVENTORY','TRURETURING_REG_MANIFEST')
    (capture/'ledger-env.json').write_text(json.dumps({k:os.environ[k] for k in selection if k in os.environ}))
    src=Path(args[args.index('--candidate-lean-report')+1])
    for material in src.parent.iterdir():
        if material.is_file() and (material.name==src.name or material.name.startswith(src.name+'.')):
            shutil.copyfile(material,capture/('report.json'+material.name[len(src.name):]))
os.execv(os.environ['FROZEN_REAL_DOTNET'],[os.environ['FROZEN_REAL_DOTNET'],*args])
""")
    observe.chmod(0o755)
    env=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],FROZEN_REAL_DOTNET=str(Path(shutil.which("dotnet")).resolve()),
            MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MSBUILDDISABLENODEREUSE="1",
            UseSharedCompilation="false",STRATALINT_CACHE_WRITES="false",STRATALINT_ACCEPT_COLD_BUILD="1",
            LAKE_CACHE_DIR=str(scratch/"lake-cache"),LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    if len(sys.argv)>1:
        for key,suffix in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
            env[key]=str(host.parent.parent/"frozen-retirement"/suffix)
    for key in ("STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_FROZEN_REFRESH_MEASURER","TRURETURING_FROZEN_INTERFACE_INVENTORY",
                "STRATALINT_SCOPED_REPORT_DRIVER","STRATALINT_REPORT_FACT_SELECTION"):
        env.pop(key,None)
    members = REGISTERED_PATHS.splitlines()
    extra = ADDITIONAL_PATHS.splitlines()
    def snapshot():
        return {name: [stat.S_IMODE(path.stat().st_mode), sha(path.read_bytes())]
                for name in members if (path := host/name).is_file() and not path.is_symlink()}
    def fingerprint(files):
        return sha(json.dumps(files, sort_keys=True, separators=(",", ":")).encode())
    def verify_origins(folder):
        source = runpy.run_path(str(host/"tools/scripts/report/lean-report-selection.py"))
        selection = source["Selection"](host)
        projection = selection.projection("lean-report").encode("ascii")
        inputs = {name:sha(projection if name == source["MANIFEST"] else selection.safe_file(name).read_bytes())
                  for name in selection.producer_paths("lean-report")}
        assert "Meta/tools-release.json" not in inputs and set(members) <= inputs.keys()
        producer = sha(b"".join(k.encode()+b"\0"+v.encode()+b"\n" for k,v in inputs.items()))
        binary = host/".lake/build/lean-inspector/producer/bin/reportInspector"
        executable = sha(binary.read_bytes())
        origins = json.loads((folder/"report.json.provenance.json").read_bytes())["module_origins"]
        for value in origins.values():
            assert value["producer_sources_sha256"] == producer and value["inspector_executable_sha256"] == executable
        write(folder/"source-origins.json", dict(files=inputs, producer=producer, executable=executable, members=snapshot()))
        return producer
    def run(name,rev,code,signature):
        folder=out/name;folder.mkdir(exist_ok=True)
        before=(record.read_bytes(),record.stat().st_mtime_ns) if record.exists() else None
        logs=folder/"make.log"
        with logs.open("wb") as stream:
            ret=subprocess.run(["make","frozen-refresh"],cwd=host,env=env|{"FROZEN_CAPTURE":str(folder)},stdout=stream,stderr=subprocess.STDOUT).returncode
        message=logs.read_text(errors="replace")
        assert ret==code and signature in message,(name,ret,message[-1600:])
        for missing in ("Meta/tools-release.json","tools/scripts/agent/frozen-dependencies.sh","tools/StrataLint.Cli/StrataLint.Cli.csproj"):
            assert not (host/missing).exists(),missing
        assert not list((host/"build/tools-releases").glob("*.tar.gz"))
        row=dict(case=name,revision=rev,exit=ret,state=sha(record.read_bytes()) if record.exists() else None)
        if (folder/"report.json").exists():
            row["report"]=sha((folder/"report.json").read_bytes()); assert row["report"]==expected_report
            provenance=json.loads((folder/"report.json.provenance.json").read_bytes())
            assert len(provenance["module_origins"])==7 and provenance["report_sha256"]==row["report"]
            calls=[json.loads(line) for line in (folder/"dotnet.jsonl").read_text().splitlines()]
            assert not any(call[:1]==["build"] for call in calls)
            (align,)=[call for call in calls if "ledger-align" in call]
            assert not Path(align[0]).is_relative_to(host) and Path(align[0]).parts[-2:]==("managed","StrataLint.dll")
            work,=[json.loads(line.split(" ",1)[1]) for line in message.splitlines() if line.startswith("LEAN_INSPECTOR_SCOPED_WORK ")]
            assert work["selected_modules"]==7
            row["work"]=work
        if name=="cold":
            row["producer_sha256"] = verify_origins(folder)
            assert row["state"]==expected and row["work"]["extracted_modules"]==7,row
        elif name=="repeat":
            assert row["state"]==expected and row["work"]["extracted_modules"]==0
        elif before:
            assert before==(record.read_bytes(),record.stat().st_mtime_ns),name
        print(row,flush=True);rows.append(row)
    old_missing = "Usage: trureturing-compiled-judge-runtime"
    run("original-cold",base,2,old_missing)
    observed = snapshot()
    assert not observed
    git("switch","--quiet","--detach",head)
    runtime = "trureturing-compiled-judge-runtime"
    archived = Path(subprocess.check_output(["mise","-q","-C","Meta/frozen-refresh-workspace","exec","http:"+runtime,"--","/usr/bin/which",runtime],
                                             cwd=host, env=env, text=True).strip()).parent
    kept = "tools/StrataLint.Engine/StrataLint.Engine.csproj"
    conflict = "tools/Trureturing.Truth/Trureturing.Truth.csproj"
    for name in [kept,conflict]:
        path = host/name
        assert not path.exists()
        path.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(archived/name,path)
    inode = (host/kept).stat().st_ino
    (host/conflict).write_bytes((host/conflict).read_bytes()+b"\n")
    partial = snapshot()
    run("project-conflict",head,2,"runtime file collision at "+str(host/conflict))
    assert snapshot()==partial and (host/kept).stat().st_ino==inode
    (host/conflict).unlink()
    run("cold",head,0,"FROZEN_REFRESH_OK selectors=1")
    captured = out/'cold'
    args,=[json.loads(l) for l in (captured/'dotnet.jsonl').read_text().splitlines() if 'ledger-align' in json.loads(l)]
    driver_env=env|json.loads((captured/'ledger-env.json').read_bytes())
    driver_env['PATH']=os.environ['PATH']
    reader_checks=[]
    for label,revision in [('paired',head),('previous',reader_back)]:
        git('switch','--quiet','--detach',revision)
        native=Path(subprocess.check_output(['mise','-q','-C','Meta/frozen-membership','exec','http:trureturing-frozen-refresh','--','/usr/bin/which','trureturing-frozen-refresh'],env=env,cwd=host,text=True).strip())
        command_args=args.copy()
        command_args[0]=str(native.parent/'managed/StrataLint.dll')
        idx=command_args.index('--candidate-lean-report')+1
        authority=driver_env|{'STRATALINT_FROZEN_REFRESH_MEASURER':str(native),'STRATALINT_LEAN_PRODUCER_DLL':str(native.parent/'managed/StrataLint.Lean.dll')}
        for mode in ['valid','noncanonical']:
            base_report=captured/'report.json'
            test_path=out/('explicit-'+label+'-'+mode+'.json')
            test_path.write_bytes(base_report.read_bytes() if mode=='valid' else b' '+base_report.read_bytes())
            assert (captured/'report.json.materials.zip').is_file()
            for sidecar in captured.glob('report.json.*'):
                shutil.copyfile(sidecar,str(test_path)+sidecar.name[len('report.json'):])
            command_args[idx]=str(test_path)
            previous_state=record.read_bytes()
            with (out/(label+'-'+mode+'.log')).open('wb') as log:
                process=subprocess.run([driver_env['FROZEN_REAL_DOTNET'],*command_args],cwd=host,env=authority,stdout=log,stderr=log)
            diagnostic=(out/(label+'-'+mode+'.log')).read_text(errors='replace')
            assert process.returncode==0 if mode=='valid' else process.returncode!=0
            if mode=='noncanonical':
                assert 'canonical' in diagnostic.lower(),diagnostic[-1700:]
            assert previous_state==record.read_bytes()
            reader_checks.append(dict(profile=label,mode=mode,exit=process.returncode,state=sha(record.read_bytes())))
    git('switch','--quiet','--detach',head)
    write(out/'ledger-readers.json',reader_checks)
    all_members = snapshot()
    assert len(all_members)==191 and fingerprint(all_members)=="c3b8f85f3cffc6eb94ad0afee271b93d059ea0b006ba97e3d35e7d081cb01bb5", fingerprint(all_members)
    assert (host/kept).stat().st_ino==inode
    run("repeat",head,0,"FROZEN_REFRESH_OK selectors=1")
    assert rows[-1]["work"]["extracted_modules"]==0
    record.write_bytes(encode(seed|dict(statement_id="sha256:"+"0"*64)))
    run("wrong-pin",head,2,"pin or declaration inventory does not match")
    record.write_bytes(initial)
    bad=host/"Golden/Frozen/state/Bad.lean.json";bad.symlink_to(record)
    run("invalid-member",head,2,"FROZEN_REFRESH_INVALID state path")
    bad.unlink();record.unlink()
    run("empty",head,0,"FROZEN_REFRESH_OK selectors=0")
    record.write_bytes(initial)
    git("switch","--quiet","--detach",back)
    run("single-pin-rollback-warm",back,2,old_missing)
    assert snapshot()==all_members
    parked=scratch/"all-warm-inputs"
    (host/"tools").rename(parked)
    record.write_bytes(initial)
    run("single-pin-rollback-cold",back,2,old_missing)
    assert snapshot()==observed
assert git("rev-parse","HEAD")==original and not git("status","--porcelain")
shutil.rmtree(scratch)
write(out/"results.json",rows)
