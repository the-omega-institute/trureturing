"""Recompute the compiler snapshot on the source that retired the aggregate pin."""
import hashlib
import json
import sys
from pathlib import Path


def regenerate(root, plan, key, revision, observations):
    sys.path.insert(0, str(root / 'tools/scripts/worktree'))
    from lean_module_cache import checkout_targets
    from lean_module_dag import module_snapshot, decode_scope

    dag = plan['compiler_dag']
    assert 'Meta/tools-release.json' in dag['files']
    assert not (root / 'Meta/tools-release.json').exists()
    modules, targets = checkout_targets(root, kind='compiler')
    assignment = dag['units'][key]
    scope = set(assignment['members']) | decode_scope(assignment['restore'], dag['names'])
    snapshot = module_snapshot(root, modules, targets)
    old = plan['targets']
    def identity(value):
        raw = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
        return hashlib.sha256(raw).hexdigest()
    changed = sorted(n for n in scope if n not in targets or not all(old[n][v] == targets[n][v] for v in ('key', 'deps')))
    metadata_changed = sorted(n for n in scope if dag['modules'].get(n) != snapshot['modules'].get(n))
    evidence = dict(source=revision, real_planner=['checkout_targets', 'module_snapshot'],
                    target_count=len(targets), dependency_closure=len(scope), changed_target_inputs=changed,
                    changed_module_metadata=metadata_changed, snapshot_files=snapshot['files'],
                    old_snapshot_files_sha256=identity(dag['files']), snapshot_sha256=identity(snapshot),
                    matching_environment=snapshot['environment']==dag['environment'])
    (observations / 'plan-inputs.json').write_text(json.dumps(evidence, indent=2) + '\n')
    assert not changed and not metadata_changed and evidence['matching_environment'], evidence
    assert 'Meta/tools-release.json' not in snapshot['files']
    plan.update(source=revision, version='lean-modules-' + revision)
    dag.update(snapshot)
    return evidence
