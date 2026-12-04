"""Compare the actual Make receipts, lock interactions and journal for a single platform."""
from pathlib import Path
import json
import sys

old, selected, rollback = map(Path, sys.argv[1:])
def rows(directory):
    return {row['name']: row for row in json.loads((directory/'result.json').read_text())}
original = rows(old)
assert original and original['default']['guard'] and original['default']['receipts']
assert original['default']['receipts'] == [{'status':'failed','reason':'shared Lean cache publication requires Cache Release Publish'}]
assert original['bad-source-busy-lock']['receipts'][0]['reason']=='tools installation guard is busy'
assert [r['event'] for r in original['default']['events']] == [
    'run_started','operation_started','operation_finished','run_finished']
assert original['parent-run']['events'][0]['parent_run_id']=='original-parent'
for directory in (selected, rollback):
    actual = rows(directory)
    assert actual.keys() == original.keys()
    for name, baseline in original.items():
        assert actual[name]==baseline,(name,baseline,actual[name])
    print(directory, len(actual), 'complete receipts match')
