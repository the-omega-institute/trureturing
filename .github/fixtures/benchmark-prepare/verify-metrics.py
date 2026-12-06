"""Check the original inventory and each freshly produced preparation report."""

import json
import math
from pathlib import Path
import sys


FIELDS = {
    'common_target_seconds',
    'extra_build_seconds',
    'extra_targets',
    'program_verification_seconds',
    'program_verifications',
    'workspace_readers_rebuilt',
}
TARGETS = ['leanInspector/reportWorkspace']
ORIGINAL = ['46315110739', '46323317890', '46331781070', '46367377568', '46415619206']


def check_inventory(path):
    rows = json.loads(path.read_bytes())
    for run in ORIGINAL:
        row = rows[run]
        assert row['records'] == 15, (run, row)
        assert row['schemas'] == [sorted(FIELDS)], (run, row)
        assert row['extra_targets'] == [TARGETS], (run, row)
        assert row['verifications'] == row['rebuilt'] == [1], (run, row)
        assert 0 < row['common_seconds'][0] <= row['common_seconds'][1], (run, row)
    print('75 original preparations across 5 runs match the six-field contract')


def check_measurement(path, rebuilt):
    row = json.loads(path.read_bytes())
    assert set(row) == FIELDS, row
    for field in ('common_target_seconds', 'extra_build_seconds', 'program_verification_seconds'):
        assert type(row[field]) in (int, float) and math.isfinite(row[field]) and row[field] > 0, row
    assert row['extra_targets'] == TARGETS, row
    assert type(row['program_verifications']) is int and row['program_verifications'] == 1, row
    assert type(row['workspace_readers_rebuilt']) is int and row['workspace_readers_rebuilt'] == rebuilt, row


if __name__ == '__main__':
    check_inventory(Path(__file__).with_name('prepare-original-metrics.json'))
    if len(sys.argv) == 3:
        check_measurement(Path(sys.argv[1]), int(sys.argv[2]))
