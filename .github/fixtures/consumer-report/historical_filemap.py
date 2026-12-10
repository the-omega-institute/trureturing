"""Restore registrations supplied by the original Tools edition on its comparison tree."""
from functools import lru_cache
import re
import tomllib


def records(data):
    return tomllib.loads(data.decode())['files']


def restore(selected, historical):
    original = records(historical)
    current = records(selected)
    selected_patterns = {row['pattern'] for row in current}
    missing = {row['pattern']: row for row in original
               if row['pattern'].startswith('tools/') and row['pattern'] not in selected_patterns}
    assert missing and len(selected_patterns) == len(current)
    source_lines = {}
    for line in historical.splitlines(keepends=True):
        match = re.match(rb'  \{ pattern = "([^"]+)"', line)
        if match and match[1].decode() in missing:
            name = match[1].decode()
            assert name not in source_lines
            source_lines[name] = line
    assert source_lines.keys() == missing.keys()
    start = b'\nfiles = [\n'
    assert selected.count(start) == 1
    begin, array = selected.split(start)
    body, end, suffix = array.partition(b'\n]\n')
    assert end
    added = b''.join(source_lines[name] for name in sorted(missing))
    result = begin + start + body + b'\n' + added + end[1:] + suffix
    updated = tomllib.loads(result.decode())
    expected = tomllib.loads(selected.decode())
    expected['files'].extend(missing[name] for name in sorted(missing))
    assert updated == expected
    return result, sorted(missing)


@lru_cache(maxsize=None)
def matcher(pattern):
    fragments = {'**/': '(?:.*/)?', '**': '.*', '*': '[^/]*'}
    return re.compile(''.join(fragments.get(token, re.escape(token))
                              for token in re.split(r'(\*\*/|\*\*|\*)', pattern)))


def owners(rows, path):
    return [row['pattern'] for row in rows if matcher(row['pattern']).fullmatch(path)
            and not any(matcher(item).fullmatch(path) for item in row.get('exclude', []))]


def check_coverage(before, after, fragment_rows, additions, members):
    prior = records(before) + fragment_rows
    restored = records(after) + fragment_rows
    covered = set()
    for path in members:
        assert not owners(prior, path), path
        registered, = owners(restored, path)
        assert registered in additions, (path, registered)
        covered.add(registered)
    assert covered == set(additions)
