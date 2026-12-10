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
    current_rows = {row['pattern']: row for row in current}
    ordinal = lambda pattern: pattern.encode('utf-16-be')
    pending = iter(sorted(missing, key=ordinal))
    name = next(pending, None)
    lines = []
    seen = []
    for line in selected.splitlines(keepends=True):
        match = re.match(rb'  \{ pattern = "([^"]+)"', line)
        if match and match[1].decode() in current_rows:
            current_name = match[1].decode()
            seen.append(current_name)
            while name is not None and ordinal(name) < ordinal(current_name):
                lines.append(source_lines[name])
                name = next(pending, None)
            lines.append(line)
            if len(seen) == len(current) and name is not None:
                lines.append(source_lines[name])
                lines.extend(source_lines[later] for later in pending)
                name = None
        else:
            lines.append(line)
    assert seen == sorted(current_rows, key=ordinal) and name is None
    result = b''.join(lines)
    updated = tomllib.loads(result.decode())
    expected = tomllib.loads(selected.decode())
    expected['files'] = sorted(current + list(missing.values()), key=lambda row: ordinal(row['pattern']))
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
