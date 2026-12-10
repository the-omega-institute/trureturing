"""Collect successful unittest identifiers, including tests that wrote to stderr before the result."""
import re

def passed(log):
    text = log.decode()
    header = r"^test_\S+ \(([^)\n]+)\) \.\.\. "
    if re.search(r"^OK$", text, re.M):
        cases = sorted(re.findall(header, text, re.M))
        assert len(set(cases)) == len(cases)
        assert re.search(rf"^Ran {len(cases)} tests? in ", text, re.M)
        return cases
    return sorted(re.findall(header+r"ok$", text, re.M))
