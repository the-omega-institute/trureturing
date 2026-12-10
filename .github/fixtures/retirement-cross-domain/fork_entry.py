"""Read the fork check command from the selected revision's published shell block."""
import re
import shlex

SKILL = "skills/lean-fork-contribute/SKILL.md"
PROFILE = "Meta/fork-contribution/mise.toml"
NATIVE = ("mise", "-C", "Meta/fork-contribution", "exec", "http:trureturing-fork-scope", "--", "trureturing-fork-scope", "check")
HISTORICAL = {"skills/lean-fork-contribute/scripts/check.py", "tools/lean-fork-contribute/scripts/check.py",
              "tools/scripts/lean-fork-contribute/scripts/check.py"}


def documented(text):
    matches = []
    for block in re.findall(r"^```(?:sh|bash)\n(.*?)^```[ \t]*$", text, re.M | re.S):
        for line in block.replace("\\\n", " ").splitlines():
            if not line.startswith(("mise ", "python3 ")):
                continue
            words = shlex.split(line)
            native = tuple(words[:len(NATIVE)]) == NATIVE
            if native or (words[:1] == ["python3"] and len(words) > 1 and words[1] in HISTORICAL):
                prefix = len(NATIVE) if native else 2
                args = words[prefix:]
                if args[:5] != ["--repository", "$PWD", "--base", "$CONTRIBUTION_BASE", "--module"] or len(args) < 6:
                    raise ValueError("fork command lost its documented repository, base or module")
                matches.append((tuple(words[:prefix]), block.strip()))
    if len(matches) != 1:
        raise ValueError("public fork audit invocation is missing or ambiguous")
    return matches[0]
