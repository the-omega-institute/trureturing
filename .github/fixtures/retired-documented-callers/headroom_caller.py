"""The engineering specification's tool-source capacity survey row."""
import re

SPEC = 'docs/develop/spec/golden-ledger-repo-spec.md'
PROGRAM = 'trureturing-tool-headroom'
PROFILE = 'Meta/tool-source-headroom/mise.toml'
COMMAND = 'mise --quiet -C Meta/tool-source-headroom exec http:'+PROGRAM+' -- /usr/bin/env -C "$PWD" '+PROGRAM+' HEAD'
ORIGINAL = 'bash tools/scripts/agent/headroom.sh HEAD'
ROW = re.compile(r'^\|\s*查指定修订的工具文件 / 目录容量余量\s*\|\s*`([^`\n]+)`\s*\|\s*$',re.M)


def locate(text):
    matches = list(ROW.finditer(text))
    if len(matches) != 1:
        raise ValueError('documented capacity command missing or ambiguous')
    return matches[0]


def command(text):
    return locate(text).group(1)


def adopt(text):
    row = locate(text)
    if row.group(1) != ORIGINAL:
        raise ValueError('capacity command changed in the selected engineering specification')
    return text[:row.start(1)] + COMMAND + text[row.end(1):]
