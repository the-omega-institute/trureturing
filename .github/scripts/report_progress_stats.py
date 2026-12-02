"""Publish small source-bound counters in an existing protected Report assignment's name."""

import re

SUFFIX = re.compile(r"-source-([a-f0-9]{40})-ready-(\d+)-cached-(\d+)-modules-(\d+)-shards-(\d+)\Z")


def artifact_prefix(phase, attempt, batch):
    return f"report-work-{phase}-{attempt}-{batch}"


def artifact_stats(name):
    match = SUFFIX.search(name)
    if match:
        source, ready, cached, modules, shards = match.groups()
        return name[:match.start()], source, tuple(map(int, (ready, cached, modules, shards)))
    return name, None, None


def with_stats(name, execution):
    if counts := execution.get("observation"):
        ready, cached, modules, shards = counts
        return (f"{name}-source-{execution['layout']['source']}-ready-{ready}-cached-{cached}"
                f"-modules-{modules}-shards-{shards}")
    return name
