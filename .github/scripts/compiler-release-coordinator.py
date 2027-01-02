"""Shared helpers for Report and Omega jobs."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
from functools import lru_cache


def read(path):
    return json.loads(path.read_bytes())


def positive(value):
    number = int(value)
    if number < 1:
        raise ValueError("expected a positive integer")
    return number


def valid_ids(values, valid):
    return isinstance(values, list) and all(valid(v) for v in values) and len(values) == len(set(values))


def check_publisher(command, request, profile):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "request.json"
        path.write_text(json.dumps(request, separators=(",", ":")))
        args = [ready_publisher(profile), command, str(path)]
        result = subprocess.run(args, capture_output=True, text=True)
        if result.returncode:
            raise ValueError(result.stderr.strip() or f"{command} rejected the request")
        if result.stdout:
            return json.loads(result.stdout)


def validate_receipts(plan, receipts, profile):
    if not isinstance(receipts, dict):
        raise ValueError("compiler receipts must be keyed by unit")
    if not receipts:
        return
    units = plan["compiler_dag"]["units"]
    selected = {key: units[key] for key in receipts if key in units}
    check_publisher("check-compiler-results", dict(units=selected, receipts=receipts), profile)


@lru_cache(maxsize=2)
def ready_publisher(profile):
    profile = profile.resolve(strict=True)
    env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
               MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile / "mise.toml"))
    path = subprocess.check_output(
        ["mise", "-q", "-C", str(profile), "exec", "http:trureturing-compiler-cache",
         "--", "/usr/bin/which", "trureturing-compiler-publication"], text=True, env=env).strip()
    if not Path(path).is_absolute():
        raise ValueError("invalid compiler batch publisher")
    return path


class ReadyUnits:
    """Track assignments and project receipts for the pinned scheduler."""

    def __init__(self, units, keys, receipts):
        self.units = units
        self.receipts = dict(receipts)
        self.waiting = set(keys) - self.receipts.keys()
        self.graph = {key: {"rank": units[key]["rank"], "deps": units[key]["deps"]} for key in keys}

    def batches(self, profile, mode, lanes, unit_size, shard_size, slots, limit):
        request = dict(units=self.graph, waiting=sorted(self.waiting), received=sorted(self.receipts),
                       lanes=lanes, mode=mode, unit_size=unit_size, shard_size=shard_size, slots=slots, limit=limit)
        return self.query(profile, "ready-compiler-batches", request)

    @staticmethod
    def query(profile, command, request):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "ready.json"
            path.write_text(json.dumps(request, separators=(",", ":")))
            return json.loads(subprocess.check_output([ready_publisher(profile), command, str(path)]))

    def receipt_groups(self, profile, groups, plan):
        if not groups:
            return []
        units = {k: {"deps": u["deps"], "members": u.get("members")} for k, u in self.units.items()}
        request = dict(units=units, received=sorted(self.receipts))
        scopes = self.query(profile, "compiler-receipt-scopes", dict(request, groups=groups))
        if not isinstance(scopes, list) or len(scopes) != len(groups):
            raise ValueError("incomplete compiler receipt scopes")
        projected = []
        for keys in scopes:
            if not valid_ids(keys, lambda k: isinstance(k, str) and k in self.receipts):
                raise ValueError("invalid compiler receipt scope")
            projected.append({key: self.receipts[key] for key in keys})
        return projected
