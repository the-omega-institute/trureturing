"""Exercise explicit module ownership, producer isolation, and cache fallback."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import overlay_cache as cache


class OverlayCacheTests(unittest.TestCase):
    def test_only_selected_owners_get_their_own_backend(self):
        with tempfile.TemporaryDirectory() as temporary:
            host = Path(temporary)
            package = host / ".lake/packages/omegamath"
            with patch.multiple(cache, ROOT=host, UPSTREAM=package):
                lib = Path(".lake/build/omega-strict/lib/lean")
                libraries = {"": host / lib, "OmegaInit": package / lib}
                sources = {"D5.A": host / "D5/A.lean", "OmegaInit.Core": package / "strict/OmegaInit/Core.lean",
                           "OmegaChecks.InitCompiler": package / "src/OmegaChecks/InitCompiler.lean"}
                inventory = cache.inventory("strict", libraries, sources)
                self.assertEqual(set(inventory[host]), {"D5.A"})
                self.assertEqual(set(inventory[package]), {"OmegaInit.Core"})
                self.assertEqual(inventory[package]["OmegaInit.Core"].build, Path("omega-strict"))
                with self.assertRaises(ValueError):
                    cache.inventory("reference", libraries, sources)

    def test_reference_shards_restore_into_the_pinned_comparison_workspace(self):
        with tempfile.TemporaryDirectory() as temporary:
            host = Path(temporary)
            package = host / ".lake/packages/omegamath"
            reference = package / "checks/mathlib"
            libraries = {"": host / ".lake/build/omega-reference/lib/lean",
                         "OmegaInit": reference / ".lake/build/lib/lean",
                         "OmegaMathlib": reference / ".lake/build/lib/lean"}
            sources = {"OmegaInit.Core": package / "src/OmegaInit/Core.lean",
                       "OmegaMathlib.N": reference / "src/OmegaMathlib/N.lean"}
            with patch.multiple(cache, ROOT=host, UPSTREAM=package):
                owners = cache.inventory("reference", libraries, sources)
                self.assertEqual(set(owners), {reference})
                for name, mod in owners[reference].items():
                    self.assertEqual(mod.build, Path("."))
                    self.assertEqual((reference / mod.source).resolve(), sources[name].resolve())
                indexes = host / "overlay-indexes"
                indexes.mkdir()
                with patch.object(cache, "compiler_environment", return_value=[]), \
                     patch.object(cache, "partition_path", return_value="standalone"):
                    storage = cache.OverlayCache(host)
                descriptor = {"sha256": "a" * 64, "members": list(sources)}
                (indexes / "001-compiler-index.json").write_text(json.dumps({
                    "environment": storage.environment, "shards": [
                        {"backend": "reference", "owner": "omegamath", "descriptor": descriptor}]}))
                with patch.object(cache, "transfer", return_value=True), \
                     patch.object(cache, "restore_shard", return_value=set(sources)) as restore:
                    storage.restore("reference", owners)
                self.assertEqual(restore.call_args.args[4], reference / ".lake/build")
                self.assertEqual(restore.call_args.kwargs["lake_seeds"], set(sources))

    def test_restore_only_downloads_requested_current_modules_on_matching_backend(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            indexes = directory / "overlay-indexes"
            indexes.mkdir()
            shard = {"backend": "strict", "owner": "host",
                     "descriptor": {"sha256": "1" * 64, "members": ["D5.A", "D5.Retired"]}}
            with patch.object(cache, "compiler_environment", return_value=[]), \
                 patch.object(cache, "partition_path", return_value="mathlib/linux-arm64"), \
                 patch.object(cache, "ROOT", directory):
                reader = cache.OverlayCache(directory)
                for order, env, record in [(0, [[], "other"], shard), (1, reader.environment, dict(shard, backend="reference")),
                                           (2, reader.environment, shard), (3, reader.environment, shard)]:
                    (indexes / f"{order:06d}-compiler-index.json").write_text(json.dumps({
                        "environment": env, "shards": [record]}))
                current = {"D5.A": object()}
                with patch.object(cache, "transfer", return_value=True) as get, \
                     patch.object(cache, "restore_shard", return_value={"D5.A"}) as install:
                    reader.restore("strict", {directory: current})
                self.assertEqual(get.call_count, 1)
                self.assertEqual(install.call_args.args[2:4], ({"D5.A"}, current))
                self.assertEqual(install.call_args.kwargs["lake_seeds"], {"D5.A"})

    def test_pull_request_never_packs_a_shard(self):
        with patch.dict(cache.os.environ, {"OMEGA_OVERLAY_CACHE": "/runner/cache", "GITHUB_EVENT_NAME": "pull_request",
                                          "GITHUB_REF": "refs/pull/1/merge"}, clear=True), \
             patch.object(cache, "OverlayCache") as storage:
            cache.use_cache("publish", "strict", {}, {})
        storage.assert_not_called()


if __name__ == "__main__":
    unittest.main()
