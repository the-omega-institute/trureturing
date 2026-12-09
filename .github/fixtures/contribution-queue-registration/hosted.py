"""Compare the bundled contribution queue and the published Make caller on the recorded GitHub responses."""
import platform
import sys

from cold_contribution_queue import FAKE, RUNNERS, measure, normalized, platform_history, qualify_checkout
from registration_host_controls import exercise


def historical(root, out, env, selection):
    runner = RUNNERS[platform.system(), platform.machine()]
    cases, expected, _ = platform_history(runner)
    script = root / selection["pattern"]

    def old_queue(focused):
        command = [sys.executable, "-B", script]
        return command + ["--pr", str(focused)] if focused else command

    rows = measure(old_queue, cases, out / "historical-queue.json", fake_source=FAKE, normalize=normalized)
    assert rows == expected


def retired(root, out, selection):
    qualify_checkout(root, out, selection["queue"])


exercise("queue-registration-evidence", historical, retired)
