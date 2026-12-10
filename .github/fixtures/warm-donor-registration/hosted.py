"""Exercise the historical and independently installed warm donor."""
import json
from registration_host_controls import exercise
from warm import retired, run_donor


def historical(root, output, env, selection):
    result = run_donor(["bash", selection["pattern"]], output, env | {"TRURETURING_MAINTENANCE_LOG_DIR": str(output / "maintenance")})
    (output / "historical-warm.json").write_text(json.dumps(result) + "\n")


exercise("warm-donor-registration-evidence", historical, retired)
