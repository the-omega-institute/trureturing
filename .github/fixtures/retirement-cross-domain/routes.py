"""The distinct business routes and their published predecessor evidence."""
REPO = "the-omega-institute/trureturing"
OLD = "70d84fe7a5208d69c420b19342e015a786537e42"
LOCK = "Meta/tools-release.json"
BLUEPRINT = "Blueprint/D5/S3/Arith/Additive/HooshmandQuestion332"
GOLD = "5fd4ab23226672ffa0c94d960aed3959ab5963074348f258777536fa4882aeff"
ROOTS = (
    "D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena",
    "D5.S3.ConceptDynamics.InformationEscape.Arena",
)
SCRIBE_TAG = "scribe-resources-42cf1fc17d0d276956bb9507e36e706351e84af4ca3aa04b181cac84873c2ed9"
SCRIBE_ASSET = {
    "id": 608199071,
    "name": "scribe-resources.zip",
    "size": 11677929,
    "digest": "sha256:368af4cbf7b89196ea78b510711f40a289fd0066ec6f67f79c14338845714861",
    "browser_download_url": f"https://github.com/{REPO}/releases/download/{SCRIBE_TAG}/scribe-resources.zip",
}
TRUTH_TAG = "truth-release-c83b8fc4631bb15a2e19f19b32d99837815b8ab4a8904f488de1591472b0f44b"
REQUIREMENTS = (
    "1. Active callers",
    "2. Per-caller delivery",
    "3. Pristine checkout",
    "4. Reversibility",
)

# Each tuple contains real caller, owning proof, pin/rollback reference, and outstanding evidence.
ROUTES = {
    "generation-parent-run": (
        "ci-lean-generation-compile.yml build, before the plan download and before checkpoint writes",
        "Chrono CI #196, trureturing #41449",
        "Meta/compiler-active-publisher/mise.toml",
        "child job 146860724286 steps 2 and 34, parent run 47880040704/1",
        "Exercise both observations and a working single-component rollback on the retired candidate.",
    ),
    "generation-source-dependencies": (
        "ci-lean-generation-compile.yml source-tools installation and mathlib dependencies",
        "Public dependency-cache component from the selected source profile",
        "Meta/publication-dependency-cache/mise.toml",
        "trureturing #41430 and parent worker job 146860724286",
        "Replay a cache hit, misses and withdrawal on the actual compiler source.",
    ),
    "generation-unit-worker": (
        "lean-cache-shards compiler-assigned to compiler-units",
        "Lean compiler worker, trureturing-harness-lean #268",
        "worker release pin selected by the generation job",
        "trureturing #41437 and parent worker job 146860724286",
        "Build the genuine assigned unit and observe its published result on the retired source.",
    ),
    "compiler-parent-admission": (
        "ci-lean-generation-compile.yml build producer selection and local build fallback",
        "Lean compiler-cache #266 payload and independently released worker selection",
        "Meta/compiler-producer/mise.toml and Meta/compiler-worker-selection/mise.toml",
        "trureturing #41429, real parent run 47880040704 and child 47885309431",
        "Run both source modes, withdraw the payload and selector separately, then restore each on the selected tree.",
    ),
    "required-comparison-result": (
        "ci-current.yml required comparison result after FILEMAP selection",
        "Chrono CI #195 checks the required job outcome",
        "Meta/ci-selected-jobs/mise.toml",
        "trureturing #41425 and the two original required job logs",
        "Verify the protected workflow, the selected policy and the independent pin withdrawal on the selected tree.",
    ),
    "pr-watch-compatibility": (
        "make pr-watch PR_WATCH_EVENTS=legacy", "Chrono PR #173 and release v0.1.30-alpha.283",
        "Meta/pr-watch/mise.toml and Meta/pr-watch/source/mise.toml",
        "trureturing #40794 and #40804, including real failed and corrected required checks",
        "Run the selected Make caller on the retired commit, reject a different head and withdraw one release pin.",
    ),
    "lean-scoped": (
        "make lean / lean-report-prepare / lean-report-scoped",
        "Lean #185/#186 and released Inspector workspace",
        "Meta/lean-build-workspace/mise.toml Meta/report-prepare-workspace/mise.toml Meta/scoped-report-workspace/mise.toml",
        "47367705587 (bounded cold objects, warm reuse, invalid registration, individual workspace/preparer rollback)",
        "Run scoped Make entries on both ARM platforms and capture .olean and report bytes.",
    ),
    "lean-protected": (
        ".github/workflows/ci-lean-release-compile.yml#common/support and its protected publication callers",
        "Lean #166 cache-key reader; see also Lean #201, #204, #206 and #207 for distinct report/writer functions",
        "Meta/compile-layer-cache-keys/mise.toml",
        "#36447 tracked inventory and 47498903543; the key reader does not implement support or the protected writer",
        "Protected common/support, generation/writer, checkpoint restore/save and ordinary release pipeline evidence.",
    ),
    "scribe-emit": (
        "make emit with the fixed nonempty Blueprint PATHS fixture, including nested Lean report and C# renderer",
        "Scribe #20, #84, #88, production C# per-file byte comparison",
        "Meta/scribe-emit/mise.toml; isolated prior version in retired-nonempty-emit/host-dev/candidate.json",
        "47397727467 (historical positive), 47409798421 and 47424316508 (failures), #36447 comment 7421965088",
        "Same checked-in fixed source and per-file regenerated bytes, report and isolated rollback.",
    ),
    "scribe-fetch": (
        "make scribe-release-fetch",
        "Scribe #41 and Chrono Distribution, resource ZIP validation",
        "Meta/scribe-fetch/mise.toml; prior source at 11e9b58b8a818d88b61bf8cb0230de8604e08598",
        "47398054050 (public ZIP fetch, cached reuse, invalid digest, single rollback)",
        "Cold fetch and warm reuse with identical public asset bytes, invalid input and rollback.",
    ),
    "scribe-release": (
        "make scribe-release, make scribe-release-publish, ci-publication-verify.yml#scribe, scribe-release-publish.yml",
        "Scribe C# packer; independently released Scribe publisher and Chrono Host Release",
        "Meta/scribe-publish/mise.toml, host root Scribe profile, workflow source references",
        "47407398852 (earlier retired resource pack); see scribe-publisher and #36448 published delivery entries",
        "Local package and ordinary protected publish/fetch receipt. Historical public asset writes are outside the replay.",
    ),
    "scribe-fork": (
        "Public lean-fork-contribute check in skills/lean-fork-contribute/SKILL.md",
        "Lean #222 scope command and Scribe #91 terminal audit with the frozen reader from Scribe #92",
        "fork-scope-v0.1.0-alpha.3.pr.222 and scribe-fork-audit-v0.1.0-alpha.2.pr.91",
        "47539585194 (Linux and macOS ARM64, fixed #40436 and ordinary #40440)",
        "Historical, candidate, restored and aggregate-free commands produced the same report per host. Withdrawing either component refused the input.",
    ),
    "truth-offline": (
        ".github/workflows/truth-offline-verify.yml#verify",
        "Scribe #90 assembler comparison, Scribe 0c150ba4 verifier and 80dd9332 exporter, historical OCI attestation",
        "Workflow action SHAs; old action pin refused on rollback; historical assembly asset and frozen source",
        "47503959218 and 47504881521 (historical verification on fixed and dev workflow landings)",
        "Candidate verify job reaches historical signatures, exporter byte compare and eight assembly files plus DAG.",
    ),
    "truth-publication": (
        ".github/workflows/truth-release-publish.yml#pin/producer, build/generate, publish and verify",
        "Scribe Truth exporter and published Truth issuer; tools producer cb8eea76 for #40258/#40273 this dependency only",
        "Workflow action SHA, producer source and source workspace; prior selector picks the same tools source when the lock exists",
        "47164821304 (natural historical publish); #36448 comment 7435660616",
        "Actual production generate path with no pre-existing release shortcut, protected publication and exact-tree evidence.",
    ),
    "cache-fetch": (
        "make lean-cache-from-github-without-mathlib",
        "Lean compiler-cache #83 and Chrono compiler restore; #38998 host adoption",
        ".config/mise/conf.d/trureturing-compiler-cache.toml",
        "#36447 cache consumer inventory; older module restore in trureturing-tools#124",
        "Real published artifact, exact restore, bytes and bad producer/input refusal on candidate.",
    ),
    "cache-native": (
        ".github/workflows/lean-analysis-fixtures.yml#analysis-fixtures/keys and native actions/cache restores",
        "Lean #166 dependency-cache and Chrono Cache; output scope only",
        "Meta/analysis-cache-keys/mise.toml",
        "analysis-fixture-cache-keys and 47505906151 (latter publication verify scope, not this job)",
        "Real exact and fallback Actions hit, cold miss and coherent content refusal through existing callers.",
    ),
    "cache-publication": (
        ".github/workflows/ci-publication-verify.yml#cache/cache-shards and .github/actions/lean-publication-plan/action.yml",
        "Lean #166 and #206 plus Chrono Cache; keys, reports, writer and restore are distinct",
        "Meta/publication-dependency-cache/mise.toml; each workflow/action source pin",
        "47505906151 (seven outputs and Actions lookup); #36447 common support and backfill entries",
        "Full normal verification and protected producer including bootstrapping, not just key comparison.",
    ),
}
