SHELL := /bin/bash
.DEFAULT_GOAL := help

BASE ?= origin/dev
AUTO_MERGE ?= 1
DRAFT ?= 0
ALLOW_LOW_DISK ?= 0
WORKTREE_DEST = $(if $(DEST),$(DEST),../trureturing-$(NAME))
REGENERATE_REPORT_ARTIFACTS ?= 0
REFRESH_STALE ?= 0
export FULL_BUILD ?= 0
export LEAN_SKIP_LOCK ?= 0
# .NET processes started from these targets create no diagnostic pipes or sockets.
export DOTNET_EnableDiagnostics ?= 0
# All tool-backed targets share one verified installation per make invocation.
TOOLS_TARGETS := test lean-cache-ensure lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib warm-donor lean lean-report-scoped lean-report-prepare lean-cache-prepare build emit filemap-conform scribe-release scribe-release-publish scribe-release-fetch deposit deposit-uncovered frozen-refresh worktree worktree-clean worktree-remove worktree-pending worktree-checkpoint worktree-publish worktree-finalize worktree-return worktree-stale pr-watch gate gate-plan ci-unit compiled-judge-test
.PHONY: scribe-release-verify-publish filemap help install-tools require-full-build pr pr-open $(TOOLS_TARGETS)
WORKTREE_PROTOCOL_TARGETS := worktree-checkpoint worktree-publish worktree-finalize worktree-return worktree-stale
current_admission := $(wildcard Meta/current-admission/mise.toml)
standalone_test := $(if $(wildcard Meta/tools-release.json),,$(current_admission))
scoped_prepare_workspace := $(if $(wildcard Meta/tools-release.json),,$(and $(strip $(LEAN_TARGETS)),$(wildcard Meta/report-prepare-workspace/mise.toml),$(wildcard Meta/report-prepare/mise.toml)))
report_workspace := $(if $(strip $(STRATALINT_REPORT_FACT_SELECTION))$(wildcard Meta/tools-release.json),,$(wildcard Meta/scoped-report-workspace/mise.toml))
$(filter-out $(if $(standalone_test),test) $(if $(scoped_prepare_workspace),lean-report-prepare) $(if $(report_workspace),lean-report-scoped) emit ci-unit warm-donor gate filemap-conform gate-plan lean-cache-ensure lean-cache-from-github-without-mathlib pr-watch worktree worktree-clean worktree-remove worktree-pending $(WORKTREE_PROTOCOL_TARGETS) scribe-release scribe-release-publish scribe-release-fetch,$(TOOLS_TARGETS)): | install-tools
# These local commands invoke the Reg manifest judge or the Lean module inventory.
TRURETURING_REG_CONFIG_DIR ?= .config/mise/conf.d
ifeq ($(origin TRURETURING_REG_CONFIG_DIR),command line)
reg_empty :=
reg_space := $(reg_empty) $(reg_empty)
MAKEOVERRIDES += TRURETURING_REG_CONFIG_DIR=$(subst $(reg_space),\$(reg_space),$(TRURETURING_REG_CONFIG_DIR))
endif
ifeq ($(filter /%,$(firstword $(TRURETURING_REG_CONFIG_DIR))),)
override TRURETURING_REG_CONFIG_DIR := $(CURDIR)/$(TRURETURING_REG_CONFIG_DIR)
endif
export TRURETURING_REG_CONFIG_DIR
REG_INTERFACE_MISE = MISE_OVERRIDE_CONFIG_FILENAMES=reg-interface.toml MISE_CEILING_PATHS="$(TRURETURING_REG_CONFIG_DIR)/.." mise -C "$(TRURETURING_REG_CONFIG_DIR)"
REG_TARGETS := test lean-cache-to-github-without-mathlib $(if $(filter bundle,$(LEAN_COMPILER_CACHE)),lean-cache-from-github-without-mathlib) lean lean-report-scoped lean-report-prepare lean-cache-prepare deposit deposit-uncovered frozen-refresh gate ci-unit compiled-judge-test
$(REG_TARGETS): | install-reg-interface
$(REG_TARGETS) lean-cache-ensure: export TRURETURING_INTERFACE_INVENTORY ?= $(shell $(REG_INTERFACE_MISE) which trureturing-interface-inventory --tool http:trureturing-interface-inventory 2>/dev/null)
$(REG_TARGETS) lean-cache-ensure: export TRURETURING_REG_MANIFEST ?= $(shell $(REG_INTERFACE_MISE) which trureturing-reg-manifest --tool http:trureturing-interface-inventory 2>/dev/null)
# An unconfirmed full-cache request must fail before the release installer can run.
ifeq ($(origin FULL_BUILD):$(FULL_BUILD),command line:1)
$(filter lean-cache-ensure,$(TOOLS_TARGETS)): | install-tools install-reg-interface
endif

.PHONY: research-readouts
research-readouts: export READOUT_ISSUES := $(value ISSUES)
research-readouts: export READOUT_AS_OF := $(value AS_OF)
research-readouts:
	@mise exec http:trureturing-research-readouts -- trureturing-research-readouts --as-of "$$READOUT_AS_OF"

verify-omegamath-release:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/omegamath-verifier exec http:trureturing-omega-release http:chrono-distribution -- /usr/bin/env -C "$(CURDIR)" trureturing-omega-release
.PHONY: verify-omegamath-release

ifneq ($(wildcard Meta/inspector-manifests/mise.toml),)
ifeq ($(wildcard Meta/tools-release.json),)
test gate: | install-inspector-manifests
.PHONY: install-inspector-manifests
install-inspector-manifests:
	@MISE_CEILING_PATHS="$(CURDIR)/Meta" mise -C Meta/inspector-manifests install http:trureturing-compiled-judge-runtime
endif
endif

.PHONY: install-reg-interface
install-reg-interface:
	@$(REG_INTERFACE_MISE) install http:trureturing-interface-inventory

ifneq ($(filter install-tools $(REG_TARGETS),$(MAKECMDGOALS)),)
install-tools: | install-reg-interface
endif

install-tools:
	@python3 -I -B .github/scripts/install-tools.py
ifneq ($(shell command -v mise 2>/dev/null),)
ifneq ($(filter Darwin-arm64 Linux-x86_64,$(shell uname -s)-$(shell uname -m)),)
	@mise exec http:chrono-distribution -- chrono-distribution install-http --host-root . --pin .config/mise/conf.d/chrono-pr.toml --repository chrono-harness/chrono-harness-pr --program chrono-pr --reserved tools
endif
endif

# A recursive dry run can print the planned sub-make before tools are installed.
ifeq ($(wildcard tools/Makefile),)
ifneq ($(findstring n,$(filter-out -% %=%,$(firstword $(MAKEFLAGS)))),)
show_tool_make := echo
endif
endif

require-full-build:
	@test "$(FULL_BUILD)" = 1 || { echo 'full build requires explicit FULL_BUILD=1; use scoped targets instead' >&2; exit 2; }

help:
	@printf '%s\n' 'make frozen-refresh  Remeasure declaration dependencies for existing frozen modules with matching statement pins' 'make install-tools  Install the pinned tools release before invoking tools directly' 'make pr HEAD=branch MESSAGE=file [AUTO_MERGE=0] [DRAFT=1]  Open a PR and wait for checks; this is no merge certificate; after MERGED and first dev push verification continue in the same worktree from fresh dev per CLAUDE.md 6.1; use worktree-stale when finished; auto-merge defaults on; drafts return without watching CI' 'make pr-open HEAD=branch MESSAGE=file  Same options as make pr' 'make pr-watch PR=number HEAD_SHA=sha  Wait for required CI on the exact commit; this is no merge certificate' 'make lean-cache-ensure FULL_BUILD=1 [RESTORE_DEPENDENCIES=1]  Prepare the cache for a full build' 'make lean LEAN_TARGETS="..." | make lean FULL_BUILD=1 [LEAN_SKIP_LOCK=1]  Build Lean; set LEAN_SKIP_LOCK=1 to skip the shared build lock' 'make test [BASE=origin/dev]  Check current using affected Lean inputs' 'make worktree KIND=x NAME=y [BASE=origin/dev] [DEST=DIR] [ALLOW_LOW_DISK=1]  Reuse compatible clean trees; notify background maintenance without waiting for cleanup' 'make gate [BASE=origin/dev] [PURPOSE=pull-request|push]  Run all applicable shared CI checks' 'make gate-plan [BASE=origin/dev] [PURPOSE=pull-request|push]  Show identities and applicable checks without execution' 'make ci-unit UNIT=id  Run one declared CI unit with its canonical preparation and evidence' 'make lean-report-scoped LEAN_TARGETS="D5.Module [Reg.Module ...]"  Inspect prebuilt targets, named utility inputs and imports' 'make lean-cache-prepare FULL_BUILD=1  Prepare compiler artifacts and module reports for the Actions cache' 'make lean-report-prepare LEAN_TARGETS="..." | make lean-report-prepare FULL_BUILD=1  Build the report tools and inputs' 'make emit [BASE=origin/dev] [PATHS=FILE]  Emit from selected scoped Lean inputs' 'make filemap  Render FILEMAP on demand from Meta/FILEMAP.toml' 'make filemap-conform [FILEMAP_SCOPE=path | FILEMAP_PRODUCER=name]  Build and run standalone conformance' 'make scribe-release  Rebuild and verify local Scribe release assets' 'make scribe-release-publish TARGET=COMMIT [PREFIX=scribe-resources]  Publish or verify the exact Scribe resource release' 'make scribe-release-fetch DIGEST=HEX64 [PREFIX=scribe-resources]  Fetch and verify the exact Scribe resource pack' 'make worktree-historical COMMIT=OID DEST=DIR  Check out a fixed local commit in a new detached worktree' 'make worktree-pending  Show the current-agent advisory pending view' \
		'make worktree-checkpoint MESSAGE=FILE  Commit the ordinary whole working snapshot' 'make worktree-publish HEAD=BRANCH [COMMIT=HEAD]  Non-force publication with fresh remote ancestry confirmation' 'make worktree-finalize HEAD=BRANCH WRITERS_JOINED=1  Publish after host joins this task writers' 'make worktree-stale [WORKTREE_PATH=DIR]  Mark the current branch stale' 'make worktree-return [WORKTREE_PATH=DIR]  Same native stale marker' 'make worktree-remove NAMES="DIR [DIR ...]" [FORCE=1]  Remove named worktrees after checking leases and preserving source'

ifneq ($(current_admission),)
ifeq ($(wildcard Meta/tools-release.json),)
test gate: resolve_program_workspace = program_workspace=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/local-gate exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime);
test gate: bind_program_workspace = TRURETURING_PROGRAM_WORKSPACE="$$program_workspace"
ifneq ($(wildcard Meta/scoped-report-workspace/mise.toml),)
test gate: resolve_report_workspace = report_workspace=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime);
test gate: bind_report_workspace = TRURETURING_ADMISSION_REPORT_WORKSPACE="$$report_workspace"
endif
ifneq ($(wildcard Meta/scribe-content/mise.toml),)
test gate: resolve_scribe_content = scribe_content=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/scribe-content exec http:trureturing-scribe-content -- /usr/bin/which trureturing-scribe);
test gate: bind_scribe_content = TRURETURING_SCRIBE_CONTENT="$$scribe_content"
endif
test: resolve_delta_projects = $(resolve_report_workspace) $(resolve_scribe_content)
test: source_admission = $(bind_report_workspace) $(bind_scribe_content)
gate: resolve_delta_projects = runtime=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C "$(CURDIR)" exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime); $(resolve_report_workspace) $(resolve_scribe_content)
gate: source_admission = TRURETURING_SOURCE_ADMISSION="$$admission" TRURETURING_DELTA_ADMISSION="$$admission" TRURETURING_DELTA_SCRIBE_PROJECTION="$$scribe" TRURETURING_ENGINEERING_PROJECT_FILES="$${runtime%/*}/engineering-project-files.txt" $(bind_report_workspace) $(bind_scribe_content)
endif
test gate: admission_runner = MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/current-admission exec http:trureturing-admission -- /bin/sh -ec 'admission=$$(mise -q which trureturing-admission --tool http:trureturing-admission); cd "$$1"; shift; scribe=$$(mise -q -C Meta/local-gate exec http:trureturing-scribe-lean-inputs -- sh -c "command -v trureturing-scribe"); $(resolve_delta_projects) $(resolve_program_workspace) exec env $(bind_program_workspace) $(source_admission) TRURETURING_ADMISSION="$$admission" TRURETURING_SCRIBE_PROJECTION="$$scribe" "$$@"' sh "$(CURDIR)" env
endif
test:
ifeq ($(standalone_test),)
	@$(show_tool_make) $(MAKE) -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj
endif
	@set -e; work="$$(mktemp -d)"; trap 'rm -rf "$$work"' EXIT; paths="$$work/paths"; \
		base="$$(git rev-parse --verify --end-of-options "$$CHECK_BASE^{commit}")"; \
		historical_pin="$$(git ls-tree --name-only "$$base" -- Meta/tools-release.json)"; if test -n "$$historical_pin"; then python3 .github/scripts/install-tools.py --cache-revision "$$base"; fi; \
		MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-ci-paths exec http:chrono-ci -- /usr/bin/env -C "$(CURDIR)" chrono-ci worktree-paths "$$base" "$$paths"; \
		MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/ci-unit-definition exec http:trureturing-scribe-lean-inputs -- /usr/bin/env -C "$(CURDIR)" trureturing-scribe lean-inputs --affected --paths-from "$$paths" --base "$$base" > "$$work/plan.json"; \
		$(admission_runner) MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate exec http:trureturing-ci-check http:trureturing-scribe-lean-inputs -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check read-lean-plan "$$paths" --base "$$base" --read-plan "$$work/plan.json"

test: export CHECK_BASE := $(value BASE)

lean-cache-ensure: require-full-build
	@/bin/bash tools/scripts/worktree/lean-cache-ensure.sh
ifneq ($(origin FULL_BUILD),command line)
lean-cache-ensure: override FULL_BUILD := 0
endif
lean-cache-ensure: export LEAN_CACHE_RESTORE_DEPENDENCIES := $(if $(filter command line,$(origin RESTORE_DEPENDENCIES)),$(value RESTORE_DEPENDENCIES),0)

# Optional integration verification is explicit and validated by the producer.
lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib: export LEAN_CACHE_MODE ?= production
lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib: export LEAN_CACHE_SOURCE_REF ?=
lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib: export LEAN_CACHE_SOURCE_COMMIT ?=
lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib: export LEAN_CACHE_REPOSITORY ?= .
lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib: export LEAN_CACHE_TAG ?=
lean-cache-to-github-without-mathlib: export LEAN_CACHE_PUBLISH_ONLY ?= 0
lean-cache-from-github-without-mathlib: export LEAN_CACHE_APPROVED_TAG ?=
lean-cache-from-github-without-mathlib: export LEAN_CACHE_APPROVED_PRODUCER ?=
lean-cache-to-github-without-mathlib: export LEAN_CACHE_INDEXED ?= 0
lean-cache-from-github-without-mathlib: export LEAN_CACHE_INDEXED ?= $(if $(filter production,$(LEAN_CACHE_MODE)),1,0)
lean-cache-from-github-without-mathlib: export LEAN_CACHE_TARGETS ?=
lean-cache-from-github-without-mathlib: export LEAN_CACHE_LOCAL_ASSETS ?=

lean-cache-to-github-without-mathlib: $(if $(filter 1,$(LEAN_CACHE_PUBLISH_ONLY)),,require-full-build)
	@if [[ "$$LEAN_CACHE_MODE" == verification && "$$LEAN_CACHE_PUBLISH_ONLY" == 1 && "$$LEAN_CACHE_INDEXED" == 1 && "$$LEAN_CACHE_PUBLISHER" != bundle ]]; then \
	  MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 \
	    exec mise -C Meta/verification-indexed-writer exec http:trureturing-compiler-cache -- /usr/bin/env -C "$(CURDIR)" \
	      trureturing-compiler-publication publish-verified-indexed "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"; \
	fi; \
	exec /bin/bash tools/scripts/worktree/lean-cache-publish.sh publish --repository "$$LEAN_CACHE_REPOSITORY" --mode "$$LEAN_CACHE_MODE" --source-ref "$$LEAN_CACHE_SOURCE_REF" --source-commit "$$LEAN_CACHE_SOURCE_COMMIT" $(if $(filter 1,$(LEAN_CACHE_PUBLISH_ONLY)),--no-build) $(if $(filter 1,$(LEAN_CACHE_INDEXED)),--indexed)

ifeq ($(LEAN_COMPILER_CACHE),bundle)
lean-cache-from-github-without-mathlib: | install-tools
lean_cache_fetch = env -u TRURETURING_COMPILER_CACHE_COMPONENT /bin/bash tools/scripts/worktree/lean-cache-publish.sh fetch
else
lean_cache_fetch = MISE_ACTIVATE_AGGRESSIVE=1 mise exec http:trureturing-compiler-cache http:chrono-compiler-restore-cache http:trureturing-lean-report -- trureturing-lean-cache-fetch
endif

lean-cache-from-github-without-mathlib:
	@args=(); \
	if [[ -n "$$LEAN_CACHE_APPROVED_TAG" ]]; then args+=(--approved-tag "$$LEAN_CACHE_APPROVED_TAG"); fi; \
	if [[ -n "$$LEAN_CACHE_APPROVED_PRODUCER" ]]; then args+=(--approved-producer "$$LEAN_CACHE_APPROVED_PRODUCER"); fi; \
	if [[ -n "$$LEAN_CACHE_LOCAL_ASSETS" ]]; then args+=(--local-assets "$$LEAN_CACHE_LOCAL_ASSETS"); fi; \
	if [[ "$$LEAN_CACHE_INDEXED" == 1 ]]; then args+=(--indexed); fi; \
	read -ra targets <<< "$$LEAN_CACHE_TARGETS"; for target in "$${targets[@]}"; do args+=(--target "$$target"); done; \
	$(lean_cache_fetch) --repository "$$LEAN_CACHE_REPOSITORY" --mode "$$LEAN_CACHE_MODE" --source-ref "$$LEAN_CACHE_SOURCE_REF" --source-commit "$$LEAN_CACHE_SOURCE_COMMIT" --tag "$$LEAN_CACHE_TAG" $(if $(filter 1,$(REFRESH_STALE)),--refresh-stale) "$${args[@]}"

warm-donor: require-full-build
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/warm-donor exec http:trureturing-lean-warm-donor -- /usr/bin/env -C "$(CURDIR)" trureturing-lean-warm-donor --repository "$(CURDIR)"

lean: $(if $(strip $(LEAN_TARGETS)),,require-full-build)
	@/bin/bash tools/scripts/worktree/lean-cache-run.sh --build $(LEAN_TARGETS)

ifneq ($(wildcard Meta/lean-report-slot/mise.toml),)
lean-report-scoped: slot_runner := mise -C Meta/lean-report-slot exec http:trureturing-lean-slot -- /usr/bin/env -C "$(CURDIR)" trureturing-lean-slot run
endif
lean-report-scoped: export SCOPED_LEAN_TARGETS := $(value LEAN_TARGETS)
lean-report-scoped:
ifneq ($(strip $(STRATALINT_REPORT_FACT_SELECTION)),)
	@tools/scripts/report/lean-report-scoped.sh --targets "$$SCOPED_LEAN_TARGETS"
else ifneq ($(report_workspace),)
	@set -e; workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  mise exec http:trureturing-lean-report -- "$$workspace" --host-root "$(CURDIR)" report "$$SCOPED_LEAN_TARGETS"
else
	@mise exec http:trureturing-lean-report -- $(slot_runner) tools/scripts/report/report-supervisor.sh --role lean-producer --lean-slot -- \
		trureturing-lean-report produce --repository . --targets "$$SCOPED_LEAN_TARGETS" \
		--report "$${LEAN_REPORT:-.lake/build/stratalint/scoped-lean-report.json}" \
		$${STRATALINT_LEAN_REPORT_LOG_DIR:+--log-dir "$$STRATALINT_LEAN_REPORT_LOG_DIR"}
endif

ifneq ($(strip $(LEAN_TARGETS)),)
lean-report-prepare: prepare_runner := mise exec http:trureturing-scoped-report --
lean-report-prepare: export STRATALINT_LEAN_SCOPE_SELECTOR := trureturing-scoped-report
endif
lean-report-prepare: export SCOPED_PREPARE_ROOTS := $(value LEAN_TARGETS)
lean-report-prepare: $(if $(strip $(LEAN_TARGETS)),,require-full-build)
ifneq ($(scoped_prepare_workspace),)
	@set -e; workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/report-prepare-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  $(prepare_runner) "$$workspace" --host-root "$(CURDIR)" prepare "$$SCOPED_PREPARE_ROOTS"
else
	@$(prepare_runner) python3 -B tools/lean-inspector/build_inputs.py prepare --targets "$(LEAN_TARGETS)"
endif

lean-cache-prepare: require-full-build
	@python3 -B tools/lean-inspector/build_inputs.py prepare-cache $(if $(filter 1,$(REGENERATE_REPORT_ARTIFACTS)),--regenerate,)

build: lean

emit:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-emit exec http:trureturing-scribe -- trureturing-scribe emit

emit: export BASE ?= origin/dev
emit: export PATHS ?=

PREFIX ?= scribe-resources
DIGEST ?=

filemap:
	@mise exec http:trureturing-scribe-filemap -- trureturing-scribe filemap

filemap-conform: export QUERY_PRODUCER := $(value FILEMAP_PRODUCER)
filemap-conform: export QUERY_SCOPE := $(value FILEMAP_SCOPE)
ifneq ($(value FILEMAP_PRODUCER),)
filemap-conform:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/filemap-producer exec http:trureturing-ci-check -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check filemap-conform $(if $(value FILEMAP_SCOPE),--scope "$$QUERY_SCOPE") --producer-write-set "$$QUERY_PRODUCER"
else
filemap-conform: | $(if $(wildcard Meta/tools-release.json),install-tools)
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/filemap-producer exec http:trureturing-ci-check http:chrono-ci http:trureturing-scribe-filemap -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check filemap-conform $(if $(value FILEMAP_SCOPE),--scope "$$QUERY_SCOPE")
endif

scribe-release:
	@mise exec http:trureturing-scribe -- trureturing-scribe release

scribe-release-publish: scribe_target = --target "$$TARGET"
scribe-release-verify-publish: scribe_target = --verification-branch "$$VERIFY_BRANCH"
scribe-release-publish scribe-release-verify-publish:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-publish exec http:trureturing-scribe-publish http:chrono-host-release -- /usr/bin/env -C "$(CURDIR)" trureturing-scribe-publish --release-page --prefix "$$PREFIX" $(scribe_target)

scribe-release-fetch:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-fetch exec http:trureturing-scribe-fetch http:chrono-distribution -- trureturing-scribe-fetch "$$DIGEST" --prefix "$$PREFIX"

scribe-release-publish scribe-release-verify-publish scribe-release-fetch: export PREFIX ?= scribe-resources
scribe-release-publish: export TARGET ?=
scribe-release-verify-publish: export VERIFY_BRANCH ?=
scribe-release-fetch: export DIGEST ?=

deposit:
	@/bin/bash tools/scripts/workflow/playbook-workflows.sh deposit "$(BASE)" "$(GID)"

deposit-uncovered:
	@/bin/bash tools/scripts/workflow/playbook-workflows.sh deposit-uncovered "$(BASE)" "$(GID)"

frozen-refresh:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/frozen-refresh exec http:trureturing-frozen-refresh -- /usr/bin/env -C "$(CURDIR)" trureturing-frozen-refresh

ifneq ($(WORKTREE_ALLOCATOR),legacy)
worktree: export ALLOCATE_KIND := $(value KIND)
worktree: export ALLOCATE_NAME := $(value NAME)
worktree: export ALLOCATE_PATH := $(if $(DEST),$(value DEST),../trureturing-$(value NAME))
worktree: export ALLOCATE_BASE := $(value BASE)
worktree: export ALLOCATE_SELECTION := $(if $(DEST),exact,any)
worktree: export ALLOCATE_LOW_DISK := $(if $(filter command line,$(origin ALLOW_LOW_DISK)),$(value ALLOW_LOW_DISK),0)
worktree:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-allocator exec http:chrono-worktree -- /usr/bin/env -C "$$PWD" chrono-worktree allocate --host-root . --kind "$$ALLOCATE_KIND" --name "$$ALLOCATE_NAME" --path "$$ALLOCATE_PATH" --base "$$ALLOCATE_BASE" --selection "$$ALLOCATE_SELECTION" --allow-low-disk "$$ALLOCATE_LOW_DISK" \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude
else
worktree: | install-tools
worktree:
	@/bin/bash tools/scripts/worktree-init.sh "$(KIND)" "$(NAME)" "$(WORKTREE_DEST)" "$(BASE)" "$${WORKTREE_ALLOW_LOW_DISK}"
worktree: export WORKTREE_REUSE_ANY := $(if $(DEST),0,1)
worktree: export WORKTREE_ALLOW_LOW_DISK := $(if $(filter command line,$(origin ALLOW_LOW_DISK)),$(value ALLOW_LOW_DISK),0)
endif

.PHONY: worktree-historical
worktree-historical: export HISTORICAL_COMMIT := $(value COMMIT)
worktree-historical: export HISTORICAL_DESTINATION := $(value DEST)
worktree-historical:
	@test -n "$$HISTORICAL_DESTINATION" || { echo 'Set DEST to an unused worktree path' >&2; exit 64; }
	@mise exec http:chrono-worktree -- chrono-worktree checkout-detached --host-root . --commit "$$HISTORICAL_COMMIT" --path "$$HISTORICAL_DESTINATION"

ifeq ($(WORKTREE_PROTOCOL),legacy)
worktree-pending: | install-tools
	@python3 -B tools/scripts/worktree/worktree_protocol.py pending
else
worktree-pending:
	@mise -C Meta/worktree-pending exec http:chrono-worktree -- chrono-worktree agent-pending --host-root "$$PWD" --stale-key worktreeStaleHead \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude \
	  --hint 'Maintain a reported path with make worktree-checkpoint MESSAGE=FILE. Release with make worktree-stale WORKTREE_PATH=DIR or remove with make worktree-remove NAMES=DIR.'
endif

worktree-checkpoint: export CHECKPOINT_MESSAGE := $(value MESSAGE)
worktree-publish worktree-finalize: export PUBLICATION_BRANCH := $(value HEAD)
worktree-publish: export PUBLICATION_COMMIT := $(if $(COMMIT),$(value COMMIT),HEAD)
worktree-finalize: export FINALIZATION_JOINED := $(if $(WRITERS_JOINED),$(value WRITERS_JOINED),0)
worktree-return worktree-stale: export STALE_PATH := $(value WORKTREE_PATH)

ifneq ($(WORKTREE_PROTOCOL),legacy)
worktree_protocol = trap '$(MAKE) --no-print-directory worktree-pending >/dev/null || :' EXIT; mise exec http:chrono-worktree -- chrono-worktree
worktree-checkpoint:
	@$(worktree_protocol) checkpoint --host-root . --message-file "$$CHECKPOINT_MESSAGE"
worktree-publish:
	@$(worktree_protocol) publish --host-root . --branch "$$PUBLICATION_BRANCH" --commit "$$PUBLICATION_COMMIT"
worktree-finalize:
	@$(worktree_protocol) finalize --host-root . --branch "$$PUBLICATION_BRANCH" --writers-joined "$$FINALIZATION_JOINED"
worktree-return worktree-stale:
	@$(worktree_protocol) mark-stale --host-root . --path "$$STALE_PATH"
else
$(WORKTREE_PROTOCOL_TARGETS): | install-tools
worktree-checkpoint:
	@python3 -B tools/scripts/worktree/worktree_protocol.py checkpoint --path . --message-file "$$CHECKPOINT_MESSAGE"
worktree-publish:
	@python3 -B tools/scripts/worktree/worktree_protocol.py publish --path . --branch "$$PUBLICATION_BRANCH" --commit "$$PUBLICATION_COMMIT"
worktree-finalize:
	@test "$$FINALIZATION_JOINED" = 1 || { echo 'Host must join this task writers before finalization' >&2; exit 64; }; python3 -B tools/scripts/worktree/worktree_protocol.py finalize --path . --branch "$$PUBLICATION_BRANCH" --writers-joined
worktree-return worktree-stale:
	args=(worktree stale); if test -n "$$STALE_PATH"; then args+=(--path "$$STALE_PATH"); fi; dotnet run --project tools/StrataLint.Cli/StrataLint.Cli.csproj --configuration Release -- "$${args[@]}"
endif

unexport NAMES
ifneq ($(filter worktree-clean,$(MAKECMDGOALS)),)
unexport BASE
endif
export WORKTREE_CLEAN_BASE WORKTREE_REMOVE_NAMES
worktree-clean: override WORKTREE_CLEAN_BASE := $(value BASE)
worktree-remove: override WORKTREE_REMOVE_NAMES := $(value NAMES)

ifeq ($(WORKTREE_CLEANUP),legacy)
worktree-clean worktree-remove: | install-tools
worktree_sweep = /bin/bash tools/scripts/clean-lanes.sh --base "$$WORKTREE_CLEAN_BASE" --lanes-only --force
worktree_remove = dotnet run --project tools/StrataLint.Cli/StrataLint.Cli.csproj --configuration Release -- worktree remove --names "$$WORKTREE_REMOVE_NAMES" $(if $(filter command line,$(origin FORCE)),$(if $(filter 1,$(value FORCE)),$(if $(word 2,$(value FORCE)),,--force),))
else
worktree_sweep = mise exec http:chrono-worktree -- chrono-worktree sweep-expired --host-root . --base "$$WORKTREE_CLEAN_BASE" --summary
worktree_remove = trap '$(MAKE) --no-print-directory worktree-pending >/dev/null || :' EXIT; mise exec http:chrono-worktree -- chrono-worktree remove-named --host-root . --names "$$WORKTREE_REMOVE_NAMES" --summary
endif
worktree-clean:
	@$(worktree_sweep)
worktree-remove:
	@$(worktree_remove)

pr: pr-open

pr-open:
	@mise exec http:chrono-pr -- chrono-pr pr-open --config .chrono-harness/pr-open.json --resolve-head \
	  --head "$$HEAD" --message-file "$$MESSAGE" --watch-receipt $(if $(filter stdin,$(PR_WATCH_EVENTS)),,--subscribe) \
	  $(if $(filter 1,$(DRAFT)),--draft,$(if $(filter 1,$(AUTO_MERGE)),--auto-merge)) \
	  $${PR_OPEN_REPO:+--repository "$$PR_OPEN_REPO"} $${PR_OPEN_BASE:+--base "$$PR_OPEN_BASE"} \
	  $${PR_OPEN_TIMEOUT_SECONDS:+--api-timeout-seconds "$$PR_OPEN_TIMEOUT_SECONDS"} \
	  --timeout-seconds "$${WATCH_TIMEOUT_SECONDS:-$${PR_WATCH_TIMEOUT_SECONDS:-4200}}" \
	  --interval-seconds "$${WATCH_INTERVAL_SECONDS:-$${PR_WATCH_INTERVAL_SECONDS:-10}}"

# The legacy waiter loads the tools bundle only when explicitly selected.
ifneq ($(PR_WATCH_EVENTS),legacy)
pr-watch: export WATCH_PR_NUMBER := $(value PR)
pr-watch: export WATCH_EXPECTED_HEAD := $(value HEAD_SHA)
pr-watch: export WATCH_TIMEOUT := $(if $(WATCH_TIMEOUT_SECONDS),$(value WATCH_TIMEOUT_SECONDS),$(if $(PR_WATCH_TIMEOUT_SECONDS),$(value PR_WATCH_TIMEOUT_SECONDS),4200))
pr-watch: export WATCH_BASE := $(if $(PR_OPEN_BASE),$(value PR_OPEN_BASE),dev)
pr-watch: export WATCH_REPOSITORY := $(if $(PR_OPEN_REPO),$(value PR_OPEN_REPO),the-omega-institute/trureturing)
pr-watch: export WATCH_INTERVAL := $(if $(WATCH_INTERVAL_SECONDS),$(value WATCH_INTERVAL_SECONDS),$(if $(PR_WATCH_INTERVAL_SECONDS),$(value PR_WATCH_INTERVAL_SECONDS),10))
pr-watch: export WATCH_API_TIMEOUT := $(if $(PR_OPEN_TIMEOUT_SECONDS),$(value PR_OPEN_TIMEOUT_SECONDS),60)
pr-watch:
	@mise exec http:chrono-pr -- chrono-pr pr-watch --protected-receipt $(if $(filter stdin,$(PR_WATCH_EVENTS)),,--subscribe) --pr "$$WATCH_PR_NUMBER" --head-sha "$$WATCH_EXPECTED_HEAD" --repository "$$WATCH_REPOSITORY" --base "$$WATCH_BASE" --timeout-seconds "$$WATCH_TIMEOUT" --api-timeout-seconds "$$WATCH_API_TIMEOUT" --interval-seconds "$$WATCH_INTERVAL"
else
pr-watch: | install-tools
	@/bin/bash tools/scripts/pr.sh watch --pr "$(PR)" --head-sha "$(HEAD_SHA)" $(if $(WATCH_TIMEOUT_SECONDS),--timeout-seconds "$(WATCH_TIMEOUT_SECONDS)",) $(if $(WATCH_INTERVAL_SECONDS),--interval-seconds "$(WATCH_INTERVAL_SECONDS)",)
endif

gate: | $(if $(wildcard Meta/tools-release.json),install-tools)
gate:
	@$(admission_runner) MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate exec http:chrono-ci http:trureturing-ci-check http:trureturing-scribe-lean-inputs -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check local-gate "$$GATE_BASE" "$$GATE_PURPOSE"
gate: export GATE_BASE := $(value BASE)
gate: export GATE_PURPOSE := $(if $(PURPOSE),$(value PURPOSE),pull-request)

gate-plan:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate-plan exec http:chrono-ci http:trureturing-ci-check -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check local-plan "$$GATE_BASE" "$$GATE_PURPOSE"
gate-plan: export GATE_BASE := $(value BASE)
gate-plan: export GATE_PURPOSE := $(if $(PURPOSE),$(value PURPOSE),pull-request)

ifeq ($(value UNIT),filemap)
ci-unit: | $(if $(wildcard Meta/tools-release.json),install-tools)
else
ci-unit: | install-tools
endif
ci-unit:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-ci-unit exec http:chrono-ci http:trureturing-ci-check -- /usr/bin/env -C "$(CURDIR)" trureturing-ci-check local-unit "$$CI_UNIT"
ci-unit: export CI_UNIT := $(value UNIT)

compiled-judge-test:
	@$(show_tool_make) $(MAKE) -C tools compiled-judge-test
