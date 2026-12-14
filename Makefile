SHELL := /bin/bash
env_in_directory := /bin/sh -c 'CDPATH= cd "$$1" && shift && exec /usr/bin/env "$$@"' env-in-directory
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
# The scoped runtime prepares the four judge targets for its nested Lean build.
compiled_judge_without_installer := compiled-judge-test
ifeq ($(value TRURETURING_COMPILED_JUDGE_RUNTIME),1)
ifneq ($(filter-out 0,$(MAKELEVEL)),)
ifeq ($(MAKECMDGOALS),lean)
compiled_judge_without_installer += lean
endif
endif
endif
tools_solution_source := $(wildcard .git/trureturing-solution-source)
ifeq ($(filter lean,$(compiled_judge_without_installer)),)
# Source-paired checkouts retain the native workspace build selection.
ifeq ($(tools_solution_source),)
lean_build_archive := $(wildcard Meta/tools-release.json)
endif
lean_build_workspace := lean build
endif
TOOLS_TARGETS := $(filter-out $(compiled_judge_without_installer) $(lean_build_workspace) $(if $(lean_build_archive),lean build),$(TOOLS_TARGETS))
ifeq ($(wildcard Meta/tools-release.json),)
ifneq ($(wildcard Meta/lean-cache-prepare/mise.toml Meta/cache-build-work/mise.toml),)
lean_cache_prepare_workspace := 1
TOOLS_TARGETS := $(filter-out lean-cache-prepare,$(TOOLS_TARGETS))
endif
endif
WORKTREE_PROTOCOL_TARGETS := worktree-checkpoint worktree-publish worktree-finalize worktree-return worktree-stale
# A default public production request can finish in the standalone preflight.
# Other repository spellings and option-like arguments retain the general CLI.
lean_publish_with_tools := lean-cache-to-github-without-mathlib
ifeq ($(LEAN_CACHE_PUBLISHER),bundle)
else ifneq ($(filter -%,$(LEAN_CACHE_REPOSITORY) $(LEAN_CACHE_SOURCE_REF) $(LEAN_CACHE_SOURCE_COMMIT)),)
else ifeq ($(origin LEAN_CACHE_MODE):$(LEAN_CACHE_MODE),undefined:)
lean_public_production := 1
else ifeq ($(LEAN_CACHE_MODE),production)
lean_public_production := 1
endif
ifeq ($(lean_public_production),1)
ifeq ($(origin STRATALINT_CACHE_REPO):$(STRATALINT_CACHE_REPO),undefined:)
lean_publish_with_tools :=
else ifeq ($(STRATALINT_CACHE_REPO),the-omega-institute/trureturing)
lean_publish_with_tools :=
endif
endif

ifeq ($(lean_public_production):$(LEAN_CACHE_PUBLISH_ONLY),1:1)
ifeq ($(filter 1,$(LEAN_CACHE_INDEXED)),)
ifneq ($(lean_publish_with_tools),)
ifneq ($(findstring /,$(STRATALINT_CACHE_REPO)),)
ifneq ($(strip $(LEAN_CACHE_REPOSITORY)),)
lean_custom_v4 := 1
lean_publish_with_tools :=
endif
endif
endif
endif
endif

ifeq ($(LEAN_CACHE_MODE):$(LEAN_CACHE_PUBLISH_ONLY),candidate:1)
ifeq ($(filter 1,$(LEAN_CACHE_INDEXED)),)
ifneq ($(LEAN_CACHE_PUBLISHER),bundle)
ifeq ($(filter -%,$(LEAN_CACHE_REPOSITORY) $(LEAN_CACHE_SOURCE_REF) $(LEAN_CACHE_SOURCE_COMMIT)),)
ifneq ($(findstring /,$(STRATALINT_CACHE_REPO)),)
ifneq ($(strip $(LEAN_CACHE_REPOSITORY)),)
lean_candidate_v4 := 1
lean_publish_with_tools :=
endif
endif
endif
endif
endif
endif

ifeq ($(LEAN_CACHE_MODE):$(LEAN_CACHE_PUBLISH_ONLY):$(LEAN_CACHE_INDEXED),verification:1:1)
ifneq ($(LEAN_CACHE_PUBLISHER),bundle)
ifneq ($(strip $(LEAN_CACHE_REPOSITORY) $(filter 1,$(LEAN_CACHE_SOURCE_PREPARED))),)
lean_indexed_writer := 1
lean_publish_with_tools :=
endif
endif
endif

report_prepare_workspace := $(if $(wildcard Meta/tools-release.json),,$(and $(wildcard Meta/report-prepare-workspace/mise.toml),$(wildcard Meta/report-prepare/mise.toml)))
scoped_prepare_workspace := $(and $(strip $(LEAN_TARGETS)),$(wildcard Meta/report-prepare-workspace/mise.toml),$(wildcard Meta/report-prepare/mise.toml))
# Scoped preparation with a release pin uses the installed archive outside source-paired checkouts.
report_prepare_without_installer := $(or $(report_prepare_workspace),$(and $(scoped_prepare_workspace),$(tools_solution_source)))
report_workspace := $(if $(strip $(STRATALINT_REPORT_FACT_SELECTION))$(wildcard Meta/tools-release.json),,$(wildcard Meta/scoped-report-workspace/mise.toml))
protected_report_inspector := $(and $(strip $(STRATALINT_REPORT_FACT_SELECTION)),$(wildcard Meta/protected-report-inspector/mise.toml),$(wildcard Meta/scoped-report-workspace/mise.toml))
protected_report_workspace := $(if $(wildcard Meta/tools-release.json),,$(protected_report_inspector))
current_admission := $(wildcard Meta/current-admission/mise.toml)
standalone_test := $(if $(wildcard Meta/tools-release.json),,$(current_admission))
frozen_workspace := $(if $(wildcard Meta/tools-release.json),,$(and $(wildcard Meta/frozen-refresh-workspace/mise.toml),$(wildcard Meta/frozen-membership/mise.toml)))
deposit_workspace := $(and $(report_workspace),$(report_prepare_workspace),$(wildcard Meta/lean-deposit-standalone/mise.toml),$(wildcard Meta/frozen-membership/mise.toml))
$(filter-out $(if $(standalone_test),test) $(if $(lean_publish_with_tools),,lean-cache-to-github-without-mathlib) $(if $(report_prepare_without_installer),lean-report-prepare) $(if $(or $(report_workspace),$(protected_report_workspace)),lean-report-scoped) $(if $(frozen_workspace),frozen-refresh) $(if $(deposit_workspace),deposit deposit-uncovered) emit ci-unit warm-donor gate filemap-conform gate-plan lean-cache-ensure lean-cache-from-github-without-mathlib pr-watch worktree worktree-clean worktree-remove worktree-pending $(WORKTREE_PROTOCOL_TARGETS) scribe-release scribe-release-publish scribe-release-fetch,$(TOOLS_TARGETS)): | install-tools
# These local commands invoke the Reg manifest judge or the Lean module inventory.
# Release transport and playbook tests run Make in repositories with their own Reg configuration.
ifeq ($(origin TRURETURING_REG_CONFIG_DIR),undefined)
ifneq ($(filter tools/tests/StrataLint.Cache.Release.Tests/StrataLint.Cache.Release.Tests.csproj tools/tests/StrataLint.PlaybookScript.Tests/StrataLint.PlaybookScript.Tests.csproj tools/tests/StrataLint.LeanCacheScript.Tests/StrataLint.LeanCacheScript.Tests.csproj tools/tests/StrataLint.WorkflowScript.Tests/StrataLint.WorkflowScript.Tests.csproj tools/tests/StrataLint.ScriptTests/StrataLint.ScriptTests.csproj tools/tests/StrataLint.Tests/StrataLint.Tests.csproj,$(value TEST_PROJECT)),)
test-project: project_test_env := -u TRURETURING_REG_CONFIG_DIR
endif
endif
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
REG_TARGETS := research-ledger-add research-ledger-repin test $(lean_publish_with_tools) $(if $(filter bundle,$(LEAN_COMPILER_CACHE)),lean-cache-from-github-without-mathlib) lean lean-report-scoped lean-report-prepare lean-cache-prepare deposit deposit-uncovered frozen-refresh gate ci-unit compiled-judge-test
$(REG_TARGETS): | install-reg-interface
$(REG_TARGETS) lean-cache-ensure: export TRURETURING_INTERFACE_INVENTORY ?= $(shell $(REG_INTERFACE_MISE) which trureturing-interface-inventory --tool http:trureturing-interface-inventory 2>/dev/null)
$(REG_TARGETS) lean-cache-ensure: export TRURETURING_REG_MANIFEST ?= $(shell $(REG_INTERFACE_MISE) which trureturing-reg-manifest --tool http:trureturing-interface-inventory 2>/dev/null)
# An unconfirmed full-cache request must fail before the release installer can run.
ifeq ($(wildcard Meta/tools-release.json),)
lean_cache_ensure_workspace := $(wildcard Meta/lean-cache-ensure/mise.toml)
endif
ifeq ($(origin FULL_BUILD):$(FULL_BUILD),command line:1)
$(filter lean-cache-ensure,$(TOOLS_TARGETS)): | $(if $(lean_cache_ensure_workspace),,install-tools) install-reg-interface
endif

.PHONY: research-readouts
research-readouts: export READOUT_ISSUES := $(value ISSUES)
research-readouts: export READOUT_AS_OF := $(value AS_OF)
research-readouts:
	@mise exec http:trureturing-research-readouts -- trureturing-research-readouts --as-of "$$READOUT_AS_OF"

verify-omegamath-release:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/omegamath-verifier exec http:trureturing-omega-release http:chrono-distribution -- $(env_in_directory) "$(CURDIR)" trureturing-omega-release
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

.PHONY: formalization-setup
formalization-setup: install-reg-interface
	@mise -C Meta/lean-build-workspace install http:trureturing-compiled-judge-runtime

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

require-full-build:
	@test "$(FULL_BUILD)" = 1 || { echo 'full build requires explicit FULL_BUILD=1; use scoped targets instead' >&2; exit 2; }

.PHONY: tools-help
tools-help:
	@mise --quiet -C Meta/tools-help install http:trureturing-tools-help && \
	  reference=$$(mise --quiet -C Meta/tools-help where http:trureturing-tools-help) && \
	  cat "$$reference/trureturing-tools-help"

help:
	@printf '%s\n' 'make tools-help  Show the pinned command reference for a tools source checkout'
	@printf '%s\n' 'make formalization-setup  Install the pinned Lean build runtime and Reg interface inventory'
	@printf '%s\n' 'make frozen-refresh  Remeasure declaration dependencies for existing frozen modules with matching statement pins' 'make install-tools  Install the pinned tools release before invoking tools directly' 'make pr HEAD=branch MESSAGE=file [AUTO_MERGE=0] [DRAFT=1]  Open a PR and wait for checks; this is no merge certificate; after MERGED and first dev push verification continue in the same worktree from fresh dev per CLAUDE.md 6.1; use worktree-stale when finished; auto-merge defaults on; drafts return without watching CI' 'make pr-open HEAD=branch MESSAGE=file  Same options as make pr' 'make pr-watch PR=number HEAD_SHA=sha  Wait for required CI on the exact commit; this is no merge certificate' 'make lean-cache-ensure FULL_BUILD=1 [RESTORE_DEPENDENCIES=1]  Prepare the cache for a full build' 'make lean LEAN_TARGETS="..." | make lean FULL_BUILD=1 [LEAN_SKIP_LOCK=1]  Build Lean; set LEAN_SKIP_LOCK=1 to skip the shared build lock' 'make test [BASE=origin/dev]  Check current using affected Lean inputs' 'make worktree KIND=x NAME=y [BASE=origin/dev] [DEST=DIR] [ALLOW_LOW_DISK=1]  Reuse compatible clean trees; notify background maintenance without waiting for cleanup' 'make gate [BASE=origin/dev] [PURPOSE=pull-request|push]  Run all applicable shared CI checks' 'make gate-plan [BASE=origin/dev] [PURPOSE=pull-request|push]  Show identities and applicable checks without execution' 'make ci-unit UNIT=id  Run one declared CI unit with its canonical preparation and evidence' 'make lean-report-scoped LEAN_TARGETS="D5.Module [Reg.Module ...]"  Inspect prebuilt targets, named utility inputs and imports' 'make lean-cache-prepare FULL_BUILD=1  Prepare compiler artifacts and module reports for the Actions cache' 'make lean-report-prepare LEAN_TARGETS="..." | make lean-report-prepare FULL_BUILD=1  Build the report tools and inputs' 'make emit [BASE=origin/dev] [PATHS=FILE]  Emit from selected scoped Lean inputs' 'make filemap  Render FILEMAP on demand from Meta/FILEMAP.toml' 'make filemap-conform [FILEMAP_SCOPE=path | FILEMAP_PRODUCER=name]  Build and run standalone conformance' 'make scribe-release  Rebuild and verify local Scribe release assets' 'make scribe-release-publish TARGET=COMMIT [PREFIX=scribe-resources]  Publish or verify the exact Scribe resource release' 'make scribe-release-fetch DIGEST=HEX64 [PREFIX=scribe-resources]  Fetch and verify the exact Scribe resource pack' 'make worktree-historical COMMIT=OID DEST=DIR  Check out a fixed local commit in a new detached worktree' 'make worktree-pending  Show the current-agent advisory pending view' \
		'make worktree-checkpoint MESSAGE=FILE  Commit the ordinary whole working snapshot' 'make worktree-publish HEAD=BRANCH [COMMIT=HEAD]  Non-force publication with fresh remote ancestry confirmation' 'make worktree-finalize HEAD=BRANCH WRITERS_JOINED=1  Publish after host joins this task writers' 'make worktree-stale [WORKTREE_PATH=DIR]  Mark the current branch stale' 'make worktree-return [WORKTREE_PATH=DIR]  Same native stale marker' 'make worktree-remove NAMES="DIR [DIR ...]" [FORCE=1]  Remove named worktrees after checking leases and preserving source'

ifneq ($(current_admission),)
# Only the standalone gate uses the same workspaces as test.
plan_targets := test $(if $(wildcard Meta/tools-release.json),,gate)
$(plan_targets): resolve_program_workspace = program_workspace=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/local-gate exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime);
$(plan_targets): bind_program_workspace = TRURETURING_PROGRAM_WORKSPACE="$$program_workspace"
ifeq ($(wildcard Meta/tools-release.json),)
gate: source_admission = TRURETURING_SOURCE_ADMISSION="$$admission"
gate: resolve_topology_runtime = topology_runtime=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C "$(CURDIR)" exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime);
gate: bind_topology = TRURETURING_DELTA_ADMISSION="$$admission" TRURETURING_DELTA_SCRIBE_PROJECTION="$$scribe" TRURETURING_ENGINEERING_PROJECT_FILES="$${topology_runtime%/*}/engineering-project-files.txt:$${topology_runtime%/*}/historical-engineering-project-files.txt"
endif
ifneq ($(wildcard Meta/scoped-report-workspace/mise.toml),)
$(plan_targets): resolve_report_workspace = report_workspace=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime);
$(plan_targets): bind_report_workspace = TRURETURING_ADMISSION_REPORT_WORKSPACE="$$report_workspace"
test: bind_report_workspace += STRATALINT_LEAN_PRODUCER_DLL="$${report_workspace%/*}/managed/StrataLint.Lean.dll"
endif
ifneq ($(wildcard Meta/scribe-content/mise.toml),)
$(plan_targets): resolve_scribe_content = scribe_content=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/scribe-content exec http:trureturing-scribe-content -- /usr/bin/which trureturing-scribe);
$(plan_targets): bind_scribe_content = TRURETURING_SCRIBE_CONTENT="$$scribe_content"
endif
test gate: resolve_check_materials = test -s Meta/registered-check-materials/mise.toml; check_materials=$$(MISE_CEILING_PATHS="$$PWD/Meta" MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/registered-check-materials exec -- mise -q which trureturing-ci-check --tool http:trureturing-ci-check);
test gate: bind_check_materials = TRURETURING_CHECK_MATERIALS="$$check_materials"
test gate: admission_runner = MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/current-admission exec http:trureturing-admission -- /bin/sh -ec 'admission=$$(mise -q which trureturing-admission --tool http:trureturing-admission); cd "$$1"; shift; scribe=$$(mise -q -C Meta/local-gate exec http:trureturing-scribe-lean-inputs -- sh -c "command -v trureturing-scribe"); $(resolve_program_workspace) $(resolve_topology_runtime) $(resolve_report_workspace) $(resolve_scribe_content) $(resolve_check_materials) exec env $(bind_check_materials) $(bind_program_workspace) $(source_admission) $(bind_topology) $(bind_report_workspace) $(bind_scribe_content) TRURETURING_ADMISSION="$$admission" TRURETURING_SCRIBE_PROJECTION="$$scribe" "$$@"' sh "$(CURDIR)" env
endif
.PHONY: selftest
selftest:
	@mise --quiet -C Meta/admission-selftest exec http:trureturing-admission -- $(env_in_directory) "$$PWD" trureturing-admission selftest

.PHONY: compile-proof
compile-proof: export COMPILE_PROOF_CHOICE := $(PROOF)
compile-proof:
	@test "$$COMPILE_PROOF_CHOICE" = capability-proof -o "$$COMPILE_PROOF_CHOICE" = banned-api-proof || { echo "PROOF must be capability-proof or banned-api-proof" >&2; exit 2; }; mise --quiet -C Meta/admission-compile-proof exec http:trureturing-admission -- $(env_in_directory) "$$PWD" trureturing-admission compile-proof "$$COMPILE_PROOF_CHOICE"

.PHONY: check-fast
CHECK_FAST_FILTER := FullyQualifiedName~StrataLint.Tests.CapacityAuditCommandTests|FullyQualifiedName~StrataLint.ArchitectureTests.RepositoryIoAccessPolicyTests|FullyQualifiedName~StrataLint.ArchitectureTests.BannedApiCoverageTests|FullyQualifiedName=StrataLint.WorkflowScript.Tests.MakeWorkflowTests.CheckFastFilterIsNonEmptyAndPinsRequiredRepositoryChecks
check-fast:
	@mise --quiet -C Meta/admission-check-fast exec http:trureturing-admission -- $(env_in_directory) "$$PWD" trureturing-admission check-fast

.PHONY: test-project
ifeq ($(value TEST_PROJECT),tools/tests/StrataLint.ArchitectureTests/StrataLint.ArchitectureTests.csproj)
test-project: project_test_profile := Meta/architecture-test-project
else
test-project: project_test_profile := Meta/admission-test-project
endif
test-project: export TRURETURING_PROJECT_TEST_PROJECT := $(value TEST_PROJECT)
test-project: export TRURETURING_PROJECT_TEST_FILTER := $(value TEST_FILTER)
test-project:
	@version=$$(mise --quiet config get --file $(project_test_profile)/mise.toml 'tools."http:trureturing-admission".version') && \
	 mise --quiet -C $(project_test_profile) exec "http:trureturing-admission@$$version" -- \
	 /usr/bin/env $(project_test_env) -C "$$PWD" trureturing-admission project-test "$$TRURETURING_PROJECT_TEST_PROJECT" $(if $(value TEST_FILTER),--filter "$$TRURETURING_PROJECT_TEST_FILTER")

test: test_scribe = MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/ci-unit-definition exec http:trureturing-scribe-lean-inputs --
ifeq ($(and $(standalone_test),$(wildcard Meta/local-test-history/mise.toml)),)
test: prefetch_test_history = python3 .github/scripts/install-tools.py --cache-revision "$$base"
else
test: prefetch_test_history = \
	history_runner=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/local-test-history exec http:trureturing-ci-check -- /usr/bin/which trureturing-ci-check); \
	history_admission=$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -q -C Meta/current-admission exec http:trureturing-admission -- /usr/bin/which trureturing-admission); \
	TRURETURING_ADMISSION="$$history_admission" $(test_scribe) /bin/sh -ec 'cd "$$1"; scribe=$$(command -v trureturing-scribe); exec "$$2" prefetch-test-history "$$3" "$$scribe"' sh "$(CURDIR)" "$$history_runner" "$$base"
endif
test:
	@set -e; work="$$(mktemp -d)"; trap 'rm -rf "$$work"' EXIT; paths="$$work/paths"; \
		base="$$(git rev-parse --verify --end-of-options "$$CHECK_BASE^{commit}")"; \
		historical_pin="$$(git ls-tree --name-only "$$base" -- Meta/tools-release.json)"; if test -n "$$historical_pin"; then $(prefetch_test_history); fi; \
		MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-ci-paths exec http:chrono-ci -- $(env_in_directory) "$(CURDIR)" chrono-ci worktree-paths "$$base" "$$paths"; \
		$(test_scribe) $(env_in_directory) "$(CURDIR)" trureturing-scribe lean-inputs --affected --paths-from "$$paths" --base "$$base" > "$$work/plan.json"; \
		$(admission_runner) MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate exec http:trureturing-ci-check http:trureturing-scribe-lean-inputs -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check read-lean-plan "$$paths" --base "$$base" --read-plan "$$work/plan.json"

test: export CHECK_BASE := $(value BASE)

lean-cache-ensure: require-full-build
ifneq ($(lean_cache_ensure_workspace),)
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-cache-ensure exec http:trureturing-compiled-judge-runtime -- $(env_in_directory) "$(CURDIR)" trureturing-compiled-judge-runtime --host-root "$(CURDIR)" ensure-cache
else
	@/bin/bash tools/scripts/worktree/lean-cache-ensure.sh
endif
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
ifeq ($(lean_indexed_writer),1)
	@if [[ "$$LEAN_CACHE_REPOSITORY" -ef . && "$$LEAN_CACHE_SOURCE_PREPARED" != 1 ]]; then $(MAKE) --no-print-directory install-tools || exit $$?; \
	elif [[ -f "$$LEAN_CACHE_REPOSITORY/.config/mise/conf.d/reg-interface.toml" ]]; then $(MAKE) --no-print-directory install-reg-interface || exit $$?; fi; \
	MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 exec mise -C Meta/verification-indexed-runtime exec http:trureturing-compiler-cache -- $(env_in_directory) "$(CURDIR)" trureturing-compiler-publication publish-verified-indexed "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"
else ifneq ($(filter 1,$(lean_custom_v4) $(lean_candidate_v4)),)
	@shopt -s nocasematch; \
	if [[ "$$LEAN_CACHE_REPOSITORY" -ef . || "$$STRATALINT_CACHE_REPO" == the-omega-institute/trureturing || -n "$$LEAN_CACHE_SPARSE_PLAN" || -e "$$LEAN_CACHE_REPOSITORY/.lake/lean-release-sparse-plan.json" || -L "$$LEAN_CACHE_REPOSITORY/.lake/lean-release-sparse-plan.json" ]]; then \
	  exec $(MAKE) --no-print-directory lean-cache-to-github-without-mathlib LEAN_CACHE_PUBLISHER=bundle; \
	fi; \
	if [[ -f "$$LEAN_CACHE_REPOSITORY/.config/mise/conf.d/reg-interface.toml" ]]; then $(MAKE) --no-print-directory install-reg-interface || exit $$?; fi; \
	if [[ "$$LEAN_CACHE_MODE" == candidate ]]; then MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 exec mise -C Meta/candidate-v4-publisher exec http:trureturing-compiler-cache -- $(env_in_directory) "$(CURDIR)" trureturing-compiler-publication publish-candidate-v4 "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"; fi; \
	MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 exec mise -C Meta/custom-v4-publisher exec http:trureturing-compiler-cache -- $(env_in_directory) "$(CURDIR)" trureturing-compiler-publication publish-custom-v4 "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"
else ifeq ($(lean_publish_with_tools),)
	@MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 exec mise -C Meta/public-cache-preflight exec http:trureturing-compiler-cache -- $(env_in_directory) "$(CURDIR)" trureturing-compiler-publication public-production-preflight "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"
else
	@if [[ "$$LEAN_CACHE_MODE" == verification && "$$LEAN_CACHE_PUBLISH_ONLY" == 1 && "$$LEAN_CACHE_INDEXED" == 1 && "$$LEAN_CACHE_PUBLISHER" != bundle ]]; then \
	  MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_ACTIVATE_AGGRESSIVE=1 \
	    exec mise -C Meta/verification-indexed-runtime exec http:trureturing-compiler-cache -- $(env_in_directory) "$(CURDIR)" \
	      trureturing-compiler-publication publish-verified-indexed "$$LEAN_CACHE_REPOSITORY" "$$LEAN_CACHE_SOURCE_REF" "$$LEAN_CACHE_SOURCE_COMMIT"; \
	fi; \
	exec /bin/bash tools/scripts/worktree/lean-cache-publish.sh publish --repository "$$LEAN_CACHE_REPOSITORY" --mode "$$LEAN_CACHE_MODE" --source-ref "$$LEAN_CACHE_SOURCE_REF" --source-commit "$$LEAN_CACHE_SOURCE_COMMIT" $(if $(filter 1,$(LEAN_CACHE_PUBLISH_ONLY)),--no-build) $(if $(filter 1,$(LEAN_CACHE_INDEXED)),--indexed)

endif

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
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/warm-donor exec http:trureturing-lean-warm-donor -- $(env_in_directory) "$(CURDIR)" trureturing-lean-warm-donor --repository "$(CURDIR)"

# A full archive build reaches the shared installer only after confirmation.
ifneq ($(lean_build_archive),)
ifneq ($(strip $(LEAN_TARGETS)),)
lean: | install-tools
else ifeq ($(FULL_BUILD),1)
lean: | install-tools
ifneq ($(filter lean build,$(MAKECMDGOALS)),)
install-tools: | require-full-build
endif
endif
endif
lean: $(if $(strip $(LEAN_TARGETS)),,require-full-build)
ifneq ($(lean_build_workspace),)
	@test -f Meta/lean-build-workspace/mise.toml
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-build-workspace exec http:trureturing-compiled-judge-runtime -- $(env_in_directory) "$(CURDIR)" trureturing-compiled-judge-runtime --host-root "$(CURDIR)" build $(LEAN_TARGETS)
else
	@/bin/bash tools/scripts/worktree/lean-cache-run.sh --build $(LEAN_TARGETS)
endif

define resolve_lean_producer
  if [ -f Meta/tools-release.json ] && [ -f Meta/scoped-report-workspace/mise.toml ] && \
     [ -z "$${STRATALINT_LEAN_PRODUCER_DLL:-}" ] && \
     [ ! -f tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll ]; then \
    workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
    export STRATALINT_LEAN_PRODUCER_DLL="$${workspace%/*}/managed/StrataLint.Lean.dll"; \
  fi;
endef

ifneq ($(wildcard Meta/lean-report-slot/mise.toml),)
lean-report-scoped: slot_runner := mise -C Meta/lean-report-slot exec http:trureturing-lean-slot -- $(env_in_directory) "$(CURDIR)" trureturing-lean-slot run
endif
lean-report-scoped: export SCOPED_LEAN_TARGETS := $(value LEAN_TARGETS)
lean-report-scoped: report_inspector := $(if $(protected_report_inspector),MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/protected-report-inspector,mise)
lean-report-scoped:
ifneq ($(or $(protected_report_workspace),$(report_workspace)),)
	@set -e; workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  $(report_inspector) exec http:trureturing-lean-report -- $(env_in_directory) "$(CURDIR)" "$$workspace" --host-root "$(CURDIR)" report "$$SCOPED_LEAN_TARGETS"
else ifneq ($(and $(strip $(STRATALINT_REPORT_FACT_SELECTION)),$(or $(filter-out undefined,$(origin STRATALINT_SCOPED_REPORT_DRIVER)),$(if $(protected_report_inspector),,1))),)
	@tools/scripts/report/lean-report-scoped.sh --targets "$$SCOPED_LEAN_TARGETS"
else
	@$(if $(strip $(STRATALINT_REPORT_FACT_SELECTION)),,set -e; $(resolve_lean_producer) )$(report_inspector) exec http:trureturing-lean-report -- $(env_in_directory) "$(CURDIR)" $(slot_runner) tools/scripts/report/report-supervisor.sh --role lean-producer --lean-slot -- \
		$(if $(protected_report_inspector),"$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/protected-report-inspector exec http:trureturing-lean-report -- /usr/bin/which trureturing-lean-report)",trureturing-lean-report) produce --repository . --targets "$$SCOPED_LEAN_TARGETS" \
		--report "$${LEAN_REPORT:-.lake/build/stratalint/scoped-lean-report.json}" \
		$${STRATALINT_LEAN_REPORT_LOG_DIR:+--log-dir "$$STRATALINT_LEAN_REPORT_LOG_DIR"}
endif

ifneq ($(strip $(LEAN_TARGETS)),)
lean-report-prepare: prepare_runner := mise exec http:trureturing-scoped-report --
lean-report-prepare: export STRATALINT_LEAN_SCOPE_SELECTOR := trureturing-scoped-report
endif
lean-report-prepare: export SCOPED_PREPARE_ROOTS := $(value LEAN_TARGETS)
lean-report-prepare: $(if $(strip $(LEAN_TARGETS)),,require-full-build)
ifneq ($(wildcard .git/trureturing-solution-source),)
	@revision="$$(cat .git/trureturing-solution-source)" && test "$$(git rev-parse --verify "$${revision}^{commit}")" = "$$revision" && \
	  test "$$(git rev-parse --verify "$${revision}:tools")" = "$$(git write-tree --prefix=tools/)" && \
	  git diff --quiet "$$revision" -- tools/lean-inspector/build_inputs.py && \
	  $(prepare_runner) python3 -B tools/lean-inspector/build_inputs.py prepare --targets "$(LEAN_TARGETS)"
else ifneq ($(and $(strip $(LEAN_TARGETS)),$(wildcard Meta/tools-release.json),$(wildcard Meta/report-prepare/mise.toml)),)
	@$(prepare_runner) /usr/bin/env MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/report-prepare exec http:trureturing-report-prepare -- \
	  $(env_in_directory) "$(CURDIR)" trureturing-report-prepare --targets "$$SCOPED_PREPARE_ROOTS"
else ifneq ($(or $(scoped_prepare_workspace),$(report_prepare_workspace)),)
	@set -e; workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/report-prepare-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  $(prepare_runner) "$$workspace" --host-root "$(CURDIR)" $(if $(strip $(LEAN_TARGETS)),prepare "$$SCOPED_PREPARE_ROOTS",prepare-full)
else
	@$(prepare_runner) python3 -B tools/lean-inspector/build_inputs.py prepare --targets "$(LEAN_TARGETS)"
endif

lean-cache-prepare: require-full-build
ifneq ($(wildcard Meta/cache-build-work/mise.toml),)
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/cache-build-work exec http:trureturing-compiled-judge-runtime -- $(env_in_directory) "$(CURDIR)" TRURETURING_CACHE_PREPARE_INSTALLED=$(if $(wildcard Meta/tools-release.json),1,0) trureturing-compiled-judge-runtime --host-root "$(CURDIR)" prepare-cache $(if $(filter 1,$(REGENERATE_REPORT_ARTIFACTS)),--regenerate,)
else ifneq ($(lean_cache_prepare_workspace),)
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-cache-prepare exec http:trureturing-compiled-judge-runtime -- $(env_in_directory) "$(CURDIR)" trureturing-compiled-judge-runtime --host-root "$(CURDIR)" prepare-cache $(if $(filter 1,$(REGENERATE_REPORT_ARTIFACTS)),--regenerate,)
else
	@python3 -B tools/lean-inspector/build_inputs.py prepare-cache $(if $(filter 1,$(REGENERATE_REPORT_ARTIFACTS)),--regenerate,)
endif

build: lean

emit:
	@set -e; \
	  if [ -z "$${SCRIBE_DOTNET+x}" ] && [ -z "$${DOTNET_HOST_PATH+x}" ] && [ -z "$${DOTNET_ROOT:-}" ] && \
	     sdk_host="$$(command -v dotnet)" && [ -f "$$sdk_host" ] && [ -x "$$sdk_host" ]; then \
	    if [[ "$$sdk_host" != /* ]]; then \
	      sdk_host="$$PWD/$$sdk_host"; \
	    fi; \
	    export SCRIBE_DOTNET="$$sdk_host"; \
	  fi; \
	  $(resolve_lean_producer) \
	  MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-emit exec http:trureturing-scribe -- trureturing-scribe emit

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
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/filemap-producer exec http:trureturing-ci-check -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check filemap-conform $(if $(value FILEMAP_SCOPE),--scope "$$QUERY_SCOPE") --producer-write-set "$$QUERY_PRODUCER"
else
ifeq ($(wildcard Meta/tools-release.json),)
ifneq ($(wildcard .config/mise/conf.d/lean-inspector.toml),)
filemap_report_selection = mise install http:trureturing-lean-report && TRURETURING_FILEMAP_LEAN_REPORT_PACKAGE="$$(mise where http:trureturing-lean-report)" && export TRURETURING_FILEMAP_LEAN_REPORT_PACKAGE &&
endif
ifneq ($(and $(wildcard .config/mise/conf.d/compiled-judge.toml),$(wildcard .config/mise/conf.d/compiled-judge-runtime.toml)),)
filemap_lean_runtime = mise install http:trureturing-compiled-judge-runtime && filemap_runtime="$$(mise which trureturing-compiled-judge-runtime --tool http:trureturing-compiled-judge-runtime)" && TRURETURING_FILEMAP_COMPILED_JUDGE_RUNTIME="$$filemap_runtime"
endif
endif
filemap-conform: | $(if $(wildcard Meta/tools-release.json),install-tools)
	@$(filemap_report_selection) $(filemap_lean_runtime) MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/filemap-producer exec http:trureturing-ci-check http:chrono-ci http:trureturing-scribe-filemap -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check filemap-conform $(if $(value FILEMAP_SCOPE),--scope "$$QUERY_SCOPE")
endif

scribe-release:
	@mise exec http:trureturing-scribe -- trureturing-scribe release

scribe-release-publish: scribe_target = --target "$$TARGET"
scribe-release-verify-publish: scribe_target = --verification-branch "$$VERIFY_BRANCH"
scribe-release-publish scribe-release-verify-publish:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-publish exec http:trureturing-scribe-publish http:chrono-host-release -- $(env_in_directory) "$(CURDIR)" trureturing-scribe-publish --release-page --prefix "$$PREFIX" $(scribe_target)

scribe-release-fetch:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scribe-fetch exec http:trureturing-scribe-fetch http:chrono-distribution -- trureturing-scribe-fetch "$$DIGEST" --prefix "$$PREFIX"

scribe-release-publish scribe-release-verify-publish scribe-release-fetch: export PREFIX ?= scribe-resources
scribe-release-publish: export TARGET ?=
scribe-release-verify-publish: export VERIFY_BRANCH ?=
scribe-release-fetch: export DIGEST ?=

.PHONY: research-ledger-add research-ledger-repin
research-ledger-add: export RESEARCH_MODULE := $(value RESEARCH_MODULE)
research-ledger-repin: export RESEARCH_MODULES := $(value RESEARCH_MODULES)
research-ledger-add research-ledger-repin: export RESEARCH_REPORT := $(value RESEARCH_REPORT)
research-ledger-add research-ledger-repin:
	@set -e; \
	  if [ "$@" = research-ledger-add ]; then \
	    set -- --add "$$RESEARCH_MODULE"; \
	  else \
	    set -f; \
	    set --; \
	    for owner in $$RESEARCH_MODULES; do set -- "$$@" --selector "$$owner"; done; \
	    if [ "$$#" -eq 0 ] || [ ! -f "$$RESEARCH_REPORT" ]; then \
	      printf '%s\n' 'Usage: make research-ledger-repin RESEARCH_MODULES="D5/Owner.lean [D5/Other.lean ...]" RESEARCH_REPORT=path/to/current-scoped-report.json' >&2; \
	      exit 2; \
	    fi; \
	  fi; \
	  version="$$(mise --quiet config get --file Meta/research-deposit-ledger/mise.toml 'tools."http:trureturing-lean-deposit".version')"; \
	  measurer="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/frozen-membership exec http:trureturing-frozen-refresh -- /usr/bin/which trureturing-frozen-refresh)"; \
	  workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  export TRURETURING_FROZEN_INTERFACE_INVENTORY="$$TRURETURING_INTERFACE_INVENTORY" STRATALINT_FROZEN_REFRESH_MEASURER="$$measurer"; \
	  export STRATALINT_LEAN_PRODUCER_DLL="$${STRATALINT_LEAN_PRODUCER_DLL:-$${workspace%/*}/managed/StrataLint.Lean.dll}"; \
	  MISE_ACTIVATE_AGGRESSIVE=1 mise --quiet -C Meta/research-deposit-ledger exec "http:trureturing-lean-deposit@$$version" -- $(env_in_directory) "$(CURDIR)" trureturing-lean-deposit ledger-align "$$@" --candidate-lean-report "$$RESEARCH_REPORT"

deposit deposit-uncovered: export DEPOSIT_BASE := $(value BASE)
deposit deposit-uncovered: export DEPOSIT_GID := $(value GID)
deposit deposit-uncovered:
ifneq ($(deposit_workspace),)
	@set -e; inventory="$$($(REG_INTERFACE_MISE) which trureturing-interface-inventory --tool http:trureturing-interface-inventory)"; \
	  measurer="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/frozen-membership exec http:trureturing-frozen-refresh -- /usr/bin/which trureturing-frozen-refresh)"; \
	  workspace="$$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime)"; \
	  export TRURETURING_FROZEN_INTERFACE_INVENTORY="$$inventory" STRATALINT_FROZEN_REFRESH_MEASURER="$$measurer" SCRIBE_LEAN_INTERFACE_INVENTORY="$$inventory"; \
	  export STRATALINT_LEAN_PRODUCER_DLL="$${STRATALINT_LEAN_PRODUCER_DLL:-$${workspace%/*}/managed/StrataLint.Lean.dll}"; \
	  MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-deposit-standalone exec http:trureturing-lean-deposit -- $(env_in_directory) "$(CURDIR)" trureturing-lean-deposit "$@" "$$DEPOSIT_BASE" "$$DEPOSIT_GID"
else
	@set -e; \
	  measurement_script=tools/scripts/agent/frozen-dependencies.sh; \
	  if [[ -f Meta/tools-release.json && -z "$${TRURETURING_AGENT_SCRIPTS_ROOT:-}" && ! -f "build/agent-scripts/$$measurement_script" ]]; then \
	    if ! agent_scripts_root="$$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$(CURDIR)/Meta" \
	        mise --quiet -C Meta/agent-scripts exec http:trureturing-agent-scripts -- mise where http:trureturing-agent-scripts)"; then \
	      printf '%s\n' 'Cannot resolve pinned agent scripts from Meta/agent-scripts/mise.toml' >&2; \
	      exit 2; \
	    fi; \
	    if [[ -z "$$agent_scripts_root" || ! -f "$$agent_scripts_root/$$measurement_script" || ! -x "$$agent_scripts_root/$$measurement_script" ]]; then \
	      printf 'Pinned agent scripts executable missing or not executable: %s\n' "$${agent_scripts_root:-<empty package root>}/$$measurement_script" >&2; \
	      exit 2; \
	    fi; \
	    export TRURETURING_AGENT_SCRIPTS_ROOT="$$agent_scripts_root"; \
	  fi; \
	  MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-deposit exec http:trureturing-lean-deposit -- $(env_in_directory) "$(CURDIR)" trureturing-lean-deposit "$@" "$$DEPOSIT_BASE" "$$DEPOSIT_GID"
endif

frozen-refresh:
ifneq ($(frozen_workspace),)
	@set -e; inventory="$$($(REG_INTERFACE_MISE) which trureturing-interface-inventory --tool http:trureturing-interface-inventory)"; \
	  export TRURETURING_FROZEN_INTERFACE_INVENTORY="$$inventory"; \
	  MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/frozen-refresh-workspace exec http:trureturing-compiled-judge-runtime -- $(env_in_directory) "$(CURDIR)" trureturing-compiled-judge-runtime --host-root "$(CURDIR)" frozen-refresh --driver-profile=frozen-membership
else
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/frozen-refresh exec http:trureturing-frozen-refresh -- $(env_in_directory) "$(CURDIR)" trureturing-frozen-refresh
endif

# A missing profile would let mise select the checkout's other Chrono release.
require_worktree_pin = test -f "$(1)" && test -s "$(1)" || { echo "missing or empty worktree pin: $(1)" >&2; exit 2; }

ifneq ($(WORKTREE_ALLOCATOR),legacy)
worktree: export ALLOCATE_KIND := $(value KIND)
worktree: export ALLOCATE_NAME := $(value NAME)
worktree: export ALLOCATE_PATH := $(if $(DEST),$(value DEST),../trureturing-$(value NAME))
worktree: export ALLOCATE_BASE := $(value BASE)
worktree: export ALLOCATE_SELECTION := $(if $(DEST),exact,any)
worktree: export ALLOCATE_LOW_DISK := $(if $(filter command line,$(origin ALLOW_LOW_DISK)),$(value ALLOW_LOW_DISK),0)
worktree:
	@$(call require_worktree_pin,Meta/worktree-allocator/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-allocator exec http:chrono-worktree -- $(env_in_directory) "$$PWD" chrono-worktree allocate --host-root . --kind "$$ALLOCATE_KIND" --name "$$ALLOCATE_NAME" --path "$$ALLOCATE_PATH" --base "$$ALLOCATE_BASE" --selection "$$ALLOCATE_SELECTION" --allow-low-disk "$$ALLOCATE_LOW_DISK" \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude
else
worktree: export ALLOCATE_KIND := $(value KIND)
worktree: export ALLOCATE_NAME := $(value NAME)
worktree: export ALLOCATE_PATH := $(if $(DEST),$(value DEST),../trureturing-$(value NAME))
worktree: export ALLOCATE_BASE := $(value BASE)
worktree: export ALLOCATE_SELECTION := $(if $(DEST),exact,any)
worktree: export WORKTREE_SUBMAKE := $(MAKE)
worktree: export CHRONO_WORKTREE_REFUSAL_ROUTES := Meta/worktree-allocator/contributors.json
worktree: export CHRONO_WORKTREE_BASE_RECOVERY := rerun make worktree with the same KIND/NAME/DEST; or reclaim the registered target with make worktree-remove
WORKTREE_PROFILE_SUFFIX := $(if $(filter Darwin-arm64 Linux-x86_64,$(shell uname -s)-$(shell uname -m)),,/source)
worktree: export WORKTREE_COMPONENT_TOOL := $(if $(WORKTREE_PROFILE_SUFFIX),cargo:chrono-harness/chrono-harness-worktree,http:chrono-worktree)
worktree: export WORKTREE_MATERIALIZED_PROFILE := Meta/worktree-allocator/materialized$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_FRESH_PROFILE := Meta/worktree-allocator/fresh$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_POOL_PROFILE := Meta/worktree-allocator/pool$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_FIRST_PROFILE := Meta/worktree-allocator/first$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_REGISTERED_PROFILE := Meta/worktree-allocator/resume$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_FALLBACK_PROFILE := Meta/worktree-allocator/initialization$(WORKTREE_PROFILE_SUFFIX)
worktree: export WORKTREE_REG_ARGUMENT := WORKTREE_REG_VERIFIER=$(if $(TRURETURING_REG_MANIFEST),$(value TRURETURING_REG_MANIFEST),trureturing-reg-manifest)
worktree: export WORKTREE_ALLOW_LOW_DISK := $(if $(filter command line,$(origin ALLOW_LOW_DISK)),$(value ALLOW_LOW_DISK),0)
worktree:
	@case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/worktree-allocator/admission; tool=http:chrono-worktree ;; \
	  *) profile=Meta/worktree-allocator/admission/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	esac; \
	$(call require_worktree_pin,$$profile/mise.toml); mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree allocation-admission \
	  --host-root . --kind "$$ALLOCATE_KIND" --name "$$ALLOCATE_NAME" --path "$$ALLOCATE_PATH" --base "$$ALLOCATE_BASE" \
	  --selection "$$ALLOCATE_SELECTION" --allow-low-disk "$$WORKTREE_ALLOW_LOW_DISK" --minimum-available-percent 5 \
	  --low-disk-remedy 'run make clean-all FORCE=1 or explicitly pass ALLOW_LOW_DISK=1'
	@$(call require_worktree_pin,Meta/worktree-allocator/dispatch$(WORKTREE_PROFILE_SUFFIX)/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C "Meta/worktree-allocator/dispatch$(WORKTREE_PROFILE_SUFFIX)" exec "$$WORKTREE_COMPONENT_TOOL" -- $(env_in_directory) "$(CURDIR)" chrono-worktree allocate-contributor \
	  --host-root . --routes Meta/worktree-allocator/contributors.json --kind "$$ALLOCATE_KIND" --name "$$ALLOCATE_NAME" --path "$$ALLOCATE_PATH" \
	  --base "$$ALLOCATE_BASE" --selection "$$ALLOCATE_SELECTION" --allow-low-disk "$$WORKTREE_ALLOW_LOW_DISK"

.PHONY: worktree-resume-manifest
worktree-resume-manifest:
	@test ! -e tools && test ! -L tools
	@test -f .config/mise/conf.d/reg-interface.toml
	@jq -n --rawfile root_manifest lake-manifest.json --rawfile reg_manifest Reg/lake-manifest.json \
	  --rawfile reg_lakefile Reg/lakefile.toml '$$ARGS.named' | "$$WORKTREE_REG_VERIFIER"

endif

.PHONY: deposit-evidence-table
deposit-evidence-table: export DEPOSIT_EVIDENCE_TREE := $(if $(filter undefined,$(origin WORKTREE)),$(CURDIR),$(value WORKTREE))
deposit-evidence-table: export DEPOSIT_EVIDENCE_MODULE := $(value MODULE)
deposit-evidence-table:
	@table=$$(mise -C Meta/deposit-evidence-table exec http:trureturing-deposit-table -- /usr/bin/which trureturing-deposit-table) && mise -C Meta/deposit-proof-edges exec http:trureturing-proof-edges -- $(env_in_directory) "$(CURDIR)" "$$table" "$$DEPOSIT_EVIDENCE_TREE" "$$DEPOSIT_EVIDENCE_MODULE"

.PHONY: deposit-proof-edges
deposit-proof-edges: export PROOF_TREE := $(if $(filter undefined,$(origin WORKTREE)),$(CURDIR),$(value WORKTREE))
deposit-proof-edges: export PROOF_MODULE := $(value MODULE)
deposit-proof-edges: export PROOF_JSON := $(value OUT_JSON)
deposit-proof-edges:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/deposit-proof-edges exec http:trureturing-proof-edges -- $(env_in_directory) "$(CURDIR)" trureturing-proof-edges "$$PROOF_TREE" "$$PROOF_MODULE" "$$PROOF_JSON"

.PHONY: worktree-maintenance-status
worktree-maintenance-status:
	@$(call require_worktree_pin,Meta/worktree-status/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-status exec http:chrono-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-status --host-root .

.PHONY: worktree-maintenance-run
ifeq ($(WORKTREE_CLEANUP),legacy)
worktree_explicit_platform := $(shell uname -s)-$(shell uname -m)
worktree_explicit_profile := $(if $(filter Linux-aarch64,$(worktree_explicit_platform)),Meta/worktree-explicit-linux-arm64,Meta/worktree-explicit)
ifneq ($(filter Darwin-arm64 Linux-x86_64 Linux-aarch64,$(worktree_explicit_platform)),)
worktree-maintenance-run:
	@$(call require_worktree_pin,$(worktree_explicit_profile)/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C $(worktree_explicit_profile) exec http:chrono-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance --host-root . --legacy
else
worktree-maintenance-run:
	@$(call require_worktree_pin,Meta/worktree-explicit/source/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-explicit/source exec cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance --host-root . --legacy
endif
else
worktree-maintenance-run:
	@$(call require_worktree_pin,Meta/worktree-run/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-run exec http:chrono-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance --host-root . --summary
endif

.PHONY: worktree-maintenance-install
ifeq ($(WORKTREE_CLEANUP),legacy)
ifneq ($(filter Darwin-arm64 Linux-x86_64 Linux-aarch64,$(worktree_explicit_platform)),)
worktree-maintenance-install:
	@$(call require_worktree_pin,$(worktree_explicit_profile)/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C $(worktree_explicit_profile) exec http:chrono-worktree http:chrono-distribution -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-install --host-root . --label-prefix org.trureturing.worktree-maintenance --worker-pin $(worktree_explicit_profile)/mise.toml --legacy
else
worktree-maintenance-install:
	@$(call require_worktree_pin,Meta/worktree-explicit/source/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-explicit/source exec cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-install --host-root . --label-prefix org.trureturing.worktree-maintenance --worker-source-pin Meta/worktree-explicit/source/mise.toml --legacy
endif
else
worktree-maintenance-install:
	@$(call require_worktree_pin,Meta/worktree-install/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-install exec http:chrono-worktree http:chrono-distribution -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-install --host-root . --label-prefix org.trureturing.worktree-maintenance --worker-pin .config/mise/conf.d/chrono-worktree.toml
endif

.PHONY: worktree-maintenance-notify
ifneq ($(filter Darwin-arm64 Linux-x86_64 Linux-aarch64,$(shell uname -s)-$(shell uname -m)),)
worktree-maintenance-notify:
	@$(call require_worktree_pin,Meta/worktree-notify/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-notify exec http:chrono-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-notify --host-root .
else
worktree-maintenance-notify:
	@$(call require_worktree_pin,Meta/worktree-explicit/source/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-explicit/source exec cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-notify --host-root .
endif

.PHONY: worktree-maintenance-uninstall
worktree-maintenance-uninstall:
	@$(call require_worktree_pin,Meta/worktree-uninstall/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-uninstall exec http:chrono-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree host-maintenance-uninstall --host-root . --label-prefix org.trureturing.worktree-maintenance

.PHONY: worktree-historical
worktree-historical: export HISTORICAL_COMMIT := $(value COMMIT)
worktree-historical: export HISTORICAL_DESTINATION := $(value DEST)
worktree-historical:
	@test -n "$$HISTORICAL_DESTINATION" || { echo 'Set DEST to an unused worktree path' >&2; exit 64; }
	@$(call require_worktree_pin,.config/mise/conf.d/chrono-worktree.toml); mise exec http:chrono-worktree -- chrono-worktree checkout-detached --host-root . --commit "$$HISTORICAL_COMMIT" --path "$$HISTORICAL_DESTINATION"

ifeq ($(WORKTREE_PROTOCOL),legacy)
worktree-pending:
	@case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/worktree-pending/legacy; tool=http:chrono-worktree ;; \
	  *) profile=Meta/worktree-pending/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	esac; \
	$(call require_worktree_pin,$$profile/mise.toml); mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree agent-pending --host-root . --stale-key worktreeStaleHead \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude \
	  --tree-hint 'maintain: cd {path}; make worktree-checkpoint MESSAGE=FILE; release: make worktree-stale WORKTREE_PATH={path}; remove: make worktree-remove NAMES={name}' \
	  --incomplete-hint 'incomplete view: inspect unknown paths; maintain in the selected tree with make worktree-checkpoint MESSAGE=FILE; release with make worktree-stale WORKTREE_PATH=DIR; remove with make worktree-remove NAMES="DIR". Supply a supported session identity when unknown.'
else
worktree-pending:
	@case "$$(uname -s)/$$(uname -m)" in \
	  Linux/aarch64) profile=Meta/worktree-pending/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	  *) profile=Meta/worktree-pending; tool=http:chrono-worktree ;; \
	esac; $(call require_worktree_pin,$$profile/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree agent-pending --host-root "$$PWD" --stale-key worktreeStaleHead \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude \
	  --hint 'Maintain a reported path with make worktree-checkpoint MESSAGE=FILE. Release with make worktree-stale WORKTREE_PATH=DIR or remove with make worktree-remove NAMES=DIR.'
endif

worktree-checkpoint: export CHECKPOINT_MESSAGE := $(value MESSAGE)
worktree-publish worktree-finalize: export PUBLICATION_BRANCH := $(value HEAD)
worktree-publish: export PUBLICATION_COMMIT := $(if $(COMMIT),$(value COMMIT),HEAD)
worktree-finalize: export FINALIZATION_JOINED := $(if $(WRITERS_JOINED),$(value WRITERS_JOINED),0)
worktree-return worktree-stale: export STALE_PATH := $(value WORKTREE_PATH)

worktree_protocol = $(call require_worktree_pin,.config/mise/conf.d/chrono-worktree.toml); mise exec http:chrono-worktree -- chrono-worktree
ifneq ($(WORKTREE_PROTOCOL),legacy)
worktree_protocol = trap '$(MAKE) --no-print-directory worktree-pending >/dev/null || :' EXIT; $(call require_worktree_pin,.config/mise/conf.d/chrono-worktree.toml); mise exec http:chrono-worktree -- chrono-worktree
worktree-checkpoint:
	@$(worktree_protocol) checkpoint --host-root . --message-file "$$CHECKPOINT_MESSAGE"
worktree-publish:
	@$(worktree_protocol) publish --host-root . --branch "$$PUBLICATION_BRANCH" --commit "$$PUBLICATION_COMMIT"
worktree-finalize:
	@$(worktree_protocol) finalize --host-root . --branch "$$PUBLICATION_BRANCH" --writers-joined "$$FINALIZATION_JOINED"
else
checkpoint_pending = $(MAKE) --no-print-directory worktree-pending
worktree-checkpoint:
	@trap '$(checkpoint_pending) >/dev/null || :' EXIT; \
	case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/worktree-checkpoint/legacy; tool=http:chrono-worktree ;; \
	  *) profile=Meta/worktree-checkpoint/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	esac; \
	$(call require_worktree_pin,$$profile/mise.toml); mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree checkpoint --host-root . --message-file "$$CHECKPOINT_MESSAGE" --summary
publish_pending = $(MAKE) --no-print-directory worktree-pending
worktree-publish:
	@trap '$(publish_pending) >/dev/null || :' EXIT; \
	case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/worktree-publish/legacy; tool=http:chrono-worktree ;; \
	  *) profile=Meta/worktree-publish/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	esac; \
	$(call require_worktree_pin,$$profile/mise.toml); mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree publish --host-root . --branch "$$PUBLICATION_BRANCH" --commit "$$PUBLICATION_COMMIT" --summary
finalize_pending = $(MAKE) --no-print-directory worktree-pending
worktree-finalize:
	@test "$$FINALIZATION_JOINED" = 1 || { echo 'Host must join this task writers before finalization' >&2; exit 64; }; \
	trap '$(finalize_pending) >/dev/null || :' EXIT; \
	case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/worktree-finalize/legacy; tool=http:chrono-worktree ;; \
	  *) profile=Meta/worktree-finalize/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
	esac; \
	$(call require_worktree_pin,$$profile/mise.toml); mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree finalize --host-root . --branch "$$PUBLICATION_BRANCH" --writers-joined "$$FINALIZATION_JOINED" --summary
endif

ifeq ($(WORKTREE_PROTOCOL),legacy)
ifeq ($(filter Darwin/arm64 Linux/x86_64,$(shell uname -s)/$(shell uname -m)),)
worktree-return worktree-stale: worktree_protocol = $(call require_worktree_pin,Meta/worktree-stale/source/mise.toml); mise -C Meta/worktree-stale/source exec cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$(CURDIR)" chrono-worktree
endif
endif
worktree-return worktree-stale:
	@$(worktree_protocol) mark-stale --host-root . --path "$$STALE_PATH"

unexport NAMES
ifneq ($(filter worktree-clean,$(MAKECMDGOALS)),)
unexport BASE
endif
export WORKTREE_CLEAN_BASE WORKTREE_REMOVE_NAMES
worktree-clean: override WORKTREE_CLEAN_BASE := $(value BASE)
worktree-remove: override WORKTREE_REMOVE_NAMES := $(value NAMES)

ifeq ($(WORKTREE_CLEANUP),legacy)
worktree_remove = primary="$(CURDIR)"; if IFS= read -r -d '' entry < <(git worktree list --porcelain -z) && [[ "$$entry" == "worktree "* ]]; then primary=$${entry:9}; fi; \
      trap '$(MAKE) --no-print-directory -C "$$primary" worktree-pending >/dev/null || :' EXIT; case "$$(uname -s)/$$(uname -m)" in \
      Darwin/arm64|Linux/x86_64) profile=Meta/worktree-remove/legacy; tool=http:chrono-worktree ;; \
      *) profile=Meta/worktree-remove/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
    esac; $(call require_worktree_pin,$$profile/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree remove-named --legacy --host-root . --names "$$WORKTREE_REMOVE_NAMES" $(if $(filter command line,$(origin FORCE)),$(if $(filter 1,$(value FORCE)),$(if $(word 2,$(value FORCE)),,--force),)) --summary
worktree_sweep = primary="$(CURDIR)"; if IFS= read -r -d '' entry < <(git worktree list --porcelain -z) && [[ "$$entry" == "worktree "* ]]; then primary=$${entry:9}; fi; \
      trap '$(MAKE) --no-print-directory -C "$$primary" worktree-pending >/dev/null || :' EXIT; case "$$(uname -s)/$$(uname -m)" in \
      Darwin/arm64|Linux/x86_64) profile=Meta/worktree-sweep/legacy; tool=http:chrono-worktree ;; \
      *) profile=Meta/worktree-sweep/legacy/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
    esac; $(call require_worktree_pin,$$profile/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree sweep-expired --legacy --host-root . --base refs/remotes/origin/dev --report-base "$$WORKTREE_CLEAN_BASE" --summary
else
worktree_sweep = $(call require_worktree_pin,.config/mise/conf.d/chrono-worktree.toml); mise exec http:chrono-worktree -- chrono-worktree sweep-expired --host-root . --base "$$WORKTREE_CLEAN_BASE" --summary
worktree_remove = trap '$(MAKE) --no-print-directory worktree-pending >/dev/null || :' EXIT; case "$$(uname -s)/$$(uname -m)" in \
      Darwin/arm64|Linux/x86_64) profile=Meta/worktree-remove; tool=http:chrono-worktree ;; \
      *) profile=Meta/worktree-remove/source; tool=cargo:chrono-harness/chrono-harness-worktree ;; \
    esac; $(call require_worktree_pin,$$profile/mise.toml); MISE_ACTIVATE_AGGRESSIVE=1 mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-worktree remove-named --host-root . --names "$$WORKTREE_REMOVE_NAMES" --summary
endif
worktree-clean:
	@$(worktree_sweep)
worktree-remove:
	@$(worktree_remove)

.PHONY: contribution-queue
contribution-queue: export QUEUE_PR := $(value PR)
contribution-queue: export QUEUE_HELP := $(value HELP)
contribution-queue: export QUEUE_REPOSITORY := $(if $(value REPO),$(value REPO),the-omega-institute/trureturing)
contribution-queue:
	@case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/contribution-queue; tool=http:chrono-pr ;; \
	  *) profile=Meta/contribution-queue/source; tool=cargo:chrono-harness/chrono-harness-pr ;; \
	esac; \
	set -- --repo "$$QUEUE_REPOSITORY"; \
	if [ -n "$$QUEUE_PR" ]; then set -- "$$@" --pr "$$QUEUE_PR"; fi; \
	if [ "$$QUEUE_HELP" = 1 ]; then set -- --help; fi; \
	mise --quiet -C "$$profile" exec "$$tool" -- chrono-pr contribution-queue "$$@"

pr: pr-open

pr-open:
	@mise exec http:chrono-pr -- chrono-pr pr-open --config .chrono-harness/pr-open.json --resolve-head \
	  --head "$$HEAD" --message-file "$$MESSAGE" --watch-receipt $(if $(filter stdin,$(PR_WATCH_EVENTS)),,--subscribe) \
	  $(if $(filter 1,$(DRAFT)),--draft,$(if $(filter 1,$(AUTO_MERGE)),--auto-merge)) \
	  $${PR_OPEN_REPO:+--repository "$$PR_OPEN_REPO"} $${PR_OPEN_BASE:+--base "$$PR_OPEN_BASE"} \
	  $${PR_OPEN_TIMEOUT_SECONDS:+--api-timeout-seconds "$$PR_OPEN_TIMEOUT_SECONDS"} \
	  --timeout-seconds "$${WATCH_TIMEOUT_SECONDS:-$${PR_WATCH_TIMEOUT_SECONDS:-4200}}" \
	  --interval-seconds "$${WATCH_INTERVAL_SECONDS:-$${PR_WATCH_INTERVAL_SECONDS:-10}}"

pr-watch: export WATCH_PR_NUMBER := $(value PR)
pr-watch: export WATCH_EXPECTED_HEAD := $(value HEAD_SHA)
pr-watch: export WATCH_TIMEOUT := $(if $(WATCH_TIMEOUT_SECONDS),$(value WATCH_TIMEOUT_SECONDS),$(if $(PR_WATCH_TIMEOUT_SECONDS),$(value PR_WATCH_TIMEOUT_SECONDS),4200))
pr-watch: export WATCH_BASE := $(if $(PR_OPEN_BASE),$(value PR_OPEN_BASE),dev)
pr-watch: export WATCH_REPOSITORY := $(if $(PR_OPEN_REPO),$(value PR_OPEN_REPO),the-omega-institute/trureturing)
pr-watch: export WATCH_INTERVAL := $(if $(WATCH_INTERVAL_SECONDS),$(value WATCH_INTERVAL_SECONDS),$(if $(PR_WATCH_INTERVAL_SECONDS),$(value PR_WATCH_INTERVAL_SECONDS),10))
pr-watch: export WATCH_API_TIMEOUT := $(if $(PR_OPEN_TIMEOUT_SECONDS),$(value PR_OPEN_TIMEOUT_SECONDS),60)
ifeq ($(PR_WATCH_EVENTS),legacy)
pr-watch:
	@case "$$(uname -s)/$$(uname -m)" in \
	  Darwin/arm64|Linux/x86_64) profile=Meta/pr-watch; tool=http:chrono-pr ;; \
	  *) profile=Meta/pr-watch/source; tool=cargo:chrono-harness/chrono-harness-pr ;; \
	esac; \
	mise -C "$$profile" exec "$$tool" -- $(env_in_directory) "$(CURDIR)" chrono-pr pr-watch --legacy-receipt --pr "$$WATCH_PR_NUMBER" --head-sha "$$WATCH_EXPECTED_HEAD" --repository "$$WATCH_REPOSITORY" --base "$$WATCH_BASE" --timeout-seconds "$$WATCH_TIMEOUT" --api-timeout-seconds "$$WATCH_API_TIMEOUT" --interval-seconds "$$WATCH_INTERVAL"
else
pr-watch:
	@mise exec http:chrono-pr -- chrono-pr pr-watch --protected-receipt $(if $(filter stdin,$(PR_WATCH_EVENTS)),,--subscribe) --pr "$$WATCH_PR_NUMBER" --head-sha "$$WATCH_EXPECTED_HEAD" --repository "$$WATCH_REPOSITORY" --base "$$WATCH_BASE" --timeout-seconds "$$WATCH_TIMEOUT" --api-timeout-seconds "$$WATCH_API_TIMEOUT" --interval-seconds "$$WATCH_INTERVAL"
endif

gate: | $(if $(wildcard Meta/tools-release.json),install-tools)
gate:
	@$(admission_runner) MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate exec http:chrono-ci http:trureturing-ci-check http:trureturing-scribe-lean-inputs -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check local-gate "$$GATE_BASE" "$$GATE_PURPOSE"
gate: export GATE_BASE := $(value BASE)
gate: export GATE_PURPOSE := $(if $(PURPOSE),$(value PURPOSE),pull-request)

gate-plan:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-gate-plan exec http:chrono-ci http:trureturing-ci-check -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check local-plan "$$GATE_BASE" "$$GATE_PURPOSE"
gate-plan: export GATE_BASE := $(value BASE)
gate-plan: export GATE_PURPOSE := $(if $(PURPOSE),$(value PURPOSE),pull-request)

ci-unit: | $(if $(wildcard Meta/tools-release.json),install-tools)
ci-unit:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/local-ci-unit exec http:chrono-ci http:trureturing-ci-check -- $(env_in_directory) "$(CURDIR)" trureturing-ci-check local-unit "$$CI_UNIT"
ci-unit: export CI_UNIT := $(value UNIT)

compiled-judge-test:
	@test -s .config/mise/conf.d/compiled-judge.toml || { echo 'missing compiled-judge.toml' >&2; exit 2; }
	@test -s Meta/compiled-judge-test/mise.toml || { echo 'missing Meta/compiled-judge-test/mise.toml' >&2; exit 2; }
	@set -e; \
	  driver="$$(MISE_OVERRIDE_CONFIG_FILENAMES=compiled-judge.toml MISE_CEILING_PATHS="$(CURDIR)/.config/mise" \
	    mise -q -C "$(CURDIR)/.config/mise/conf.d" exec -- mise -q which trureturing-compiled-judge --tool http:trureturing-compiled-judge)"; \
	  runtime="$$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$(CURDIR)/Meta" \
	    mise -q -C "$(CURDIR)/Meta/compiled-judge-test" exec -- mise -q which trureturing-compiled-judge-runtime --tool http:trureturing-compiled-judge-runtime)"; \
	  PATH="$${driver%/*}:$$PATH" "$$runtime" --host-root "$(CURDIR)" --standalone

.PHONY: clean-all
clean-all: export HOST_CLEAN_REPOSITORY := $(if $(filter undefined,$(origin REPOSITORY)),$(CURDIR),$(value REPOSITORY))
clean-all: export HOST_CLEAN_BASE := $(value BASE)
clean-all: export HOST_CLEAN_FORCE := $(if $(filter undefined,$(origin FORCE)),0,$(value FORCE))
clean-all: export HOST_CLEAN_VERBOSE := $(if $(filter undefined,$(origin VERBOSE)),0,$(value VERBOSE))
clean-all: export HOST_CLEAN_AGE := $(if $(filter undefined,$(origin CLEAN_MIN_AGE_HOURS)),24,$(value CLEAN_MIN_AGE_HOURS))
clean-all: export HOST_CLEAN_CODEX := $(if $(filter undefined,$(origin CLEAN_CODEX_HOME)),$(or $(value CODEX_HOME),$(value HOME)/.codex),$(value CLEAN_CODEX_HOME))
clean-all: export HOST_CLEAN_SSHX := $(if $(filter undefined,$(origin CLEAN_SSHX_HOME)),$(or $(value SSHX_HOME),$(value HOME)/.sshx),$(value CLEAN_SSHX_HOME))
clean-all: export HOST_CLEAN_TMP := $(value CLEAN_TMP_ROOT)
clean-all:
	@args=(clean --repository "$$HOST_CLEAN_REPOSITORY" --base "$$HOST_CLEAN_BASE" --min-age-hours "$$HOST_CLEAN_AGE"); \
	case "$$HOST_CLEAN_FORCE" in 0) ;; 1) args+=(--delete);; *) echo 'FORCE must be 0 or 1' >&2; exit 64;; esac; \
	case "$$HOST_CLEAN_VERBOSE" in 0) ;; 1) args+=(--verbose);; *) echo 'VERBOSE must be 0 or 1' >&2; exit 64;; esac; \
	args+=(--codex-home "$$HOST_CLEAN_CODEX"); \
	args+=(--sshx-home "$$HOST_CLEAN_SSHX"); \
	if test -n "$$HOST_CLEAN_TMP"; then args+=(--tmp-root "$$HOST_CLEAN_TMP"); fi; \
	exec mise --quiet -C Meta/host-clean-all exec http:trureturing-host-cleanup cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$$PWD" trureturing-host-cleanup "$${args[@]}"

clean_lanes_worktree = mise --quiet -C Meta/clean-lanes exec cargo:chrono-harness/chrono-harness-worktree -- $(env_in_directory) "$$PWD" chrono-worktree

.PHONY: clean-lanes
clean-lanes: export CLEAN_LANES_BASE := $(value BASE)
clean-lanes: export CLEAN_LANES_FORCE := $(if $(filter command line,$(origin FORCE)),$(value FORCE),0)
clean-lanes:
	@test -s Meta/clean-lanes/mise.toml || { echo 'missing Meta/clean-lanes/mise.toml' >&2; exit 2; }; \
	args=(clean-lanes --host-root . --base refs/remotes/origin/dev --report-base "$$CLEAN_LANES_BASE"); \
	case "$$CLEAN_LANES_FORCE" in 0) ;; 1) args+=(--force);; *) echo 'FORCE must be 0 or 1' >&2; exit 2;; esac; \
	status=0; $(clean_lanes_worktree) "$${args[@]}" || status=$$?; \
	$(clean_lanes_worktree) agent-pending --host-root . --stale-key worktreeStaleHead \
	  --identity-env WORKTREE_AGENT_ID --identity-env CODEX_THREAD_ID=codex --identity-env CODEX_SESSION_ID=codex --identity-env CLAUDE_CODE_SESSION_ID=claude \
	  --tree-hint 'maintain: cd {path}; make worktree-checkpoint MESSAGE=FILE; release: make worktree-stale WORKTREE_PATH={path}; remove: make worktree-remove NAMES={name}' \
	  --incomplete-hint 'incomplete view: inspect unknown paths; maintain in the selected tree with make worktree-checkpoint MESSAGE=FILE; release with make worktree-stale WORKTREE_PATH=DIR; remove with make worktree-remove NAMES="DIR". Supply a supported session identity when unknown.' >/dev/null || :; \
	exit "$$status"

# Freeze a research module and publish its deposit to the selected branch.
.PHONY: research-deposit
research-deposit: export RESEARCH_MODULE := $(value RESEARCH_MODULE)
research-deposit: export RESEARCH_BRANCH := $(value RESEARCH_BRANCH)
research-deposit: export RESEARCH_TITLE := $(value RESEARCH_TITLE)
research-deposit: export RESEARCH_TRAILER := $(value RESEARCH_TRAILER)
research-deposit:
	@MISE_ACTIVATE_AGGRESSIVE=1 mise --quiet -C Meta/research-deposit exec http:trureturing-research-deposit -- $(env_in_directory) "$(CURDIR)" trureturing-research-deposit "$(CURDIR)" "$$RESEARCH_MODULE" "$$RESEARCH_BRANCH" "$$RESEARCH_TITLE" "$$RESEARCH_TRAILER"

# Re-emit a prose-only correction and amend the unpublished research deposit.
.PHONY: research-amend
research-amend:
	@test -s Meta/research-amend/mise.toml || { echo 'missing Meta/research-amend/mise.toml' >&2; exit 2; }
	@set -e; amend="$$(MISE_CEILING_PATHS="$(CURDIR)/Meta" MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml \
	  mise -q -C Meta/research-amend exec -- mise -q which trureturing-research-amend --tool http:trureturing-research-amend)"; \
	  exec "$$amend" "$(CURDIR)"
