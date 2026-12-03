---
name: omega-math-migration
description: Port existing trureturing Lean formalizations to Omega mathematics, migrate their D5 callers, and check strict replay and correspondence with the default Mathlib publication.
---

# Strict Omega Math migration

Work in a linked worktree on a coherent group of existing declarations. Read `CLAUDE.md` §3.2 and the library guide before choosing where to put a proof. Read the frozen-state rules in spec A14 before changing a frozen declaration. [Library guide](../../src/README.md) · [Repository specification](../../docs/develop/spec/golden-ledger-repo-spec.md)

**Choose the backend with the consumer.** Normal publication uses pinned Mathlib. `OmegaMathlib` provides its checked strict subset and `OmegaMath` holds project mathematics. Consumers using their common interface build on both backends by default. Check the consumer’s transitive dependencies before choosing a backend. A pure Mathlib module uses its native imports and omits both `OmegaBuild.Commands` and `compile_only_with_mathlib`. A public re-export of Omega declarations is part of the downstream interface. An Omega consumer needing an official-only interface can import `OmegaBuild.Commands`, write `compile_only_with_mathlib` after the imports, and use Mathlib directly. Every importer inherits the choice. Continue with the strict port below when strict support is the goal. [Compiled examples](../../src/README.md#选择编译后端)

1. Fix a baseline commit. Read the old statements, hypotheses, types, definitions and consumers. Record the target declarations and their correspondence in the PR. Prefer a group whose prerequisites and callers can migrate together.
2. Reuse the declarations of the pinned OmegaMath release. Contribute ports and reusable mathematics that build with the independent Omega foundations to the upstream OmegaMath repository. Place proofs that need Mathlib in the host’s D5 tree. In the upstream OmegaMath checkout, put a pinned Lean Init port under `strict/OmegaInit/`, a pinned Mathlib port under `strict/OmegaMathlib/`, and project mathematics under `src/OmegaMath/`. Use `module` and `prelude`. A port follows the upstream declaration name and defining module. Run `python3 src/OmegaChecks/portable.py --regenerate-facades` to derive its official imports and aliases. Keep D5 identifiers, paths, GIDs, links and migration notes on the consumer side, including all prose and comments.
3. For a claimed Mathlib counterpart, name the pinned declaration. Commit a Lean correspondence proof in a mixed check or with an existing mixed consumer. Use pointwise equality for operations, iff for predicates, and inverses or explicit image hypotheses for carrier changes. Transport the original hypotheses and conclusion, including side conditions, when the statement changes. For an original construction, name the intended specification and prove the laws used by the consumer. Record the exact gaps and scope of each correspondence. [Mixed natural-number example](https://github.com/the-omega-institute/omegamath/blob/dev/src/OmegaChecks/NatCorrespondence.lean) If a proof uses preimages for arbitrary elements of the target, show that each has a preimage. When it proceeds by another route, such as continuity on a dense image, verify the extension theorem’s hypotheses. Record the equality used by the port and by the consumer, and test an input that distinguishes them when coverage is in doubt. [Mathematical and backend fidelity](../../docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity)
4. Edit the original D5 owners to use the strict types and proofs. Update callers, Scribe and Reg where their Lean-facing interfaces change. Keep any compatibility adapters with their mixed consumers. Record partial ports and exact missing prerequisites in the PR.
5. In the pinned OmegaMath checkout, replay the strict library closure with `lake test -- <strict-modules>` and require zero axioms. In the trureturing checkout, use the fixed baseline from step 1 to run the consumer check shown below. It selects affected D5 and Reg consumers, checks inherited exclusions and compares the exports of dual-built modules. Take the scoped D5 report on the default official build. Verify the official dependencies of each frozen consumer and its paired `strict_omega` measurement where the strict comparison ran. Use the canonical `ledger-align --selector` writer for changed frozen pins, then use `--refresh-annotations` with the same selector and report to record the dependency measurement. For an unchanged pin, apply the refresh directly. Build affected callers and run applicable repository checks.
6. Check the library source and its guide for D5 references. Report the exact audited scope, semantic comparison, frozen state changes and outstanding work in a focused PR to `dev`. Use PR checks at the published head as the integration result.

Set `base` to the baseline commit. Stage any new sources so Git includes them in the changed paths.

```sh
changed_paths=$(mktemp)
git diff --no-renames --name-only -z "$base" -- > "$changed_paths"
python3 .github/scripts/omega-consumer.py --base "$base" --changed "$changed_paths"
make lean LEAN_TARGETS="D5.Owner"
make lean-report-scoped LEAN_TARGETS="D5.Owner"
cd .lake/packages/omegamath
lake test -- OmegaMath.Topic
rg -n '\bD5\b' strict src/OmegaInit src/OmegaMathlib src/OmegaMath
```

The search should produce no matches. Record the Lean correspondence declarations and build targets alongside kernel replay and the scoped dependency report.
