---
name: premise-reduction
description: Take a model with an explicit list of inputs (premises, modelling choices, parameters) and try, one input at a time, to make it a consequence of the others; classify each attempt as derived, equivalent rewording, absorbed or not derived, and fix its boundary with counter-models. Use when asked to reduce, explain or justify a model's assumptions.
---

# Premise Reduction

## Install

This repository copy is the single source of truth for `skills/premise-reduction/`; the repository's skill discovery links point here, and any other installed copy is a projection of it.

## Scope and authority

This file packages one research procedure; it has no authority of its own. `CLAUDE.md` and `docs/develop/spec/golden-ledger-repo-spec.md` win on any conflict. It does not restate rules it relies on; read them first:

- §2.7: pre-registration of success and refutation criteria, and the budget envelope used in the stopping rule.
- §2.9: measured versus unknown; no hedged wording in place of a reading.
- §2.10: keep results, not process.
- §2.11: relation-first research, reuse before work, paired instances, analogy checks.
- §2.12: models may start from explicit premises; mathematics is tested by proof, physics by observable consequences.
- §3.10: the strongest correct statement.

Candidate selection and settlement of a research unit belong to [autonomous-research](../autonomous-research/SKILL.md). Clause inventories, exact Lean applications and the plain answer belong to [formal-thinking-and-answer](../formal-thinking-and-answer/SKILL.md). New admissible Lean follows `CLAUDE.md` §3 and the repository's formalization skill. This skill adds only the per-premise procedure below.

## One step: attack one input

1. **Fix the question.** List the model's current inputs, one sentence each, with the file and line where each is stated. Name the one input under attack and the inputs that may be used. Before working, write what would count as each of the four outcomes in step 7.
2. **Read the source first.** Quote the exact statement with file and line. Search what the repository already proves or computes (§2.11, §3.1). Reuse it; do not recompute or re-verify existing results.
3. **Find what is forced.** Use arguments that leave no choice: symmetry (fixed points, orbits, stabilisers), counting (Euler characteristic, dimension, character or trace counts), divisibility and parity, exhaustive classification of a finite list. Write each forced piece as a separate small claim with its own proof.
4. **Parametrise what is left.** Reduce the remaining freedom to the smallest explicit family: one constant, one group, one finite table. Prove the family is complete: every object satisfying the forced conditions is in it. The input under attack now reads "this parameter has this value".
5. **Characterise the chosen value several ways.** Look for independent properties that each single it out inside the family: minimality, naturality under a stated group, completeness (nothing left unreachable), integrality. Prove them equivalent, or prove each separately. Also look for impossibility statements: which structure alone cannot produce the choice, for example a symmetry argument showing that no canonical choice exists without extra structure. State the class of candidates each uniqueness or impossibility statement covers, for example rules given by a rational formula versus all equivariant rules, and try to break the statement with a candidate outside the obvious class before writing it down. A characterisation that holds only in a range is stated with that range.
6. **Fix the boundary with counter-models.** For every premise one would like to drop, build an explicit model that satisfies the other conditions and violates the conclusion. To claim two premises are independent, give one counter-model in each direction. Test each alternative value in the family and show concretely where it fails.
7. **Classify the outcome.** Exactly one of:
   - **Derived:** the input count drops by one.
   - **Equivalent rewording:** the count is unchanged; list the equivalent wordings.
   - **Absorbed:** it is an instance of another input; name that input and say whether this is a literal consequence or a carried-over application.
   - **Not derived:** state the smallest remaining reading and label it as a reading.

   A numerical coincidence, two different objects that share a number or a name, and freedom of notation are not derivations. When two items remain not derived, test whether each determines the other inside the family; if so, they are one remaining item and are reported as one.
8. **Check robustness.** List the choices the conclusion depends on: coordinates, quadratic form, normalisation, the rule characterised in step 5. Change each one and report whether the conclusion survives. A conclusion that depends on a choice inherits that choice as an input.
9. **Keep evidence tiers apart.** Kernel-verified Lean statement; written proof with source; hand derivation; modelling convention; open. Never promote a tier. A literature result names its source and says whether the original was checked in this pass.
10. **Verify only what is new, exactly.** Write the expected result before running. Use exact integer or rational arithmetic and an algorithm different from the one used in the derivation; for an inverse map, run it forwards and backwards. State the range checked. Report failures and wrong guesses as they are, and correct the text that relied on them. Scripts and data follow §2.10.
11. **Record the result, not the process.** Use one small tracked item per conclusion in the existing preregistration issue or research-line record. Put the result first, then the numbered claims, what was not derived, whether the input count changed, the evidence tier, and acceptance checkboxes for the source text. Cross-link related items, update earlier items that the new result corrects, and read back what was written.
12. **Report in plain language.** Lead with whether the step was derived. Give the input count before and after. Name what is still not derived. Give one checkable example for each abstract claim.

A schematic example of step 4: a recursion fixed by symmetry up to one free constant; the input under attack becomes "the constant equals this value", and step 5 looks for properties that single that value out.

## Stopping rule

Stop a step when its outcome is classified under step 7 and its boundary is fixed under step 6. A further attempt on the same input needs a new structure or a new source, not more of the same computation (§2.7 budget envelope). Then pick the next input or report the remaining list.
