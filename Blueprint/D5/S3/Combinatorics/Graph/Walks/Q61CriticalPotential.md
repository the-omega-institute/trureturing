# Critical potentials for physical marked returns

## Abstract

Critical min-plus dual, physical horizon bounds and compact tight uncut paths.

Meyerovitch and Young's equation (6) uses a preselected legal Alice word and Bob's minimum payoff with both endpoints free. Section 19 of the theory develops the critical potential for exact two-state min-plus returns, a dependency of the signed interval-exchange argument in §20. https://arxiv.org/html/2603.21449v1#S4.E6 https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 https://github.com/the-omega-institute/trureturing-source-theories/pull/64 https://github.com/the-omega-institute/trureturing-source-theories/pull/65

**Theorem 1.1 (The actual center gain includes clipping loss).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.step_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.step_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a label s from a centered two-score input with signed difference x, the gain is τₛ minus half the distance to the closed zero-penalty interval Iₛ.

**Theorem 1.2 (Every word gain is half-Lipschitz).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.wordGain_half_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.wordGain_half_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting the same word at (x/2,−x/2) and (y/2,−y/2), the centers after the word differ by at most |x−y|/2.

**Theorem 1.3 (Centered gains and zero-start free-endpoint payoffs).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.virtual_start_error`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.virtual_start_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume R ≥ 0 and every phase map preserves [−R,R]. For any real x and word w, its center gain G_w(x) satisfies W(w) − |x|/2 ≤ G_w(x) ≤ W(w) + (R+|x|)/2, where W(w) is the zero-start free-endpoint payoff.

**Theorem 1.4 (The supremum of word excesses is a Bellman subsolution).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.potential_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.potential_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an invariant strip [−R,R] with R ≥ 0, suppose W(w) ≤ cℓ(w) for every word. The potential H(x) = sup_w (G_w(x) − cℓ(w)) includes the empty word, takes values in [0,R] on the strip, is globally half-Lipschitz and satisfies G_s(x) + H(f_s(x)) ≤ cℓₛ + H(x) for every label and strip input.

**Theorem 1.5 (Repetition removes the bounded telescoping error).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.payoff_le_of_bounded_subsolution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.payoff_le_of_bounded_subsolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a Bellman subsolution of bounded oscillation on the invariant strip, telescoping bounds each payoff with the oscillation as an additive error. Superadditivity under repetition gives W(w) ≤ cℓ(w) for every word.

**Theorem 1.6 (Half-Lipschitz feasibility is equivalent to all word bounds).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For R ≥ 0 and an invariant strip, a globally half-Lipschitz Bellman subsolution at c exists exactly when W(w) ≤ cℓ(w) for every word.

**Theorem 1.7 (The least feasible coefficient is attained).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.critical_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.critical_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the durations are positive and the nonempty-word rate set is nonempty and bounded above, its supremum is the least feasible coefficient of the half-Lipschitz Bellman inequalities on the invariant strip.

**Theorem 1.8 (A closed uncut guard gives the full center increment).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.uncut_step_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.uncut_step_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in Iₛ, including its endpoints, gives G_s(x) = τₛ.

**Theorem 1.9 (Compactness gives tight uncut words at every depth).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.tight_uncut_at_every_depth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.tight_uncut_at_every_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite labels, an invariant strip with R ≥ 0, a continuous subsolution of oscillation at most R and durations bounded above by L > 0, assume NearOptimalUncut. For every N and ε > 0 there is a word w of at least N labels with an uncut start x in the strip and G_w(x) − cℓ(w) ≥ −εℓ(w). All successive phases stay in the strip and each input lies in its closed guard. At every depth a finite union of compact uncut start sets then yields a word and start with zero total Bellman slack.

**Theorem 1.10 (An infinite tight uncut path retains actual labels).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.infinite_tight_uncut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.infinite_tight_uncut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same invariant strip, finite labels, upper duration bound and NearOptimalUncut hypothesis, a half-Lipschitz subsolution gives an infinite sequence of phases xₙ and original labels sₙ. Nested nonempty compact start sets and finiteness of labels give xₙ ∈ [−R,R] ∩ Iₛₙ, xₙ₊₁ = fₛₙ(xₙ), and τₛₙ − cℓₛₙ = H(xₙ) − H(xₙ₊₁) for every n.

**Theorem 1.11 (Exact reduction preserves the capped physical rate set).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.returnRates_eq_capped`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.returnRates_eq_capped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each label is an actual P-to-P walk of length at most the cap, with its sole mark at the closing edge. If marked edges carry wrapped return matrices and target P, the exact compressed products with their original edge counts give precisely the capped physical free-endpoint rates.

**Theorem 1.12 (The full capped return family has the critical dual).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite edges, a positive-return witness, and original wrapped closing matrices targeting P, use D = intermarkCap(length(d.word), kStar(d,B)). The supremum Vcrit of the rewarded capped rates is the least half-Lipschitz Bellman-feasible coefficient on [−2,2] for the full return family.

**Theorem 1.13 (Near-optimal uncut physical returns give an infinite critical path).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_uncut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_uncut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the physical critical dual hypotheses, require NearOptimalUncut at Vcrit for the full capped return labels with their actual durations and strip [−2,2]. Then there exist a half-Lipschitz critical subsolution and an infinite path of phases and actual return labels satisfying the closed guards, the exact phase updates and τₛ − Vcrit ℓₛ = H(x) − H(f_s(x)) at every step.

**Theorem 1.14 (The critical coefficient is the least uniform physical horizon slope).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_horizon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_horizon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite edges, a positive-return witness, within-row difference bound B, nonincreasing unrewarded mean, all marks targeting P and positive reward e, the same capped-rate supremum is the least c admitting a constant C with W(u) ≤ c·length(u) + C for every original legal horizon walk u, with arbitrary Alice endpoints and zero-start free-endpoint Bob payoff. The proof supplies C = e + 4B/3 at the critical coefficient.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.critical_dual`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_dual`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_horizon`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.full_return_critical_uncut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.infinite_tight_uncut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.payoff_le_of_bounded_subsolution`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.potential_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.returnRates_eq_capped`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.step_gain`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.tight_uncut_at_every_depth`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.uncut_step_gain`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.virtual_start_error`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential.wordGain_half_lipschitz`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState](Q61ExactMarkedTwoState.md)
