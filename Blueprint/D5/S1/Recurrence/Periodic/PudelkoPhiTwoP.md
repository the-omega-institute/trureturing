# Periods of the alternating prime cyclotomic recurrence

## Abstract

The exact number of cyclic period classes of the alternating cyclotomic recurrence.

Write Nat for the natural numbers and AddCommGroupType for a type with an additive commutative group instance. Nonzero p corresponds to the NeZero instance. For a solution a, evaluation a(n) means evaluation of its underlying sequence. The function card denotes Nat.card, and quotient uses the indicated setoid.

**Definition 1.1 (The literal alternating recurrence).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType, a \in \mathbb{N} \to A,\; (\operatorname{IsSolution}\left(p, a\right)) \iff (\forall n \in \mathbb{N},\; \sum_{i \in \operatorname{range}\left(p\right)} \operatorname{zsmul}\left((-1)^{i}, \operatorname{eval}\left(a, n + i\right)\right) = 0)$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.IsSolution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Here zsmul denotes integer scalar multiplication. The summand is the integer scalar ((-1)^i) times a(n+i), for i from zero through p-1. The finite sum vanishes at every n, giving the characteristic polynomial with alternating signs.

**Definition 1.2 (The set of solutions).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; \operatorname{Solutions}\left(p, A\right) = \{a \in \mathbb{N} \to A \mid \operatorname{IsSolution}\left(p, a\right)\}$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.Solutions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The subtype consists of exactly the full sequences satisfying the alternating recurrence.

**Definition 1.3 (All freely chosen initial vectors).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\operatorname{initialValues}\left(p, A\right) : \operatorname{Solutions}\left(p, A\right) \sim \operatorname{Fin}\left(p - 1\right) \to A)$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.initialValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The equivalence uses a sign twist and fills the single dependent coordinate of a zero-sum word. Its inverse constructs the original solution for each freely chosen initial vector.

**Theorem 1.4 (The original initial coordinates).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\forall a \in \operatorname{Solutions}\left(p, A\right), i \in \operatorname{Fin}\left(p - 1\right),\; \operatorname{initialValues}\left(a, i\right) = \operatorname{eval}\left(a, \operatorname{val}\left(i\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.initialValues_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The equivalence evaluates the original sequence at the initial index.

**Definition 1.5 (Advancing actual time).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType, k \in \mathbb{N}, a \in \operatorname{Solutions}\left(p, A\right), n \in \mathbb{N},\; \operatorname{eval}\left(\operatorname{shift}\left(k, a\right), n\right) = \operatorname{eval}\left(a, n + k\right)$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.shift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Translation preserves the recurrence because the recurrence holds in every window.

**Theorem 1.6 (Pure periodicity from index zero).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\forall a \in \operatorname{Solutions}\left(p, A\right),\; \operatorname{Periodic}\left(a, (2) \cdot (p)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.solution_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The sign twist converts the vanishing alternating window sum to a vanishing ordinary window sum. Subtracting consecutive windows makes the twisted sequence p-periodic. The original sequence is consequently 2p-periodic.

**Definition 1.7 (The recurrence period relation).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\operatorname{periodSetoid}\left(p, A\right) = \operatorname{comap}\left(\operatorname{orbitRel}\left(\operatorname{ZMod}\left(2\right) \times \operatorname{ZMod}\left(p\right), \operatorname{Words}\left(p, A\right)\right), \operatorname{solutionWords}\left(p, A\right)\right))$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Words(p,A) consists of residue-indexed zero-sum words. The equivalence solutionWords takes the sign-twisted sequence on residues. The action of (e,t) multiplies by the sign of e and translates indices by t. The setoid pulls its orbit relation back along this equivalence.

**Theorem 1.8 (Equivalence with actual time shifts).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies ((\operatorname{Coprime}\left(2, p\right)) \implies (\forall a \in \operatorname{Solutions}\left(p, A\right), b \in \operatorname{Solutions}\left(p, A\right),\; (\operatorname{related}\left(\operatorname{periodSetoid}\left(p, A\right), a, b\right)) \iff (\exists k \in \mathbb{N},\; \operatorname{shift}\left(k, a\right) = b)))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Chinese remaindering shows that every signed rotation is realized by an actual shift when two and p are coprime.

**Definition 1.9 (The quotient of solutions).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\operatorname{Periods}\left(p, A\right) = \operatorname{quotient}\left(\operatorname{Solutions}\left(p, A\right), \operatorname{periodSetoid}\left(p, A\right)\right))$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.Periods` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Each quotient element represents one period class.

**Definition 1.10 (Least positive period).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType, a \in \operatorname{Solutions}\left(p, A\right),\; \operatorname{leastPeriod}\left(a\right) = \operatorname{minimalPeriod}\left(\operatorname{shift}\left(1\right), a\right)$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Mathlib minimalPeriod of the one-step shift is used. When p is nonzero the sequence has a positive period.

**Theorem 1.11 (Characterization of every period).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType, a \in \operatorname{Solutions}\left(p, A\right), k \in \mathbb{N},\; (\operatorname{leastPeriod}\left(a\right) \mid k) \iff (\operatorname{Periodic}\left(a, k\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod_dvd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

A shift fixes a solution exactly when its offset is a period of the underlying sequence.

**Theorem 1.12 (Positive least period).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies (\forall a \in \operatorname{Solutions}\left(p, A\right),\; 0 < \operatorname{leastPeriod}\left(a\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The period 2p is positive.

**Theorem 1.13 (Cyclic shifts of the actual least blocks).**

$$\forall p \in \mathbb{N}, A \in AddCommGroupType,\; (0 < p) \implies ((\operatorname{Coprime}\left(2, p\right)) \implies (\forall a \in \operatorname{Solutions}\left(p, A\right), b \in \operatorname{Solutions}\left(p, A\right),\; (\operatorname{related}\left(\operatorname{periodSetoid}\left(p, A\right), a, b\right)) \iff ((\operatorname{leastPeriod}\left(a\right) = \operatorname{leastPeriod}\left(b\right)) \land (\exists k \in \mathbb{N},\; (k < \operatorname{leastPeriod}\left(a\right)) \land (\forall n \in \mathbb{N},\; (n < \operatorname{leastPeriod}\left(a\right)) \implies (\operatorname{eval}\left(b, n\right) = \operatorname{eval}\left(a, \operatorname{mod}\left(n + k, \operatorname{leastPeriod}\left(a\right)\right)\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid_iff_cyclicBlock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

Advancing an already purely periodic sequence preserves its least period. Equality of the two cyclic blocks then extends to every index by least periodicity. This identifies the quotient with the distinct period words over all initial vectors.

**Definition 1.14 (Counting recurrence period classes).**

$$\forall p \in \mathbb{N}, m \in \mathbb{N},\; (\operatorname{Prime}\left(p\right)) \implies (\operatorname{periodCount}\left(p, m\right) = \operatorname{card}\left(\operatorname{Periods}\left(p, \operatorname{ZMod}\left(m\right)\right)\right))$$

*Formalization.* `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The proof of primality supplies the nonzero instance for p. The cardinality counts the quotient of all actual solutions modulo m.

**Theorem 1.15 (Uniform count for Conjecture 2).**

$$\forall p \in \mathbb{N}, m \in \mathbb{N},\; (((\operatorname{Prime}\left(p\right)) \land (\operatorname{Odd}\left(p\right))) \land (0 < m)) \implies (((2) \cdot (p)) \cdot (\operatorname{periodCount}\left(p, m\right)) = m^{(p - 1)} + (p - 1) \cdot (1 + \operatorname{gcd}\left(p, m\right)) + \operatorname{gcd}\left(2, m\right)^{(p - 1)})$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two` (`✓ std3`). ∎

*Resolves.* `Problems/pudelko-phi2p-period-count` (proved) by `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"pudelko-phi2p-period-count","declaration_gid":"D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The identity fixes all m^(p-1) words. Every nonidentity pure rotation fixes exactly gcd(p,m) constant zero-sum words. Negation fixes gcd(2,m)^(p-1) words. A nontrivial rotation composed with negation fixes only zero. The finite additive-action orbit count formula applied to these four classes gives the equality, also for the zero ring modulo one.

**Theorem 1.16 (The four divisibility cases of equation (5)).**

$$\forall p \in \mathbb{N}, m \in \mathbb{N},\; (((\operatorname{Prime}\left(p\right)) \land (\operatorname{Odd}\left(p\right))) \land (0 < m)) \implies (\operatorname{rat}\left(\operatorname{periodCount}\left(p, m\right)\right) = \operatorname{if}\left(p \mid m, \operatorname{if}\left(2 \mid m, \frac{m^{(p - 1)} - 2^{(p - 1)} - p + 1}{(2) \cdot (p)} + 1 + \frac{p - 1}{2} + \frac{2^{(p - 1)} - 1}{p}, \frac{m^{(p - 1)} - p}{(2) \cdot (p)} + 1 + \frac{p - 1}{2}\right), \operatorname{if}\left(2 \mid m, \frac{m^{(p - 1)} - 2^{(p - 1)}}{(2) \cdot (p)} + 1 + \frac{2^{(p - 1)} - 1}{p}, \frac{m^{(p - 1)} - 1}{(2) \cdot (p)} + 1\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.equation_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marc T. Pudelko (2025). *Modular Periodicity of Random Initialized Recurrences*. URL: <https://arxiv.org/abs/2510.24882v5>.

*Commentary.*

The function if selects its second argument when the condition holds and its third otherwise. All arithmetic on the right is rational, with m and p coerced. The worked example in the paper selects the joint row when both divisibilities hold. The first and second rows apply exclusively and the fourth covers moduli coprime to both.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.IsSolution`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.Periods`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.Solutions`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.conjecture_two`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.equation_five`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.initialValues`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.initialValues_apply`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod_dvd_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.leastPeriod_pos`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodCount`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.periodSetoid_iff_cyclicBlock`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.shift`
- Truth anchor: `D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.solution_periodic`
