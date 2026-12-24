# Classification of Reading Sequences in a Base Above One

## Abstract

In a base above one, a sequence of floor readings, any two of which come from a common number, is the reading sequence of one number or a limit of reading sequences from the left.

**Definition 1.1 (Reading sequence).**

$$\operatorname{read}\left(x\right)_{l}=\lfloor\beta^{l} x\rfloor$$

*Formalization.* `D5/S3/Observer/GoldenCoding/BaseReadingSequences.readingSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The base β and the number x are nonnegative real numbers and the level l is a natural number. The number ⌊β^l·x⌋ is the reading of x at level l. For β > 0 it equals n exactly when x lies in the cell [n/β^l, (n+1)/β^l), which contains its left end and not its right end. The base β is fixed and is left out of the notation.

**Definition 1.2 (Pairwise consistency).**

$$\operatorname{PairwiseConsistent}\left(n\right) \iff \forall k, l, \exists y \geq 0, \operatorname{read}\left(y\right)_{k}=n_{k} \land \operatorname{read}\left(y\right)_{l}=n_{l}$$

*Formalization.* `D5/S3/Observer/GoldenCoding/BaseReadingSequences.PairwiseConsistent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sequence n takes natural numbers as values. The number y may depend on the two levels. Asking this only for consecutive levels is weaker. In the golden base φ, a sequence that starts 0, 1, 3 can satisfy the condition at levels 0 and 1 and at levels 1 and 2, but not at levels 0 and 2: the first reading requires y < 1 and the third requires y ≥ 3/φ², which is larger than 1.

**Definition 1.3 (Left reading sequence).**

$$\operatorname{left}\left(x\right)_{l}=\operatorname{ceil}\left(\beta^{l} x\right)-1$$

*Formalization.* `D5/S3/Observer/GoldenCoding/BaseReadingSequences.leftReadingSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here ceil(t) is the least natural number that is at least t. Subtraction is taken in the natural numbers, so the entry is 0 when β^l·x = 0. If β^l·x is a positive natural number, the entry is one less than the reading of x. If β^l·x is not a natural number, the entry equals the reading.

**Definition 1.4 (Lowered reading sequence).**

$$\begin{aligned}\operatorname{lowered}\left(l, m\right)_{l}=m-1,\\\operatorname{lowered}\left(l, m\right)_{k}=\operatorname{read}\left(m/\beta^{l}\right)_{k} (k \neq l)\end{aligned}$$

*Formalization.* `D5/S3/Observer/GoldenCoding/BaseReadingSequences.loweredReadingSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For β > 0 the reading sequence of m/β^l has the entry m at level l. The lowered sequence replaces this one entry by m−1 and keeps all others. For m = 0 the subtraction gives 0 and nothing changes.

**Theorem 1.5 (Readings just to the left of a number).**

$$\forall \beta, x, k, \exists U \in \mathcal{N}(x), \forall y \in U, y < x \Rightarrow \operatorname{read}\left(y\right)_{k}=\operatorname{left}\left(x\right)_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/GoldenCoding/BaseReadingSequences.eventually_reading_eq_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here β, x and y are nonnegative real numbers, k is a natural number and U is a neighbourhood of x. No condition on β is needed. For x = 0 there is no y < x and the statement is empty. For x > 0, intersecting finitely many neighbourhoods shows that every finite part of left(x) is read off all numbers just to the left of x.

If β^k·x > 0, then left(x) at level k is the largest natural number c with c < β^k·x, and β^k·x ≤ c+1. By continuity c < β^k·y < c+1 for all y < x close to x. Mathlib has the corresponding left limit of the integer-valued floor, under the name tendsto_floor_left_pure_ceil_sub_one.

**Theorem 1.6 (Classification for every base above one).**

$$\begin{aligned}\operatorname{Grid}\left(x\right) :\Leftrightarrow \exists l, m \in \mathbb{N}, \beta^{l} x=m\\\forall \beta > 1,\\(\forall x, \operatorname{PairwiseConsistent}\left(\operatorname{read}\left(x\right)\right)) \land\\(\forall x > 0, \operatorname{PairwiseConsistent}\left(\operatorname{left}\left(x\right)\right)) \land\\(\forall x > 0, \operatorname{Grid}\left(x\right) \Rightarrow \forall y, \operatorname{read}\left(y\right) \neq \operatorname{left}\left(x\right)) \land\\\forall n, \operatorname{PairwiseConsistent}\left(n\right) \Rightarrow\\((\exists! x, \operatorname{read}\left(x\right)=n) \land \neg(\exists x, x > 0 \land \operatorname{Grid}\left(x\right) \land \operatorname{left}\left(x\right)=n)) \lor\\((\exists! x, x > 0 \land \operatorname{Grid}\left(x\right) \land \operatorname{left}\left(x\right)=n) \land \neg(\exists x, \operatorname{read}\left(x\right)=n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/GoldenCoding/BaseReadingSequences.pairwiseConsistent_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numbers x and y are nonnegative real numbers and n is a sequence of natural numbers. Grid(x) means that β^l·x is a natural number for some level l. Integer bases are included.

If n is pairwise consistent, the left end of every cell n(k)/β^k is at most the right end of every other. The supremum x of the left ends therefore satisfies n(l) ≤ β^l·x ≤ n(l)+1 at every level. The powers of β are unbounded, so only one number satisfies all these inequalities.

If the right-hand inequality is strict at every level, n is the reading sequence of x. Otherwise β^l·x = n(l)+1 at some level l. A number y that realises the entries at levels k and l is then smaller than x, so n(k) ≤ β^k·y < β^k·x for every k, and n = left(x). At such an x the reading at level l is n(l)+1, so left(x) is not the reading sequence of x, and uniqueness of the common point excludes every other number.

The condition β > 1 is needed. For β = 1 all numbers in [0, 1) have the same reading sequence. The condition Grid(x) is needed too: without it left(x) is the reading sequence of x.

**Theorem 1.7 (Classification for a base with irrational powers).**

$$\begin{aligned}\forall \beta > 1, (\forall k \geq 1, \operatorname{Irrational}\left(\beta^{k}\right)) \Rightarrow\\(\forall x, \operatorname{PairwiseConsistent}\left(\operatorname{read}\left(x\right)\right)) \land\\(\forall l, m, m \geq 1 \Rightarrow \operatorname{PairwiseConsistent}\left(\operatorname{lowered}\left(l, m\right)\right) \land \forall x, \operatorname{read}\left(x\right) \neq \operatorname{lowered}\left(l, m\right)) \land\\\forall n, \operatorname{PairwiseConsistent}\left(n\right) \Rightarrow\\((\exists! x, \operatorname{read}\left(x\right)=n) \land \neg(\exists (l,m), m \geq 1 \land \operatorname{lowered}\left(l, m\right)=n)) \lor\\((\exists! (l,m), m \geq 1 \land \operatorname{lowered}\left(l, m\right)=n) \land \neg(\exists x, \operatorname{read}\left(x\right)=n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/GoldenCoding/BaseReadingSequences.pairwiseConsistent_classification_of_irrational_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variables k, l and m are natural numbers. If β^k·x = a and β^l·x = b are natural numbers with x > 0 and k < l, then β^(l−k) = b/a is rational. So under the hypothesis β^l·x is a natural number for at most one level. At x = m/β^l with m ≥ 1 this is the level l, and left(x) differs from the reading sequence of x in this one entry. The statement then follows from the classification for every base above one.

The condition m ≥ 1 is needed. For m = 0 the subtraction gives 0, so lowered(l, 0) is the reading sequence of 0 for every l. It would then be the reading sequence of a number, and the pair (l, m) would not be unique.

The irrationality is needed as well. In base 2 the number 1 has a natural multiple at every level, and left(1) differs from its reading sequence at every level.

The golden ratio satisfies both hypotheses. The irrationality of its positive powers is `D5/S3/Observer/GoldenCoding/GoldenRationalShellRigidity.golden_ratio_positive_power_irrational`. So the theorem describes all pairwise consistent sequences of golden readings ⌊φ^l·x⌋. That these readings determine x is also contained in `D5/S3/Observer/GoldenCoding/ZeckendorfRealThread.zeckendorf_real_thread_injective`.

## References

- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.PairwiseConsistent`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.eventually_reading_eq_left`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.leftReadingSequence`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.loweredReadingSequence`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.pairwiseConsistent_classification`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.pairwiseConsistent_classification_of_irrational_pow`
- Truth anchor: `D5/S3/Observer/GoldenCoding/BaseReadingSequences.readingSequence`
- Truth anchor: `D5/S3/Observer/GoldenCoding/GoldenRationalShellRigidity.golden_ratio_positive_power_irrational`
- Truth anchor: `D5/S3/Observer/GoldenCoding/ZeckendorfRealThread.zeckendorf_real_thread_injective`
