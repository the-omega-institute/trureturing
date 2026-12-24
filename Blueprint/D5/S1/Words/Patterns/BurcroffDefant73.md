# Burcroff–Defant Conjecture 7.3 on permutation powers

## Abstract

Powerfully avoiding the skew sum of an increasing pattern and a singleton bounds the permutation order.

Positions and values in Fin(n) are zero-based. Classical pattern containment uses `D5/S1/Words/Patterns/DerangementRatioNonconvergence.Contains`, an order embedding of positions with equivalence of strict value comparisons. A permutation is composed as a map, with the right factor applied first.

**Definition 1.1 (The increasing pattern skew-summed with a singleton).**

$$\operatorname{skewPattern}\left(t\right) = \operatorname{finRotate}\left(t+1\right)$$

*Formalization.* `D5/S1/Words/Patterns/BurcroffDefant73.skewPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This permutation of Fin(t+1) has values 1, 2, …, t, 0. With one-based values it is the paper's pattern 23…(t+1)1.

**Theorem 1.2 (Subsequence form of containment).**

$$\operatorname{Contains}\left(\operatorname{skewPattern}\left(t\right), \pi\right) \Leftrightarrow \exists x: \operatorname{Fin}\left(t\right) \to \operatorname{Fin}\left(n\right), r: \operatorname{Fin}\left(n\right), \operatorname{StrictMono}\left(x\right) \land \operatorname{StrictMono}\left(\pi \circ x\right) \land (\forall i: \operatorname{Fin}\left(t\right), x\left(i\right) < r) \land (\forall i: \operatorname{Fin}\left(t\right), \pi\left(r\right) < \pi\left(x\left(i\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BurcroffDefant73.contains_skewPattern_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict the embedding to the first t positions for the forward implication. For the reverse implication, append r to x. The value comparison for two initial positions is increasing and the last value is smaller than all initial values. This uses the same classical containment predicate.

**Definition 1.3 (Avoidance in every positive power).**

$$\operatorname{PowerAvoids}\left(t, \pi\right) \Leftrightarrow \forall k: \mathbb{N}, 0 < k \implies \neg \operatorname{Contains}\left(\operatorname{skewPattern}\left(t\right), \pi^{k}\right)$$

*Formalization.* `D5/S1/Words/Patterns/BurcroffDefant73.PowerAvoids` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive exponents include an identity power because each permutation has finite order. When t is positive, the identity also avoids the pattern directly, so the proof can use exponent zero.

**Definition 1.4 (A common multiple of the cycle lengths).**

$$\operatorname{cycleLengthLCM}\left(t\right) = \operatorname{lcm}\left(1,...,2\times(t-1)^{3}\right)$$

*Formalization.* `D5/S1/Words/Patterns/BurcroffDefant73.cycleLengthLCM` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The least common multiple runs over the positive lengths from 1 through 2(t−1)³, inclusive. At t = 0 and t = 1 the interval is empty and its LCM is 1.

**Theorem 1.5 (Uniform bound for a cycle).**

$$2 \le t \implies \operatorname{PowerAvoids}\left(t, \pi\right) \implies \operatorname{IsCycleOn}\left(\pi, s\right) \implies \operatorname{card}\left(s\right) \le 2\times(t-1)^{3}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BurcroffDefant73.card_le_of_cycleOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Beame, Eric Blais, and Dang-Trinh Huynh-Ngoc (2009). *Longest Common Subsequences in Sets of Permutations*. URL: <https://arxiv.org/abs/0904.1615v1>.

*Commentary.*

Here n and t are natural numbers, π is a permutation of Fin(n), and s is a finite subset of Fin(n) on which π acts as one cycle. This includes the singleton identity at t = 1, which powerfully avoids 21 and has cardinality 1 while the cubic bound is 0. The single orbit ensures that inverse powers visit the whole subset. For t = 2 the identity on three points powerfully avoids 231 and preserves the full carrier, whose three singleton orbits give a total cardinality exceeding the bound 2. First-power avoidance also falls short. The 3-cycle 312 in one-based notation avoids 231, but its square is 231. Its size and order are both 3, so it violates the cycle bound and the divisibility by 2 at t = 2. The proof uses avoidance for the powers g, h, and d below. Increasing relabeling preserves pattern avoidance in every positive power. The empty subset has cardinality zero. In the nonempty case let N be its cardinality, b = floor((N−1)/2), and top = N−1. A power d sends top to 0. Among the N exponents for g, the preimages of 0 and top each visit every position once. At most 2b exponents fail one of the two lower cutoffs, so choose g with both preimages at least b. Put h = d ∘ g, whose preimage of 0 is the preimage of top under g. Order the first b+1 positions by x, g(x), and h(x). A chain of t points shared by any pair gives an increasing subsequence at or before the preimage of 0 of g, h, or d, respectively. Its final point cannot map to 0 because t is at least two. Appending that preimage would give the forbidden pattern. For each pair of orders, rank a point by its longest ending common chain, counting edges from zero. Any two distinct points agree in direction in at least one pair of orders. The corresponding rank increases, so the three ranks inject the b+1 points into {0,…,t−2}³. Thus b+1 ≤ (t−1)³ and N ≤ 2(t−1)³.

**Theorem 1.6 (Divisibility of the order).**

$$\operatorname{PowerAvoids}\left(t, \pi\right) \implies \operatorname{Divides}\left(\operatorname{ord}\left(\pi\right), \operatorname{cycleLengthLCM}\left(t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BurcroffDefant73.orderOf_dvd_cycleLengthLCM` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This holds for natural n and t and a permutation π of Fin(n). At t = 0 any point witnesses the singleton pattern in the first power, so avoidance forces empty degree. At t = 1 the first power has no inversions, so π is the increasing permutation. In both cases π is the identity and its order is 1. For t ≥ 2 each moved point lies in a cycle whose length divides the least common multiple. Raising π to that multiple fixes these points as well as the fixed points. The multiple divides (2(t−1)³)!, giving the factorial bound used for finiteness. For Question 7.2, take t = 3. The cycle bound is 16 and every order divides 720720, the least common multiple of 1 through 16. The exact set Ξ(2341) lies outside this result.

**Definition 1.7 (Possible orders in arbitrary positive degree).**

$$\xi\left(t\right) = \{a: \mathbb{N} \mid \exists n: \mathbb{N}, 0 < n \land \exists \pi: \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{PowerAvoids}\left(t, \pi\right) \land \operatorname{ord}\left(\pi\right) = a\}$$

*Formalization.* `D5/S1/Words/Patterns/BurcroffDefant73.Xi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The variable a is a natural number. The witness n can be any positive degree. Each witnessed order is positive because the permutation lies in a finite symmetric group.

**Theorem 1.8 (Exactly one order for the pattern 21).**

$$\xi\left(1\right) = \{1\}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BurcroffDefant73.xi_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Avoidance at exponent one rules out every inversion, forcing the finite permutation to be strictly increasing and hence the identity. The identity in degree one realizes order one.

**Theorem 1.9 (Finiteness for every positive parameter).**

$$\forall t: \mathbb{N}, 0 < t \implies \operatorname{Finite}\left(\xi\left(t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BurcroffDefant73.conjecture73` (`✓ std3`). ∎

*Resolves.* `Problems/burcroff-defant-conjecture-7-3` (proved) by `D5/S1/Words/Patterns/BurcroffDefant73.conjecture73`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"burcroff-defant-conjecture-7-3","declaration_gid":"D5/S1/Words/Patterns/BurcroffDefant73.conjecture73","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amanda Burcroff and Colin Defant (2020). *Pattern-avoiding permutation powers*. DOI: [10.1016/j.disc.2020.112017](https://doi.org/10.1016/j.disc.2020.112017). URL: <https://arxiv.org/abs/1907.09451v2>.

*Commentary.*

At t = 1 the order set is a singleton. For t ≥ 2 it is a subset of the finite interval from 0 through (2(t−1)³)!. This proves Conjecture 7.3.

## References

- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.PowerAvoids`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.Xi`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.card_le_of_cycleOn`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.conjecture73`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.contains_skewPattern_iff`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.cycleLengthLCM`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.orderOf_dvd_cycleLengthLCM`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.skewPattern`
- Truth anchor: `D5/S1/Words/Patterns/BurcroffDefant73.xi_one`
- Truth anchor: `D5/S1/Words/Patterns/DerangementRatioNonconvergence.Contains`
- Dependency: [D5/S1/Words/Patterns/DerangementRatioNonconvergence](DerangementRatioNonconvergence.md)
