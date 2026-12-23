# Kimberling–Moses Conjecture 20

## Abstract

A complementary recurrence has a unique solution below the conjectured offset threshold.

**Definition 1.1 (The printed uniqueness criterion).**

$$claim \Leftrightarrow (\forall u \in \mathbb{Z}, v \in \mathbb{Z}, c \in \mathbb{Z}, k \in \mathbb{N},\; 1 \le u \Rightarrow \left(u \le v \Rightarrow \left(1 \le k \Rightarrow ((\exists p \in P,\; \operatorname{Solution}\left(u, v, k, c, p\right) \land (\forall q \in P,\; \operatorname{Solution}\left(u, v, k, c, q\right) \Rightarrow q = p)) \Leftrightarrow 2-u-v+(k: \mathbb{Z})-v (k: \mathbb{Z}) \le c)\right)\right))$$

*Formalization.* `D5/S1/Recurrence/KimberlingMosesConjectureTwenty.claim` (`✓ std3`).

*Citation.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf>.

*Commentary.*

Section 6, equation (17) on printed page 15 and Conjecture 20 on printed page 17. Indices are zero-based. The natural index shift k has the lower bound 1 and is read as an integer in the offset bound.

Write P for the type of ordered pairs of functions from the natural numbers to the natural numbers. For p = (a, b) in P, Solution(u, v, k, c, p) requires all of the following conditions.

$$
\forall n \in \mathbb{N},\; 0 < \operatorname{a}\left(n\right) \land 0 < \operatorname{b}\left(n\right)
$$

$$
\forall i \in \mathbb{N}, j \in \mathbb{N},\; i < j \Rightarrow (\operatorname{a}\left(i\right) < \operatorname{a}\left(j\right) \land \operatorname{b}\left(i\right) < \operatorname{b}\left(j\right))
$$

$$
\forall i \in \mathbb{N}, j \in \mathbb{N},\; \operatorname{a}\left(i\right) \neq \operatorname{b}\left(j\right)
$$

$$
\forall x \in \mathbb{N},\; 0 < x \Rightarrow ((\exists i \in \mathbb{N},\; \operatorname{a}\left(i\right) = x) \lor (\exists j \in \mathbb{N},\; \operatorname{b}\left(j\right) = x))
$$

The initial value is b(0) = 1. The recurrence is an integer equality with the natural sequence values cast to integers.

$$
\forall n \in \mathbb{N},\; (\operatorname{a}\left(n\right): \mathbb{Z}) = u (\operatorname{b}\left(n\right): \mathbb{Z})+v (\operatorname{b}\left(n+k\right): \mathbb{Z})+c
$$

**Theorem 1.2 (Refutation).**

$$\neg (\forall u \in \mathbb{Z}, v \in \mathbb{Z}, c \in \mathbb{Z}, k \in \mathbb{N},\; 1 \le u \Rightarrow \left(u \le v \Rightarrow \left(1 \le k \Rightarrow ((\exists p \in P,\; \operatorname{Solution}\left(u, v, k, c, p\right) \land (\forall q \in P,\; \operatorname{Solution}\left(u, v, k, c, q\right) \Rightarrow q = p)) \Leftrightarrow 2-u-v+(k: \mathbb{Z})-v (k: \mathbb{Z}) \le c)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result` (`✓ std3`). ∎

*Resolves.* `Problems/kimberling-moses-conjecture-20` (refuted) by `D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kimberling-moses-conjecture-20","declaration_gid":"D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling and Peter J. C. Moses (2021). *Complementary Equations with Advanced Subscripts*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf>.

*Commentary.*

At u = v = k = 1 and c = −2, the printed lower bound is 0. The solution has a(n) = 3n + 2, b(2j) = 3j + 1 and b(2j + 1) = 3j + 3. The ranges partition the positive integers by residues modulo 3, and the recurrence holds at both parities.

In any solution at these parameters, a(0) = b(1) − 1. Disjointness rules out b(1) = 2, and b(1) ≥ 4 leaves 2 outside both ranges. Thus a(0) = 2 and b(1) = 3. At each n ≥ 1 the recurrence gives a(n) > b(n + 1). Strict increase and complementarity force b(n + 1) to be the first integer above b(n) outside the preceding a-values. The recurrence then determines a(n). This gives equality of both sequences with the displayed solution at every index.

## References

- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectureTwenty.claim`
- Truth anchor: `D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result`
