# Normalised overlap weights are affine

## Abstract

A weight normalised on every probability tuple of length at least three and bounded on one side of an interval is affine.

A unit vector and an orthonormal basis of n vectors give n squared overlaps. They are nonnegative and add up to 1. Suppose each outcome receives a weight G(t) that depends only on its squared overlap t, and the n weights always add up to 1. The theorem determines G on the interval from 0 to 1 when n is at least 3. Throughout, G is a function from the real numbers to the real numbers, and only its values on that interval matter.

**Definition 1.1 (Normalised weights).**

$$(\operatorname{IsNormalised}\left(n, G\right)) \Leftrightarrow (\forall t \in \operatorname{Fin}\left(n\right) \to \mathbb{R},\; (\forall i \in \operatorname{Fin}\left(n\right),\; 0 \le t\left(i\right)) \Rightarrow ((\sum_{i\in \operatorname{Fin}\left(n\right)} t\left(i\right) = 1) \Rightarrow (\sum_{i\in \operatorname{Fin}\left(n\right)} G\left(t\left(i\right)\right) = 1)))$$

*Formalization.* `D5/S3/QuantumContext/OverlapWeightNormalisation.IsNormalised` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tuple t runs over all lists of n nonnegative real numbers with sum 1.

**Definition 1.2 (A one-sided bound on one interval).**

$$(\operatorname{OneSidedBoundedSomewhere}\left(G\right)) \Leftrightarrow (\exists \alpha,\beta,M\in \mathbb{R}, 0\le \alpha \land \alpha< \beta \land \beta\le 1 \land ((\forall t \in (\alpha, \beta),\; M \le G\left(t\right)) \lor (\forall t \in (\alpha, \beta),\; G\left(t\right) \le M)))$$

*Formalization.* `D5/S3/QuantumContext/OverlapWeightNormalisation.OneSidedBoundedSomewhere` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One interval is enough, and either a lower or an upper bound is allowed. A nonnegative weight satisfies this condition, and so does a weight that is continuous on the interval from 0 to 1.

**Theorem 1.3 (Normalisation over three or more outcomes forces an affine weight).**

$$\begin{aligned}\forall G:\mathbb{R} \to \mathbb{R},\\(\forall n\in \mathbb{N}, (\forall t \in [0, 1],\; G\left(t\right) = G\left(0\right)+(1-n G\left(0\right)) t) \Rightarrow\\\quad \operatorname{IsNormalised}\left(n, G\right) \land ((2 \le n) \Rightarrow ((\forall t \in [0, 1],\; 0 \le G\left(t\right)) \Leftrightarrow (0\le G\left(0\right) \land G\left(0\right) \le \frac{1}{n-1}))))\\\land (\operatorname{OneSidedBoundedSomewhere}\left(G\right) \Rightarrow\\\quad (\forall n\in \mathbb{N}, 3 \le n \Rightarrow ((\operatorname{IsNormalised}\left(n, G\right)) \Leftrightarrow (\forall t \in [0, 1],\; G\left(t\right) = G\left(0\right)+(1-n G\left(0\right)) t)))\\\quad \land (\forall n,m\in \mathbb{N}, (1 \le n \land n < m \land 3 \le m \land \operatorname{IsNormalised}\left(n, G\right) \land \operatorname{IsNormalised}\left(m, G\right)) \Rightarrow\\\quad\quad \forall t \in [0, 1],\; G\left(t\right) = t))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumContext/OverlapWeightNormalisation.normalised_overlap_weight_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fabrizio Logiurato; Augusto Smerzi (2012). *Born Rule and Noncontextual Probability*. DOI: [10.4236/jmp.2012.311225](https://doi.org/10.4236/jmp.2012.311225). URL: <https://arxiv.org/abs/1202.2728>.

*Commentary.*

The first clause needs no bound on G. An affine weight whose slope is 1 - n G(0) is normalised, and for n at least 2 it is nonnegative exactly when G(0) lies between 0 and 1/(n - 1). The second clause is the converse. If G is bounded on one side of some interval, then for n at least 3 every normalised weight has this form. If the same G is normalised for two different numbers of outcomes, the larger being at least 3, then G(0) = 0 and G(t) = t. For squared overlaps this is the Born weight.

Proof. Compare the tuples (s, t, 1 - s - t, 0, ..., 0) and (s + t, 0, 1 - s - t, 0, ..., 0). This gives G(s) + G(t) = G(s + t) + G(0), and the tuple (1, 0, ..., 0) gives G(1) = 1 - (n - 1) G(0). Let B(x) = G(x) - G(0) - (1 - n G(0)) x. Then B(1) = 0 and B(s + t) = B(s) + B(t) whenever s and t are nonnegative with sum at most 1. Hence B vanishes at every rational point of the interval from 0 to 1, and B does not change under a rational translation that stays in it. Every point can be moved into the given interval by such a translation, so a lower bound there holds everywhere. Because B(x) + B(1 - x) = 0, a lower bound is also an upper bound. The frozen theorem bounded_interval_stability, used with defect zero, then gives B = 0. For an upper bound apply the argument to -B. For two sizes n and m the tuple (1, 0, ..., 0) gives (m - n) G(0) = 0.

The restriction to n at least 3 is needed. For n = 2 the weight 3t² - 2t³ is normalised and not affine, and at (1/3, 1/3, 1/3) it adds up to 7/9. Some bound is needed as well. An additive function on the real numbers that takes the value 1 at 1 and is not linear exists by the axiom of choice, and it is normalised for every n. These two examples are hand calculations and are not Lean theorems.

Logiurato and Smerzi compare three outcomes with two and deduce linearity for a probability, which is nonnegative and vanishes at coefficient 0. They derive its continuity. The constant term, the bound on one side of a single interval and the statement for two sizes are not taken from their article. That an additive function bounded on one side of an interval is linear is classical for Cauchy's equation. No novelty is claimed.

## References

- Truth anchor: `D5/S3/QuantumContext/OverlapWeightNormalisation.IsNormalised`
- Truth anchor: `D5/S3/QuantumContext/OverlapWeightNormalisation.OneSidedBoundedSomewhere`
- Truth anchor: `D5/S3/QuantumContext/OverlapWeightNormalisation.normalised_overlap_weight_affine`
- Dependency: [D5/S3/Quantum/Foundation/EffectAdditivityStability](../Quantum/Foundation/EffectAdditivityStability.md)
