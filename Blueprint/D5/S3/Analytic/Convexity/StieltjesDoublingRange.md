# Two readings of a finite Stieltjes mixture

## Abstract

The exact set of pairs of values of a normalised finite Stieltjes mixture at a point and at a fixed multiple of it, with its equality case.

Let F(w) be a weighted mean of the functions 1/(1 + wt) with positions t at least 0. Fix u > 0 and a factor Λ > 1. If F(u) is known, how much is known about F(Λu)? The theorem gives the exact answer for finitely many atoms and says when the smallest value occurs.

**Definition 1.1 (Finite mixtures).**

$$(\operatorname{IsMixture}\left(p, t\right)) \Leftrightarrow ((\forall i \in \operatorname{Fin}\left(k\right),\; 0 \le p\left(i\right)) \land \sum_{i\in \operatorname{Fin}\left(k\right)} p\left(i\right) = 1 \land (\forall i \in \operatorname{Fin}\left(k\right),\; 0 \le t\left(i\right)) \land 0 < \sum_{i\in \operatorname{Fin}\left(k\right)} p\left(i\right) t\left(i\right))$$

*Formalization.* `D5/S3/Analytic/Convexity/StieltjesDoublingRange.IsMixture` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The weights are nonnegative and add up to 1, and the positions are nonnegative. The last condition says that some atom of positive weight has a positive position. Atoms of weight zero and atoms at position zero are allowed. The sums run over the k atoms.

**Definition 1.2 (The reading at w).**

$$\operatorname{reading}\left(p, t, w\right) = \sum_{i\in \operatorname{Fin}\left(k\right)} \frac{p\left(i\right)}{1+w t\left(i\right)}$$

*Formalization.* `D5/S3/Analytic/Convexity/StieltjesDoublingRange.reading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is F(w). At w = 0 it equals 1 for every mixture.

**Theorem 1.3 (The exact range of two readings).**

$$\begin{aligned}\forall \Lambda,u\in \mathbb{R}, (1 < \Lambda \land 0 < u) \Rightarrow\\(\forall y,v\in \mathbb{R},\\\quad (\exists k\in \mathbb{N}, \exists p,t: \operatorname{Fin}\left(k\right) \to \mathbb{R}, \operatorname{IsMixture}\left(p, t\right) \land \operatorname{reading}\left(p, t, u\right) = y \land \operatorname{reading}\left(p, t, \Lambda u\right) = v)\\\quad \Leftrightarrow (0 < y \land y < 1 \land \frac{y}{\Lambda-(\Lambda-1) y} \le v \land v < y))\\\land (\forall y,v\in \mathbb{R}, (0 < y \land y < 1 \land \frac{y}{\Lambda-(\Lambda-1) y} \le v \land v < y) \Rightarrow \exists p,t: \operatorname{Fin}\left(2\right) \to \mathbb{R},\\\quad \operatorname{IsMixture}\left(p, t\right) \land (\forall i \in \operatorname{Fin}\left(2\right),\; 0 < p\left(i\right) \land 0 < t\left(i\right)) \land \operatorname{reading}\left(p, t, u\right) = y \land \operatorname{reading}\left(p, t, \Lambda u\right) = v)\\\land (\forall k\in \mathbb{N}, \forall p,t: \operatorname{Fin}\left(k\right) \to \mathbb{R}, \operatorname{IsMixture}\left(p, t\right) \Rightarrow\\\quad (\operatorname{reading}\left(p, t, \Lambda u\right) = \frac{\operatorname{reading}\left(p, t, u\right)}{\Lambda-(\Lambda-1) \operatorname{reading}\left(p, t, u\right)} \Leftrightarrow\\\quad\quad \forall i,j\in \operatorname{Fin}\left(k\right), (0 < p\left(i\right) \land 0 < p\left(j\right)) \Rightarrow t\left(i\right) = t\left(j\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/StieltjesDoublingRange.doubling_reading_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yury Grabovsky (2022). *Reconstructing Stieltjes Functions from Their Approximate Values: A Search for a Needle in a Haystack*. DOI: [10.1137/21m1392279](https://doi.org/10.1137/21m1392279). URL: <https://arxiv.org/abs/2101.02775>.

*Commentary.*

The first clause says that the pairs (F(u), F(Λu)) are exactly the pairs (y, v) with 0 < y < 1 and y/(Λ - (Λ - 1)y) at most v and v < y. This set does not depend on u. The second clause says that two atoms with positive weights and positive positions already give every such pair. The third clause says that the lower end is reached exactly when all atoms of positive weight have the same position. The upper end v = y is never reached. For Λ = 4 and y = 1/2 the second reading ranges over the interval from 1/5, included, to 1/2, excluded.

Proof. Put z = 1/(1 + ut) for an atom at t. Then z lies in the interval from 0, excluded, to 1, included, the weighted mean of z is y = F(u), and 1/(1 + Λut) = g(z) with g(z) = z/(Λ - (Λ - 1)z). The difference between g(z) and the tangent of g at y is Λ(Λ - 1)(z - y)²/((Λ - (Λ - 1)z)(Λ - (Λ - 1)y)²). Taking the weighted mean removes the linear term. So F(Λu) - g(y) is the weighted mean of these squares. It is nonnegative, and it is zero exactly when z = y for every atom of positive weight. The bounds F(Λu) < F(u) < 1 hold because 1/(1 + wt) strictly decreases in w for every t > 0.

To reach a given pair, take weights 1 - y and y at z = y(1 - θ) and z = y + (1 - y)θ. The mean is y for every θ. The second reading depends continuously on θ in the interval from 0 to 1. It equals g(y) at θ = 0 and y at θ = 1. By the intermediate value theorem it equals v for some θ, and θ < 1 because v < y. Then both values z lie strictly between 0 and 1, so both positions t = (1/z - 1)/u are positive.

The hypotheses are used. For u = 0 both readings are 1, and for Λ = 1 the two readings coincide. If all the weight sits at position 0, both readings are 1.

This is an elementary two-point case in the setting of Nevanlinna-Pick interpolation for Stieltjes functions. Grabovsky recalls the general criterion for nodes in the open upper half-plane and describes the possible values at one further point. The parts read do not state the real normalised range above. No novelty is claimed.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/StieltjesDoublingRange.IsMixture`
- Truth anchor: `D5/S3/Analytic/Convexity/StieltjesDoublingRange.doubling_reading_range`
- Truth anchor: `D5/S3/Analytic/Convexity/StieltjesDoublingRange.reading`
