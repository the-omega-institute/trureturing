# The negative block of the Reeve slope polynomial

## Abstract

The negative coefficients of the Reeve slope grow in number as half the logarithm of the dimension.

**Definition 1.1 (Lim and Bayad's slope polynomial).**

$$\forall (d : \mathbb{N}), \operatorname{slope}(d) = \frac{\operatorname{shiftedChoose}(d - 1, d + 1) - \operatorname{shiftedChoose}(1, d + 1)}{d - 2}$$

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.slope` (`✓ std3`).

*Citation.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Commentary.*

Equation (1.5) defines the common slope of the height dependence of the Ehrhart polynomial. For dimension d at least three, divide the difference of the polynomial binomial coefficients with upper arguments X+d−1 and X+1 and lower index d+1 by d−2. Each binomial uses the falling factorial divided by (d+1)!. The upper shifts and divisor are real, and the Lean definition uses total division.

**Theorem 1.2 (Parity and the exact positive-degree coefficients).**

$$\forall (n : \mathbb{N}) (k : \mathbb{N}), (\operatorname{mod}(k + 1, 2) = \operatorname{mod}(n, 2) \implies \operatorname{coeff}(\operatorname{slope}(n + 2), k + 1) = 2 \operatorname{scale}(n) (\operatorname{lowerCoeff}(n, k) - \operatorname{e}(n, k))) \land (\operatorname{mod}(k + 1, 2) \neq \operatorname{mod}(n, 2) \implies \operatorname{coeff}(\operatorname{slope}(n + 2), k + 1) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.slope_coeff_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Commentary.*

Write d=n+2. After extracting the factor X³−X, the two products differ by reflection with factor (−1)ⁿ. In a positive degree s of parity d, the coefficient is a positive multiple of e(s−3)−e(s−1) for d at least three. Here e(j) is the coefficient of degree j in the product of 1+X/i for i from 2 to d−1, with zero extension. For d=n+2 the scale is the product of i from 2 through n+1, divided by n(n+3)!. The lowerCoeff term is e(n,k−2) for k at least two and zero otherwise. The constant coefficient and the coefficients of the opposite parity vanish.

**Theorem 1.3 (The count covers the full polynomial support).**

$$\forall (d : \mathbb{N}), 3 \leq d \implies \operatorname{negativeCount}(d) = \operatorname{card}(\operatorname{filter}(\operatorname{support}(\operatorname{slope}(d)), \Lambda s \mapsto \operatorname{coeff}(\operatorname{slope}(d), s) < 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.negativeCount_eq_all_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Commentary.*

Filter the support of the exact slope polynomial by strict negativity. The resulting cardinality equals the count over degrees from zero through d because all higher coefficients vanish.

**Theorem 1.4 (Weighted extension identity).**

$$\forall (n : \mathbb{N}) (r : \mathbb{N}), r \leq n \implies (r + 1) \operatorname{e}(n, r + 1) = (\operatorname{L}(n) - \operatorname{average}(n, r)) \operatorname{e}(n, r)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.weighted_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient e(n,r) is the sum of products of weights over r-element subsets of the first n reciprocal weights. The average is the mean total selected weight with respect to these products. Each extension adds one available reciprocal weight, and each larger subset is obtained in r+1 ways. The identity includes the endpoint r=n.

**Theorem 1.5 (Uniform harmonic error).**

$$\forall (d : \mathbb{N}), 3 \leq d \implies \lvert \operatorname{negativeCount}(d) - \frac{\operatorname{harmonic}(d - 1) - 1}{2} \rvert \leq \frac{3}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_harmonic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Commentary.*

Let L be the sum of reciprocals from 2 through d−1. The extension identity gives negative signs at positive allowed degrees at most L−1 and positive signs at allowed degrees from L+2 through d. Counting the two parity progressions bounds the distance from L/2 by 3/2 in every dimension d at least three.

**Theorem 1.6 (Uniform logarithmic error).**

$$\forall (d : \mathbb{N}), 3 \leq d \implies \lvert \operatorname{negativeCount}(d) - \frac{\log (d)}{2} \rvert \leq 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_log_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Commentary.*

Comparing the harmonic sum with the logarithm gives error at most two for every d at least three.

**Theorem 1.7 (Half-logarithmic growth).**

$$\operatorname{negativeCount}(d) - \frac{\log (d)}{2} = O(1), d \to \infty$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_half_log_growth` (`✓ std3`). ∎

*Resolves.* `Problems/lim-bayad-reeve-negative-block-growth` (proved) by `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_half_log_growth`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lim-bayad-reeve-negative-block-growth","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_half_log_growth","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dongkyu Lim and Abdelmejid Bayad (2026). *Centered Bernoulli–Barnes Coordinates and Sign Transitions for Higher-Dimensional Reeve Simplices*. URL: <https://arxiv.org/html/2612.01096v1>.

*Acknowledgement.* Feihu Liu, Sihao Tao and Guoce Xin (2025). *The Sign Pattern Problem for Ehrhart Polynomials*. URL: <https://arxiv.org/abs/2509.17714v2>.

*Acknowledgement.* Zakhar Kabluchko, Alexander Marynych and Henning Sulzbach (2016). *Mode and Edgeworth expansion for the Ewens distribution and the Stirling numbers*. URL: <https://arxiv.org/abs/1609.03798v2>.

*Commentary.*

Lim and Bayad ask for the growth of the negative block in Section 5. The uniform logarithmic error gives the stated asymptotic. An earlier route follows from Liu, Tao and Xin's Lemma 3.4 with r=d−2. The parity-d projection of their polynomial is (d−2)(d+1)!/2 times the slope. In positive degree s their coefficient is the difference of the unsigned first-kind Stirling entries at s−1 and s in row d. The negative degrees are those of parity d through the unique mode m, giving the floor of (m plus the parity bit of d) divided by two. Erdős proved uniqueness of the mode. Hammersley's mode formula and the estimates in Kabluchko, Marynych and Sulzbach, Section 1.3, already imply the growth rate by this projection. The weighted extension argument above provides a direct proof of the uniform error bounds for the slope.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_half_log_growth`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_harmonic_bound`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.count_log_bound`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.negativeCount_eq_all_negative`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.slope`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.slope_coeff_succ`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock.weighted_extension`
