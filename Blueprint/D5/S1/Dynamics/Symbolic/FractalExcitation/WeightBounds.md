# Flip counts for Laurent-polynomial excitations

## Abstract

Finite-support Laurent convolution gives a lower weight bound for every preimage and a complementary upper bound for the chosen family.

Work over the additive monoid algebra of Z² with coefficients in ZMod 2. The q input and m output components are finitely supported signed Laurent polynomials. The columns H(Pi.single i 1) determine the linear map. Their largest max-norm exponent displacement, with a minimum of one, is the radius a. Folding the labelled support over pairs of sites gives the spatial diameter D of e.

Put n = 2ʳ and t = |supp f|. Frobenius gives the sum of the monomials at n times the exponents of f. Any two distinct translated copies of e are at spatial distance at least n − D. A single input term has output diameter at most 2a. An isolated translated copy of e has no preimage, since multiplying by the inverse translation would give a preimage of e.

**Definition 1.1 (The fractal-generator obstruction).**

$$\operatorname{FractalGenerator}(H, f) \Leftrightarrow f \neq 0 \land \exists p , e , \operatorname{H}(p) = f \cdot e \land \neg ( e \in \operatorname{im}(H) )$$

*Formalization.* `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.FractalGenerator` (`✓ std3`).

*Citation.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

This is Definition 2.4. The nonzero multiplier annihilates the class of e in the cokernel, while that class is nonzero.

**Theorem 1.2 (Both witness configurations are nonzero).**

$$e \neq 0 \land p \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.nonzero_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

The image includes zero, and the Laurent coefficient ring is a domain.

**Theorem 1.3 (A generator has at least two monomials).**

$$2 \le t$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.generator_card_ge_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

Every nonzero coefficient is one. A generator supported at a single exponent is a monomial, whose inverse would remove the cokernel obstruction.

**Theorem 1.4 (The finite-preimage lower bound and constructed upper bound).**

$$\begin{aligned}\operatorname{H}(\operatorname{E}(r)) = f^{n} \cdot e\\\operatorname{wt}(\operatorname{E}(r)) \le \operatorname{wt}(p) \cdot t^{r}\\D < n \Rightarrow \forall Q , \operatorname{H}(Q) = f^{n} \cdot e \Rightarrow n \le D + 2 \cdot a \cdot \operatorname{wt}(Q)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.remark_2_11_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

The chosen configuration is f^(n−1) • p. At each induction step it becomes a sum of t translates of the preceding configuration. Counting labelled terms before cancellation gives the upper bound wt(p)tʳ. Applying the separated-block result to the actual support of any Q in the fiber gives n ≤ D + 2a wt(Q) whenever n > D.

**Theorem 1.5 (The syndrome weight is uniformly bounded).**

$$\operatorname{wt}(f^{n} \cdot e) \le t \cdot \operatorname{wt}(e)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.syndrome_weight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

The syndrome is the sum of t translated copies of e. Subadditivity gives the uniform count t wt(e) even when copies overlap.

**Theorem 1.6 (Separated translates preserve all labelled checks).**

$$D < n \Rightarrow \operatorname{wt}(f^{n} \cdot e) = t \cdot \operatorname{wt}(e)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.separated_syndrome_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

If n > D, every output coordinate belongs to at most one translated support. The weight then equals t wt(e).

**Theorem 1.7 (An exponential lower bound on the entire fiber).**

$$\operatorname{max}(1, 2 \cdot D) \le n \Rightarrow \operatorname{H}(Q) = f^{n} \cdot e \Rightarrow n \le 4 \cdot a \cdot \operatorname{wt}(Q)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.weight_lower_exponential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

As soon as n ≥ max(1, 2D), the estimate on every preimage gives n ≤ 4a wt(Q). The range includes D = 0 and allows nonzero kernel corrections.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.FractalGenerator`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.generator_card_ge_two`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.nonzero_witness`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.remark_2_11_bounds`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.separated_syndrome_weight`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.syndrome_weight_le`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.weight_lower_exponential`
- Dependency: [D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome](SeparatedSyndrome.md)
