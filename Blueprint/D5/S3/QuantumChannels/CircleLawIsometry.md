# Maps that obey the purity circle law

## Abstract

A real-linear map of Hermitian matrices obeys the purity circle law exactly when twice the map minus the identity preserves the Hilbert-Schmidt norm.

Mix a state with its image under a map E at strength t and watch the linear entropy 1 − Tr X². For a projective measurement whose outcome is discarded, the entropy gained at strength t is t(2 − t) times the gain at full strength. For an input with positive gain this places the pair formed by 1 − t and the square root of the relative gain on the unit circle. The theorem determines all maps with this law. Throughout, d is a natural number, H(d) is the real vector space of Hermitian complex d by d matrices, and E : H(d) → H(d) is real-linear. Neither positivity nor trace preservation is assumed.

**Definition 1.1 (The squared Hilbert-Schmidt norm).**

$$\operatorname{hsSq}(X)=\operatorname{Tr}(X^{2})$$

*Formalization.* `D5/S3/QuantumChannels/CircleLawIsometry.hsSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For Hermitian X this trace is real and equals the sum of the squared moduli of the entries.

**Definition 1.2 (The linear entropy).**

$$S(X)=1-\operatorname{hsSq}(X)$$

*Formalization.* `D5/S3/QuantumChannels/CircleLawIsometry.linearEntropy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

S denotes linearEntropy. The definition is used for every Hermitian X, normalised or not.

**Definition 1.3 (The interpolation).**

$$\operatorname{mix}(E,t)=(1-t) \operatorname{id}+t E$$

*Formalization.* `D5/S3/QuantumChannels/CircleLawIsometry.mix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The strength t, called η in the Lean source, is any real number.

**Definition 1.4 (The reflection).**

$$\operatorname{reflection}(E)=2E-\operatorname{id}$$

*Formalization.* `D5/S3/QuantumChannels/CircleLawIsometry.reflection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

It sends X to its mirror image in the point E(X).

**Definition 1.5 (The circle law).**

$$\operatorname{CircleLaw}(E,t,X)\iff S(\operatorname{mix}(E,t)X)-S(X)=t(2-t)(S(EX)-S(X))$$

*Formalization.* `D5/S3/QuantumChannels/CircleLawIsometry.CircleLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The law is a statement about one map, one strength and one input.

**Theorem 1.6 (The circle law holds exactly when the reflection is an isometry).**

$$\begin{aligned}&(\forall t\in\mathbb{R}, \forall X\in H(d),\\&\quad S(\operatorname{mix}(E,t)X)-S(X)-t(2-t)(S(EX)-S(X))\\&\quad\quad=\frac{1}{2}t(1-t)(\operatorname{hsSq}(\operatorname{reflection}(E)X)-\operatorname{hsSq}(X)))\\&\land (\forall t\in\mathbb{R}, t\neq0\implies t\neq1\implies\\&\quad ((\forall \rho\in H(d), \operatorname{IsDensity}(\rho)\implies \operatorname{rank}(\rho)\le2\implies \operatorname{CircleLaw}(E,t,\rho))\\&\quad\quad\iff \forall X\in H(d), \operatorname{hsSq}(\operatorname{reflection}(E)X)=\operatorname{hsSq}(X)))\\&\land ((\forall X\in H(d), \operatorname{hsSq}(\operatorname{reflection}(E)X)=\operatorname{hsSq}(X))\implies \forall t\in\mathbb{R}, \forall X\in H(d), \operatorname{CircleLaw}(E,t,X))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/CircleLawIsometry.circle_law_iff_reflection_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here IsDensity(ρ) means that ρ is positive semidefinite with trace one. The first clause computes the defect of the law. The second says that testing the law at one strength other than 0 and 1, on density matrices of rank at most two, already decides whether 2E − id preserves the Hilbert-Schmidt norm. The third says that the law then holds for every Hermitian matrix at every real strength.

The first clause is a direct expansion. For the second, let Q(X) be the change of the squared norm under 2E − id. The factor t(1 − t) is nonzero, so Q vanishes on density matrices of rank at most two, and by scaling on all positive semidefinite matrices of rank at most two. For vectors u and v this applies to the rank-one matrices uu* and vv* and to their sum. Hence the symmetric bilinear form of Q vanishes on every pair uu*, vv*. Every positive semidefinite matrix is a sum of matrices uu*, and density matrices span H(d) over the reals, so the bilinear form is zero.

The strengths 0 and 1 must be excluded, because the law holds there for every E. Rank two cannot be lowered to rank one when d ≥ 2. A hand-checked example is the map sending X to half of X + Tr(X)τ with τ a fixed pure state. Its reflection sends every state to τ, so the law holds on every pure state, while the reflection does not preserve the norm of a mixed state. If E is an orthogonal projection for the pairing Tr XY, then 2E − id is a reflection in the usual sense, so E obeys the law. Discarding the outcome of a projective measurement is such a projection.

The nearest published result found is Remark 7 of Aniello, A class of stochastic products on the convex set of quantum states, arXiv:1903.11369v1, which treats positive trace-preserving maps. The criterion for arbitrary real-linear maps was not found in the literature searched, which consisted of two web searches.

## References

- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.CircleLaw`
- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.circle_law_iff_reflection_isometry`
- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.hsSq`
- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.linearEntropy`
- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.mix`
- Truth anchor: `D5/S3/QuantumChannels/CircleLawIsometry.reflection`
- Dependency: [D5/S3/QuantumStates/DensitySpan](../QuantumStates/DensitySpan.md)
