# Two-to-three heralded cloning of the trine

## Abstract

Sharp Gram feasibility thresholds and equality classification for exact heralded cloning of the trine.

Let S = {0, 1, 2} index the rows and columns of matrices in $\mathbb{C}^{3 \times 3}$ and the entries of column vectors in $\mathbb{C}^{3}$. Write ∗ for conjugate transpose and use the inner product ⟨a,b⟩ = a∗b, conjugate-linear in the first slot. The Gram matrix of a family (aⱼ) has entries ⟨aᵢ,aⱼ⟩. The predicate PSD(M) means that M is Hermitian and x∗Mx ≥ 0 for all x ∈ ℂ³.

For a primitive cube root ω ∈ ℂ, so that ω³ = 1 and ω ≠ 1, let ψⱼ = (1, ωʲ)/√2 for j ∈ S. Let A and B be the Gram matrices of the tensor powers ψⱼ⊗² and ψⱼ⊗³, respectively. Write vⱼ = conj(ωʲ)/√3, P = vv∗, and Q = I − P, where I is the identity and J is the all-ones matrix. The dependence on ω is implicit throughout.

For p ∈ ℝ and C ∈ $\mathbb{C}^{3 \times 3}$ define R(p,C) = A − p(B ∘ C), with ∘ denoting entrywise multiplication. When C is the Gram matrix of unit success flags, B ∘ C is the Gram matrix of the flagged target kets and R(p,C) is the required failure Gram for uniform success probability p.

**Theorem 1.1 (Copy Gram matrices).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow ((A = \frac{3}{4} \cdot (I + P)) \land (B = \frac{9}{8} \cdot I - \frac{1}{8} \cdot J))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.trine_copy_grams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The overlap of single copies is (1 + t)/2 with t = conj(ωⁱ)ωʲ, and tensor products raise that overlap to the copy count. Off the diagonal t is a nontrivial cube root, so (1 + t)² = t and (1 + t)³ = −1. Both diagonals are 1.

**Theorem 1.2 (Unrestricted threshold).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (p: \mathbb{R}), (0 \le p) \Rightarrow ((\exists (C: \mathbb{C}^{3 \times 3}), (\operatorname{PSD}\left(C\right)) \land ((\forall (j: S), C_{jj} = 1) \land (\operatorname{PSD}\left(R\left(p, C\right)\right)))) \Leftrightarrow (p \le \frac{4}{5})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit-diagonal C, B ∘ C = (9I − C)/8 and R(p,C) = (3/4 − 9p/8)I + (3/4)P + (p/8)C. Positivity of the compression QR(p,C)Q gives 0 ≤ tr(QR(p,C)), and positivity of C gives tr(QC) ≤ tr(C) = 3. Since Q has trace 2 and QP = 0, it follows that tr(QR(p,C)) ≤ 3/2 − (15/8)p. The endpoint below and interpolation with A give feasibility for every p between 0 and 4/5.

The value 4/5 is the specialization to the two-copy and three-copy trine of Dunjko and Andersson’s optimization for uniform transformations between symmetric state families. The trace bound applies directly to every success Gram, including noncirculant ones. [Dunjko–Andersson, §3.1, normalized convolution, Eqs. (9)–(12), v1 p. 8](https://arxiv.org/pdf/1206.5093v1#page=8)

Write $C_{0} = \frac{3}{2} \cdot (I - P)$ for the endpoint success Gram.

**Theorem 1.3 (Unrestricted endpoint).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow ((\operatorname{PSD}\left(C_{0}\right)) \land ((\forall (j: S), \left(C_{0}\right)_{jj} = 1) \land (R\left(\frac{4}{5}, C_{0}\right) = \frac{3}{5} \cdot P)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flag kets (1, ω²ʲ)/√2 have Gram C₀ of rank two. The amplitudes ωʲ/√5 in a separate failure line have Gram (3/5)P.

For label-dependent success probabilities, let H be the unnormalized success Gram of the success flags scaled by the square roots of their respective probabilities. Its diagonal entries are the individual success probabilities. Let F be the failure Gram, so the Gram decomposition is A = B ∘ H + F. With equal priors, the mean success probability is Re tr(H)/3.

**Theorem 1.4 (Mean success bound).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (H: \mathbb{C}^{3 \times 3}), ((\operatorname{PSD}\left(H\right)) \land (\operatorname{PSD}\left(A - B \circ H\right))) \Rightarrow (\frac{\operatorname{Re} \operatorname{tr}(H)}{3} \le \frac{4}{5}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.mean_success_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The copy Gram formulas give F = (3/4)(I + P) − (9/8)diag(H) + H/8, where diag(H) retains only the diagonal of H. Using QP = 0, tr(Q) = 2 and Qⱼⱼ = 2/3 gives 12 − 5 tr(H) = tr(PH) + 8 tr(QF). By cyclicity, the two traces on the right are the traces of PHP and QFQ, respectively. Both compressions are positive semidefinite, so taking real parts gives the bound.

Under equal priors, uniformization gives a transformation with a common success probability equal to the original mean. The cyclic phase shift acts on both copy families, so Dunjko and Andersson's uniformization lemma and normalized Fourier convolution apply to the optimum value. [Dunjko–Andersson, §3, Lemma 2](https://arxiv.org/pdf/1206.5093v1#page=5) [Dunjko–Andersson, §3.1, Eqs. (9)–(12)](https://arxiv.org/pdf/1206.5093v1#page=8)

**Theorem 1.5 (Equality at mean success 4/5).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (H: \mathbb{C}^{3 \times 3}), \forall (F: \mathbb{C}^{3 \times 3}), ((\operatorname{PSD}\left(H\right)) \land ((\operatorname{PSD}\left(F\right)) \land ((F = A - B \circ H) \land (\frac{\operatorname{Re} \operatorname{tr}(H)}{3} = \frac{4}{5})))) \Leftrightarrow ((H = \frac{6}{5} \cdot (I - P)) \land (F = \frac{3}{5} \cdot P)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.mean_success_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At equality, the trace identity forces tr(QFQ) = 0. Every diagonal entry of this positive semidefinite compression is nonnegative, so each is zero. For each column q of Q, q∗Fq = 0 implies Fq = 0 by positivity. Thus FQ = 0 and QF = 0 by conjugate transpose, giving F = PFP. The residual equality and the unit diagonal of B give tr(F) = 3 − tr(H) = 3/5. Since P has rank one, this fixes F = (3/5)P.

Every entry of B is nonzero, with diagonal 1 and off-diagonal −1/8. Recover H entrywise as Hᵢⱼ = (Aᵢⱼ − Fᵢⱼ)/Bᵢⱼ. Scaling the unrestricted endpoint success Gram C₀ by 4/5 produces H = (6/5)Q and the same F. These matrices are positive semidefinite, satisfy the residual equality and give mean success 4/5. The classification applies to the original feasible pair (H, F), before uniformization.

**Theorem 1.6 (Threshold for every one-dimensional flag).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), (\forall (j: S), \left|z_{j}\right| = 1) \Rightarrow (\forall (p: \mathbb{R}), (0 \le p) \Rightarrow ((\operatorname{PSD}\left(R\left(p, zz^{*}\right)\right)) \Leftrightarrow (p \le \frac{2}{3}))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One-dimensional flag amplitudes conj(zⱼ) have Gram zz∗. There is a nonzero vector x orthogonal to both v and z. Its quadratic form x∗R(p,zz∗)x = (3/4 − 9p/8)‖x‖² gives the upper bound for every choice of phases. The endpoint equality below gives positivity at 2/3, and interpolation with A covers every smaller nonnegative p.

**Theorem 1.7 (One-dimensional endpoint).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), (\forall (j: S), \left|z_{j}\right| = 1) \Rightarrow (R\left(\frac{2}{3}, zz^{*}\right) = \frac{3}{4} \cdot P + \frac{1}{12} \cdot zz^{*}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoint residual is positive semidefinite as a sum of two positive multiples of outer products. Failure vectors (ωʲ/2, conj(zⱼ)/√12) realize it for every admissible z, including the common flag zⱼ = 1.

For the signed choice z = (1, −conj(ω), conj(ω²)), the (0,1) entry of R(2/3,zz∗) is ω/6. The vector x = (1, 0, −ω) is orthogonal to v and z and gives x∗R(4/5,zz∗)x = −3/10.

For either endpoint q and its success Gram C, R(p,C) = (1 − p/q)A + (p/q)R(q,C). For 0 ≤ p ≤ q these coefficients are nonnegative, so positivity follows from that of the two Grams.

For physical realization, Eq. (9) of Chefles, Jozsa and Winter gives the positivity criterion with success contribution B ∘ (pC). Factor C into unit flag vectors and R(p,C) into failure vectors of squared norm 1 − p. Put the flagged targets scaled by √p in the success sector and the failure vectors in an orthogonal sector. Their combined Gram equals A, so the input-to-output map is an isometry on the input span by the construction in Theorem 3. Conversely, the two sectors of a heralded isometry give these Gram contributions. At p = 0 the success flags may be chosen arbitrarily. [Chefles–Jozsa–Winter, Theorem 3](https://arxiv.org/pdf/quant-ph/0307227#page=6) [Chefles–Jozsa–Winter, Eq. (9)](https://arxiv.org/pdf/quant-ph/0307227#page=7)

## References

- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.mean_success_bound`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.mean_success_eq_iff`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_attainment`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_threshold`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.trine_copy_grams`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_attainment`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_threshold`
