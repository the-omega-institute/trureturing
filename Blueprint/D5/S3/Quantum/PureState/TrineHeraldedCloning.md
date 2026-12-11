# Two-to-three heralded cloning of the trine

## Abstract

Sharp Gram feasibility thresholds for exact heralded cloning of the trine.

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

The value 4/5 is the specialization to the two-copy and three-copy trine of Dunjko and Andersson’s optimization for uniform transformations between symmetric state families. The trace bound applies directly to every success Gram, including noncirculant ones. [Dunjko–Andersson, §3.1, Eqs. (6)–(12)](https://arxiv.org/pdf/1206.5093#page=7)

Write $C_{0} = \frac{3}{2} \cdot (I - P)$ for the endpoint success Gram.

**Theorem 1.3 (Unrestricted endpoint).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow ((\operatorname{PSD}\left(C_{0}\right)) \land ((\forall (j: S), \left(C_{0}\right)_{jj} = 1) \land (R\left(\frac{4}{5}, C_{0}\right) = \frac{3}{5} \cdot P)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flag kets (1, ω²ʲ)/√2 have Gram C₀ of rank two. The amplitudes ωʲ/√5 in a separate failure line have Gram (3/5)P.

**Theorem 1.4 (Threshold for every one-dimensional flag).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), (\forall (j: S), \left|z_{j}\right| = 1) \Rightarrow (\forall (p: \mathbb{R}), (0 \le p) \Rightarrow ((\operatorname{PSD}\left(R\left(p, zz^{*}\right)\right)) \Leftrightarrow (p \le \frac{2}{3}))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One-dimensional flag amplitudes conj(zⱼ) have Gram zz∗. There is a nonzero vector x orthogonal to both v and z. Its quadratic form x∗R(p,zz∗)x = (3/4 − 9p/8)‖x‖² gives the upper bound for every choice of phases. The endpoint equality below gives positivity at 2/3, and interpolation with A covers every smaller nonnegative p.

**Theorem 1.5 (One-dimensional endpoint).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), (\forall (j: S), \left|z_{j}\right| = 1) \Rightarrow (R\left(\frac{2}{3}, zz^{*}\right) = \frac{3}{4} \cdot P + \frac{1}{12} \cdot zz^{*}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoint residual is positive semidefinite as a sum of two positive multiples of outer products. Failure vectors (ωʲ/2, conj(zⱼ)/√12) realize it for every admissible z, including the common flag zⱼ = 1.

For the signed choice z = (1, −conj(ω), conj(ω²)), the (0,1) entry of R(2/3,zz∗) is ω/6. The vector x = (1, 0, −ω) is orthogonal to v and z and gives x∗R(4/5,zz∗)x = −3/10.

For either endpoint q and its success Gram C, R(p,C) = (1 − p/q)A + (p/q)R(q,C). For 0 ≤ p ≤ q these coefficients are nonnegative, so positivity follows from that of the two Grams.

For physical realization, Eq. (9) of Chefles, Jozsa and Winter gives the positivity criterion with success contribution B ∘ (pC). Factor C into unit flag vectors and R(p,C) into failure vectors of squared norm 1 − p. Put the flagged targets scaled by √p in the success sector and the failure vectors in an orthogonal sector. Their combined Gram equals A, so the input-to-output map is an isometry on the input span by the construction in Theorem 3. Conversely, the two sectors of a heralded isometry give these Gram contributions. At p = 0 the success flags may be chosen arbitrarily. [Chefles–Jozsa–Winter, Theorem 3](https://arxiv.org/pdf/quant-ph/0307227#page=6) [Chefles–Jozsa–Winter, Eq. (9)](https://arxiv.org/pdf/quant-ph/0307227#page=7)

## References

- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_attainment`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.one_dimensional_threshold`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.trine_copy_grams`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_attainment`
- Truth anchor: `D5/S3/Quantum/PureState/TrineHeraldedCloning.unrestricted_threshold`
