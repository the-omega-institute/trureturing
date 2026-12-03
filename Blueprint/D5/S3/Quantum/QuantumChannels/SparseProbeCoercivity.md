# Complex sparse-probe coercivity

## Abstract

A coordinate basis and one unit vector of full support control the Hilbert--Schmidt distance to scalar matrices.

**Definition 1.1 (hsSq).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right),\; \operatorname{hsSq}\left(M\right) = \sum_{i : \operatorname{Fin}\left(d\right)} \sum_{j : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(M (i, j)\right)$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.hsSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

hsSq is the sum of the squared complex moduli of all matrix entries.

**Definition 1.2 (offSq).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right),\; \operatorname{offSq}\left(M\right) = \sum_{i : \operatorname{Fin}\left(d\right)} \sum_{j : \operatorname{Fin}\left(d\right)} \operatorname{ite}\left(i = j, 0, \operatorname{normSq}\left(M (i, j)\right)\right)$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.offSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

offSq is the corresponding sum over unequal row and column indices.

**Definition 1.3 (survivalLoss).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right), v \in \operatorname{Fin}\left(d\right) \to \mathbb{C},\; \operatorname{survivalLoss}\left(M, v\right) = \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(\operatorname{mulVec}\left(M, v\right) (i)\right) - \operatorname{normSq}\left(\sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{conj}\left(v (i)\right) \cdot \operatorname{mulVec}\left(M, v\right) (i)\right)$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.survivalLoss` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The survival loss is the squared norm of Cv minus the squared modulus of its inner product with the unit probe v. For a complete Kraus family its sum is the loss of the rank-one survival event.

**Definition 1.4 (probeLoss).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right), v \in \operatorname{Fin}\left(d\right) \to \mathbb{C},\; \operatorname{probeLoss}\left(M, v\right) = \operatorname{offSq}\left(M\right) + \operatorname{survivalLoss}\left(M, v\right)$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.probeLoss` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate losses sum to offSq. The additional probe contributes survivalLoss, so there are d+1 survival events.

**Lemma 1.5 (residual_identity).**

$$\forall d \in \mathbb{N}, x \in \operatorname{Fin}\left(d\right) \to \mathbb{C}, v \in \operatorname{Fin}\left(d\right) \to \mathbb{C},\; \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(v (i)\right) = 1 \Rightarrow \operatorname{let} c := \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{conj}\left(v (i)\right) \cdot x (i); \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(x (i) - c \cdot v (i)\right) = \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(x (i)\right) - \operatorname{normSq}\left(c\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.residual_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a unit vector v, subtracting the orthogonal projection of x onto v reduces its squared norm by exactly the squared modulus of their complex inner product.

**Lemma 1.6 (hs_split).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right),\; \operatorname{hsSq}\left(M\right) = \operatorname{offSq}\left(M\right) + \sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(M (i, i)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.hs_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separating the diagonal entries gives the Hilbert--Schmidt decomposition.

**Theorem 1.7 (sparse_probe_coercivity).**

$$\forall d \in \mathbb{N}, M \in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right), v \in \operatorname{Fin}\left(d\right) \to \mathbb{C}, mu \in \mathbb{R},\; \left(0 < d \land \left(\sum_{i : \operatorname{Fin}\left(d\right)} \operatorname{normSq}\left(v (i)\right) = 1 \land \left(0 < mu \land \left(\forall i \in \operatorname{Fin}\left(d\right),\; mu \le \operatorname{normSq}\left(v (i)\right)\right)\right)\right)\right) \Rightarrow \frac{mu}{2 + mu} \cdot \left(\operatorname{hsSq}\left(M\right) - \frac{\operatorname{normSq}\left(\operatorname{trace}\left(M\right)\right)}{d}\right) \le \operatorname{probeLoss}\left(M, v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.sparse_probe_coercivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be the complex inner product of v with Cv, and let B be the off-diagonal part of C. The diagonal residual (Cii-c)vi is (Cv-cv)i-(Bv)i. Its squared norm is at most twice the sum of the two squared norms. The unit-vector Cauchy--Schwarz estimate bounds the squared norm of Bv by offSq. Full support bounds the unweighted diagonal residual by its weighted counterpart divided by mu. The trace mean minimizes the unweighted residual, giving the displayed coefficient mu/(2+mu). The argument allows arbitrary complex matrices; no real, Hermitian, or unital condition is present.

## The sharp two-fidelity process bound in every dimension

Fiurášek and Sedlák give a tight two-qubit bound and ask whether their multi-qubit construction is optimal. The following argument gives the exact minimum over all channels on a complex space of dimension d ≥ 2. Write F for average computational-basis survival fidelity, G for uniform-superposition survival fidelity, and T for process fidelity against the reference unitary. Compare the outputs after applying the inverse reference unitary. Every pair (F,G) in the unit square has an attaining channel.

Let R = d − 1, c = (d²F − R² − 1)/2 and c₀ = −G + √((1−G)(R²−G)). The minimum is zero for c ≤ c₀. For c ≥ c₀ it is the square of [(1+c)√G − √((1−G)(R²−c²))]/d. At the boundary both formulas give zero. For d a power of two, this reproduces Eqs. (55) and (56) of the paper.

Use the normalized Choi matrix J with the input factor first, so its input marginal is I/d. Write s for the uniform unit vector, g = s ⊗ s, Φ = Σᵢ |ii⟩/√d, and D for the projection onto the span of |ii⟩. Thus F = Tr(JD), G = d⟨g,Jg⟩ and T = ⟨Φ,JΦ⟩. The input projections P = |s⟩⟨s| ⊗ I and Q = I−P have masses 1/d and R/d under J. Write Φ = g/√d + √(R/d)v for the unit vector v in the Q sector. By the reverse triangle inequality for J^(1/2), ⟨v,Jv⟩ ≥ h²/(dR) for h = d√T−√G, so |h| ≤ R.

Take an orthonormal basis xⱼ of the diagonal subspace orthogonal to Φ. The compression of P to this subspace is I/d, because its matrix elements between |ii⟩ and |kk⟩ equal δᵢₖ/d. The normalized projections zⱼ = √d P xⱼ and wⱼ = √(d/R) Q xⱼ are orthonormal frames perpendicular to g and v in their respective sectors. The squared norms of J^(1/2) applied to these frames sum to at most (1−G)/d and (R²−h²)/(dR), respectively. Taking the triangle inequality in the direct sum on the index j gives F−T ≤ [√(1−G) + √(R²−h²)]²/d². Expanding gives c ≤ √G h + √(1−G)√(R²−h²).

Since h ≥ −√G, the increasing branch of the upper semicircle expression starts at c₀ and reaches R at h = R√G. For c ≥ c₀ the least feasible h is c√G − √((1−G)(R²−c²)), as follows by writing h/R as a cosine with angle in [0,π]. This also handles G = 0 and G = 1. Converting h back to T gives the bound.

For attainment, set a = √(G/d), b = h/√(dR), p = (1−G)/d and q = R/d−b². Use the Choi matrix given by the sum of outer products of ξ = ag+bv and ηⱼ = √(p/R) zⱼ+√(q/R) wⱼ. It is positive with trace one and with input mass 1/d in the s direction. Simultaneous permutations fix ξ and act identically on the z and w frames, so the input marginal has constant diagonal and constant off-diagonal. Its s mass and trace then force the marginal to be I/d. The constructed matrix attains equality in the diagonal-subspace bound.

At h = −√G the construction gives T = 0 and c = c₀. A cyclic shift unitary has identically zero basis fidelities and process fidelity, and has G = 1. Postcomposing it with the diagonal roots-of-unity phase gives those same zero fidelities and G = 0. Mix the resulting channels to realize F = T = 0 at any G. Mixing that channel with the threshold channel fills the remaining zero branch.

For a fixed weight on the superposition probe and equal weights on the basis probes, this theorem also gives the exact finite-error envelope discussed by Lin and Li. At fixed T, maximize the weighted fidelity over G using the attained upper formula for F and the domain |d√T−√G| ≤ R. The smallest T whose maximum meets the observed fidelity requirement is the exact certification value. The bound uses static input-output tests and the trace-preserving Choi marginal.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.hsSq`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.hs_split`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.offSq`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.probeLoss`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.residual_identity`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.sparse_probe_coercivity`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.survivalLoss`
