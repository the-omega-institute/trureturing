# Anisotropic planar CHSH rotation

## Abstract

The exact probability of strict planar CHSH violation when Bob rotates uniformly with Alice fixed.

Write e(t) = (cos t, sin t). In the tensor model, Alice's settings at γ and γ + α give p = Tᵀe(γ) and q = Tᵀe(γ + α). The law uses the pointwise bounds ‖p‖² ≤ 1 and ‖q‖² ≤ 1. Bob samples θ uniformly modulo π and uses angles θ and θ + β. The four real correlations are the dot products of p and q with Bob's two unit vectors. The score M(θ) is the greatest absolute single-minus sum of those entries.

**Theorem 1.1 (Disjoint strict arcs and their probability).**

$$\begin{aligned}E=A \cup B, \quad \operatorname{Disjoint}\left(A, B\right)\\A \neq \emptyset \iff 1<U, \quad B \neq \emptyset \iff 1<V\\\forall \theta, [\theta] \in E \iff \operatorname{M}\left(\theta\right)>2\\\frac{\operatorname{vol}\left(E\right)}{\pi}=\frac{2}{\pi}(\operatorname{H}\left(U\right)+\operatorname{H}\left(V\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHRotation.rotation_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yeong-Cherng Liang; Nicholas Harrigan; Stephen D. Bartlett; Terry Rudolph (2010). *Nonclassical correlations from randomly chosen local measurements*. DOI: [10.1103/PhysRevLett.104.050401](https://doi.org/10.1103/PhysRevLett.104.050401). URL: <https://arxiv.org/abs/0909.0990v3>.

*Acknowledgement.* Michael J. W. Hall; Shuming Cheng (2022). *Generalising the Horodecki criterion to nonprojective qubit observables*. DOI: [10.1088/1751-8121/ac44ee](https://doi.org/10.1088/1751-8121/ac44ee). URL: <https://arxiv.org/abs/2109.09890v3>.

*Acknowledgement.* Joel J. Wallman; Yeong-Cherng Liang; Stephen D. Bartlett (2011). *Generating nonclassical correlations without fully aligning measurements*. DOI: [10.1103/PhysRevA.83.022110](https://doi.org/10.1103/PhysRevA.83.022110). URL: <https://arxiv.org/abs/1012.1737v2>.

*Commentary.*

With c = cos(β/2), s = sin(β/2), and d = |det(p,q)|, the squares of half the dominant CHSH harmonic amplitudes are U = c²‖p‖² + s²‖q‖² + |sin β|d and V = c²‖q‖² + s²‖p‖² + |sin β|d. The shift θ + β/2 writes each score as a single harmonic. In each row pair the smaller squared half-amplitude is at most the mean c²‖p‖² + s²‖q‖², with p and q interchanged for the second pair. Both means are at most one.

Write E for the strict violation set and A and B for the open balls with half-widths H(U) and H(V), respectively. The center of A is [arg(v) − β/2], where v is the larger-norm midpoint coefficient cp ± sJq and J(x,y) = (−y,x). Lean chooses the minus sign when sin β · det(p,q) ≥ 0 and the plus sign otherwise. The center of B uses the same rule with p and q interchanged. Brackets denote classes modulo π. The half-width is arccos(1/√z) for z > 1 and zero for z ≤ 1. Each arc is nonempty exactly when its squared half-amplitude exceeds one. An angle belongs to the union exactly when M(θ) > 2 for any real representative θ. For the two candidate scores, both their sum and their difference lie in [−4, 4] because each reduces to twice a signed sum of two correlators. This excludes simultaneous strict violations, using the sign argument of Liang et al., Appendix B, Eqs. (19)–(23) of arXiv:0909.0990v3. Open-ball lengths add, and the Haar mass is π.

Hall and Cheng's Theorem 1 in §3.2 of arXiv:2109.09890v3 assumes unbiased observables. It gives an attained bound for fixed strengths and relative angles, with the optimizing frames given in Appendix A, Eq. (65). The rotation law fixes Alice's frame relative to the tensor and measures Bob's rotation.

**Theorem 1.2 (Orientation-independent amplitudes for orthogonal pairs).**

$$\begin{aligned}\alpha=\beta=\frac{\pi}{2}, \quad U=V=\frac{F}{2}+D\\\forall s_{1},s_{2} \in \mathbb{R}, F=\left(s_{1}\right)^{2}+\left(s_{2}\right)^{2} \land D=s_{1}s_{2} \Rightarrow U=V=\frac{(s_{1}+s_{2})^{2}}{2}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHRotation.orthogonal_openings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joel J. Wallman; Yeong-Cherng Liang; Stephen D. Bartlett (2011). *Generating nonclassical correlations without fully aligning measurements*. DOI: [10.1103/PhysRevA.83.022110](https://doi.org/10.1103/PhysRevA.83.022110). URL: <https://arxiv.org/abs/1012.1737v2>.

*Commentary.*

Take any real planar tensor T and any real γ with both openings π/2. The two transformed directions are the rows of T after a determinant-one orthogonal row rotation. Their summed squared norm is F, the squared Frobenius norm of T, and their absolute determinant is D = |det T|. The displayed implication takes the sum-of-squares and product identities for the two real inputs as premises. The singular values of a real planar tensor satisfy those identities by taking the trace and determinant of TᵀT. For T = vI the common squared half-amplitude is 2v², including the unit-strength Bell-state case of Wallman, Liang and Bartlett, §II.A.2, Eqs. (12)–(14) of arXiv:1012.1737v2, up to the azimuth convention.

**Theorem 1.3 (The diagonal tensor law at openings π/3).**

$$\begin{aligned}T=\operatorname{diag}\left(1, \frac{1}{2}\right), \quad \alpha=\beta=\frac{\pi}{3}\\U=\frac{3}{4}\operatorname{L}\left(p\right)+\frac{1}{4}\operatorname{L}\left(q\right)+\frac{3}{8}, \quad V=\frac{3}{4}\operatorname{L}\left(q\right)+\frac{1}{4}\operatorname{L}\left(p\right)+\frac{3}{8}\\E=A \cup B, \quad \operatorname{Disjoint}\left(A, B\right)\\A \neq \emptyset \iff 1<U, \quad B \neq \emptyset \iff 1<V\\\forall \theta, [\theta] \in E \iff \operatorname{M}\left(\theta\right)>2\\\frac{\operatorname{vol}\left(E\right)}{\pi}=\frac{2}{\pi}(\operatorname{H}\left(U\right)+\operatorname{H}\left(V\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHRotation.diagonal_pi_div_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For T = diag(1, 1/2) in (Z, X) order, p = (cos γ, (sin γ)/2) and q = (cos(γ + π/3), sin(γ + π/3)/2). With both openings π/3, the amplitude and strict arc formulas hold for every real γ. Here L denotes squared Euclidean length, and E, A, B, H and M have the meanings above.

Use the two-qubit correlation tensor of Quantum Geometry §13.2 for the normalized state cos(π/12)|00⟩ + sin(π/12)|11⟩. The operator Z⊗Z fixes both basis components, so its expectation is one. The operator X⊗X swaps them, giving expectation 2 cos(π/12) sin(π/12) = sin(π/6) = 1/2. The mixed operators Z⊗X and X⊗Z map both components into the orthogonal span of |01⟩ and |10⟩, so their expectations vanish. This calculation identifies the planar block in (Z, X) order. The kernel-checked theorem starts from that explicit tensor.

The following rational pairs are checked Lean applications of the all-γ law. At γ = −π/6 the Alice bisector points along Z and the pair (U,V) is (19/16, 19/16). Both disjoint strict arcs are nonempty. At γ = 0 the pair is (79/64, 61/64) and only the U arc is nonempty. At γ = π/3 the bisector points along X and the pair is (13/16, 13/16), so both arcs are empty. The respective probabilities are 4H(19/16)/π, 2H(79/64)/π, and zero.

## References

- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHRotation.diagonal_pi_div_three`
- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHRotation.orthogonal_openings`
- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHRotation.rotation_law`
