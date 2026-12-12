# Anisotropic planar CHSH rotation

## Abstract

The exact probability of strict planar CHSH violation when Bob rotates uniformly with Alice fixed.

Write e(t) = (cos t, sin t). In the tensor model, Alice's settings at γ and γ + α give p = Tᵀe(γ) and q = Tᵀe(γ + α). The law uses the pointwise bounds ‖p‖² ≤ 1 and ‖q‖² ≤ 1. Bob samples θ uniformly modulo π and uses angles θ and θ + β. The four real correlations are the dot products of p and q with Bob's two unit vectors. The score M(θ) is the greatest absolute single-minus sum of those entries.

**Theorem 1.1 (Disjoint strict arcs and their probability).**

$$\begin{aligned}E=A \cup B, \quad \operatorname{Disjoint}\left(A, B\right)\\A \neq \emptyset \iff 1<U, \quad B \neq \emptyset \iff 1<V\\\forall \theta, [\theta] \in E \iff \operatorname{M}\left(\theta\right)>2\\\frac{\operatorname{vol}\left(E\right)}{\pi}=\frac{2}{\pi}(\operatorname{H}\left(U\right)+\operatorname{H}\left(V\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHRotation.rotation_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yeong-Cherng Liang; Nicholas Harrigan; Stephen D. Bartlett; Terry Rudolph (2010). *Nonclassical correlations from randomly chosen local measurements*. DOI: [10.1103/PhysRevLett.104.050401](https://doi.org/10.1103/PhysRevLett.104.050401). URL: <https://arxiv.org/abs/0909.0990v3>.

*Acknowledgement.* Michael J. W. Hall; Shuming Cheng (2022). *Generalising the Horodecki criterion to nonprojective qubit measurements*. DOI: [10.1088/1751-8121/ac44ee](https://doi.org/10.1088/1751-8121/ac44ee). URL: <https://arxiv.org/abs/2109.09890v3>.

*Acknowledgement.* Joel J. Wallman; Yeong-Cherng Liang; Stephen D. Bartlett (2011). *Generating nonclassical correlations without fully aligning measurements*. DOI: [10.1103/PhysRevA.83.022110](https://doi.org/10.1103/PhysRevA.83.022110). URL: <https://arxiv.org/abs/1012.1737v2>.

*Commentary.*

With c = cos(β/2), s = sin(β/2), and d = |det(p,q)|, the two squared quarter-amplitudes are U = c²‖p‖² + s²‖q‖² + |sin β|d and V = c²‖q‖² + s²‖p‖² + |sin β|d. The shift θ + β/2 writes each score as a single harmonic. The two choices of sign within each row pair have opposite determinant terms. The smaller squared amplitude in each pair is at most the mean of the two, which is at most one.

Write E for the strict violation set and A and B for the open balls with half-widths H(U) and H(V), respectively. The half-width is arccos(1/√z) for z > 1 and zero for z ≤ 1. Each arc is nonempty exactly when its squared quarter-amplitude exceeds one. An angle belongs to the union exactly when M(θ) > 2 for any real representative θ. For the two candidate scores, both their sum and their difference lie in [−4, 4] because each reduces to twice a signed sum of two correlators. This excludes simultaneous strict violations, using the sign argument of Liang et al., Appendix B. Open-ball lengths add, and the Haar mass is π.

Hall and Cheng's Theorem 1 optimizes the frames at fixed openings. Here Alice's directions relative to the tensor are held fixed. For an isotropic tensor T = vI and orthogonal openings the two squared amplitudes are 2v², which gives the isotropic orthogonal law used by Wallman, Liang and Bartlett.

**Theorem 1.2 (Two, one, and zero arcs for the same tensor).**

$$\begin{aligned}T=\operatorname{diag}\left(1, \frac{1}{2}\right), \alpha=\beta=\frac{\pi}{3}\\\gamma=-\frac{\pi}{6} \Rightarrow (U, V)=(\frac{19}{16}, \frac{19}{16})\\\gamma=0 \Rightarrow (U, V)=(\frac{79}{64}, \frac{61}{64})\\\gamma=\frac{\pi}{3} \Rightarrow (U, V)=(\frac{13}{16}, \frac{13}{16})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHRotation.example_orientations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take T = diag(1, 1/2) in (Z, X) order and set both openings to π/3. At γ = −π/6 the Alice bisector points along Z and the pair (U,V) is (19/16, 19/16). Both disjoint strict arcs are nonempty. At γ = 0 the pair is (79/64, 61/64) and only the U arc is nonempty. At γ = π/3 the bisector points along X and the pair is (13/16, 13/16), so both arcs are empty. In each case E is the disjoint union of A and B, and their nonemptiness and normalized measure follow the displayed rotation law. The respective probabilities are 4H(19/16)/π, 2H(79/64)/π, and zero.

## References

- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHRotation.example_orientations`
- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHRotation.rotation_law`
