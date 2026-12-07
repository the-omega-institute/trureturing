---
bibkey: grimaldi2026finiteentropy
authors: Guglielmo Grimaldi
year: 2026
title: "Constraining large N CFTs from holographic entanglement"
doi: 10.48550/arXiv.2611.41674
url: https://arxiv.org/abs/2611.41674v1
claim: "The large-N dihedral holographic entropy inequalities imply vacuum free-energy dominance below a specified temperature on the sphere and bound the ratio of two CFT3 vacuum observables."
strata_touched: []
license: citation-only
triage: anchor
---

# Finite-region entropy and vacuum free energy

Grimaldi takes the large-region-count limit of equal azimuthal lunes and uses the first vacuum modular shape variation at the hemisphere. The resulting large-N inverse-temperature threshold on the unit sphere is π Vol(S^(d−1))/Vol(S^(d−2)). The outlook asks what spectral constraints additional families of holographic entropy inequalities can supply. [Grimaldi, §§2 and 4.5](https://arxiv.org/html/2611.41674v1#S2)

At fixed odd region count n, the larger of the two complementary lunes is inside a spherical cap of polar radius π/2+π/(2n). Monotonicity of the purifier mutual information and nested-cap relative entropy gives the exact finite balance L+(β−Bₙ)U+n(Pₙ+Qₙ)=−rₙ, with Bₙ=2πn tan(π/(2n)). Here L is the vacuum-normalized log partition function, U is the excess energy, rₙ is the measured dihedral residual, and Pₙ and Qₙ are nonnegative information terms. The full cap modular generator supplies the energy term. The threshold tends to π², so the finite sandwich leaves an open interval for d≥3 below π² and above the original coefficient. [Blanco and Casini](https://arxiv.org/abs/1309.1121) · [Herzog](https://arxiv.org/abs/1407.1358) · [Faulkner et al.](https://arxiv.org/abs/1605.08072)

For finite product Hamiltonians of the same local dimension, matching all regional entropies at one temperature leaves the vacuum Gibbs weight undetermined. The countermodels satisfy the holographic cone inequalities by graph realization and distinguish the entropy-only question from the finite CFT certificate. [Holographic entropy cone](https://arxiv.org/abs/1505.07839)

[Analytic proof](../../Blueprint/D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md#finite-region-entropy-bounds-on-cft-free-energy) · [Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1202)

## Finite-lune improvement using null cuts

Enclosing the larger spherical lune by a null-cone cut of polar radius l with cot l=−tan(π/(2n))(1+|u₂|)/2 lowers the finite threshold to π n tan(π/(2n))(1+η_d), where η_d is the equatorial average of |u₂|. The support inequality on the two constituent hemispheres establishes causal inclusion. The full modular weight follows from the exact null-cut kernel. Rotational symmetry, conformal pressure and the purifier information bound yield the finite energy certificate. Its limit is the midpoint between the earlier cap threshold and Grimaldi's infinitesimal threshold, giving finite certification in the upper part of the previous range. [Casini, Testé and Torroba](https://arxiv.org/html/1703.10656v4#S3.E26) · [Analytic proof](../../Blueprint/D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md#improved-finite-lune-certificate-from-null-modular-data) · [Lean #1209](https://github.com/the-omega-institute/trureturing-requests/issues/1209)

## Finite certificate on a spacelike Cauchy graph

An explicit azimuthally invariant Cauchy graph makes the larger lune causally equivalent to a single null cut with cot l=−tan(π/(2n))|u₂|. The full modular balance has finite coefficient β* tan(π/(2n))/(π/(2n)). This approaches Grimaldi's threshold and supplies a finite certificate for every β above it when the measured or assumed dihedral residual on that graph is controlled. The previous equal-time certificate uses the flat-slice residual. [Analytic proof](../../Blueprint/D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md#finite-cyclic-certificate-on-a-spacelike-slice) · [Lean #1209](https://github.com/the-omega-institute/trureturing-requests/issues/1209)
