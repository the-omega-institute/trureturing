---
bibkey: salazar2025dephasing
authors: R. Salazar; F. Shahbeigi
year: 2025
title: "Dephasing noise simulation for coherence-generating devices"
doi: 10.1088/1402-4896/adda94
url: https://arxiv.org/abs/2403.19247v1
claim: "A dephasing superchannel multiplies Choi matrices entrywise by a Gram matrix C. The paper calls an implementation's memory passive when its marginal after encoding does not depend on the input. It proves that for qubit channels a passive memory realizes exactly the classical Gram matrices Σ q_i C₁⁽ⁱ⁾ ⊗ C₂⁽ⁱ⁾, and leaves open whether a passive memory is equivalent to a classical memory in every dimension."
strata_touched:
  - D5/S3/QuantumChannels/PassiveMemoryNonclassicalRefutation
license: citation-only
triage: anchor
---

# Salazar and Shahbeigi, dephasing noise simulation for coherence-generating devices

R. Salazar and F. Shahbeigi, *Dephasing noise simulation for coherence-generating devices*, Phys. Scr. **100** (2025) 085110; arXiv:2403.19247v1 (28 March 2024; quant-ph).

## Verified locator

DOI: 10.1088/1402-4896/adda94 (open access; received 21 August 2024, published 31 July 2025).
Primary versions read: https://arxiv.org/abs/2403.19247v1 (the only arXiv version) and the journal PDF.
Source: https://arxiv.org/pdf/2403.19247v1 (text read from the PDF):
- Eq. (9), the implementation;
- Definition 2, passive memory;
- Proposition 1;
- §V.C, the open question;
- §V.D, the incoherent-memory argument.

## Source statements

Definition 2: "Whenever a superchannel implemented as in (9), has a memory: σ := Tr₁[N_en(ϱ ⊗ τ)], such that σ is always independent of the system's input ϱ, we say the superchannel's memory is passive and otherwise active."

Proposition 1: "Let Ξ_C be a dephasing superchannel acting on qubit channels with C being its associated 4 × 4 Gram matrix … Then, the following are equivalent: (i) Ξ_C can be realized employing some passive memory. (ii) C = Σ q_i C₁^{(i)} ⊗ C₂^{(i)}. (iii) C₀₁ has a fixed diagonal entry."

§V.C: "The above proposition proves that the noise imposed by a passive memory in the qubit case is realizable by applying some dephasing channels as pre- and post-processing chosen according to some classical memory. It remains open to prove if the same holds in higher dimensions as well, i.e., whether a passive memory in any dimension is equivalent to a classical memory."

§V.D: "Note, that taking ρ incoherent in (29), since N_en is MIO, the subsequent memory σ is also incoherent. Because σ is passive, the above holds for any ρ, and then the simulation must be equivalent to that of a classical memory i.e. C = Σ q_i C₁^{(i)} ⊗ C₂^{(i)}."

## Minimum deterministic phase records at fixed boundary times

The source gives mixtures of product dephasing Gram matrices. A tester retaining one Choi probe per interval identifies the averaged product Choi state. Its minimum deterministic-phase record is the length of its decomposition into equatorial product rays. For two intervals this length equals rank by the real two-qubit concurrence construction. For three Gaussian increments with positive-definite covariance on the full three-dimensional space, the lower bound is eight. An explicit eight-path moment map is locally invertible near independent increments and gives a quantitative sufficient high-dispersion condition. For four intervals the full classical moment body already has generic full-rank members that need more than sixteen phases. The unrestricted correlated three-Gaussian-increment question remains open. [Caves, Fuchs and Rungta](https://arxiv.org/abs/quant-ph/0009063) · [Milz, Pollock and Modi](https://arxiv.org/abs/1708.00769) · [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#exact-finite-records-for-fixed-dephasing-intervals) · [Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

## Entropy rates of exact deterministic phase records

The maximal admissible branch weight from the inverse Choi operator bounds the entropy rate even if simulator labels are correlated across repeated blocks. For two intervals the classical record rate reaches the quantum output entropy exactly when every positive eigenspace has a product orthonormal basis. A finite spectral witness gives a strict rate gap for correlated Gaussian increments, and a four-ray construction matches the sharp linear weak-covariance lower order. Rank-two supports and the uniform common phase give exact rate examples. This uses pure deterministic branches in the exact phase-path model. The classical exact common entropy and the pure-state max-relative entropy supply related tools. [Kumar, Li and El Gamal](https://arxiv.org/abs/1402.0062) · [Datta](https://arxiv.org/abs/0803.2770v3) · [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#entropy-rate-of-exact-deterministic-phase-records) · [Lean #1211](https://github.com/the-omega-institute/trureturing-requests/issues/1211)

## Approximation in adaptive and Choi observations

For an independently repeated common phase on a cyclic grid of at most one more point than the number of windows, a coherent Fourier tester assigns orthogonal outputs to the grid phases. It fixes the minimum Shannon entropy within any adaptive observation error to the entropy of the steepest approximation of the target word law. This converse allows arbitrary deterministic window phases and correlated simulator labels. At fixed positive error the rate is (1−ε)H(q) for adaptive processing and (1−ε)S(ρ) for normalized Choi trace error, where q is the phase law and ρ the retained Choi state. The Choi rate uses pure-state soft covering. In vanishing error, only the adaptive criterion forces the full conditional erasure entropy rate H(q)−S(ρ) given the retained Choi output. The work interpretation uses the same degenerate-memory reset assumptions as the exact model. [Approximate majorization](https://arxiv.org/abs/1706.05264) · [Quantum soft covering](https://doi.org/10.1109/TIT.2023.3307437) · [Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#approximate-phase-records-under-adaptive-observation) · [Lean #1214](https://github.com/the-omega-institute/trureturing-requests/issues/1214)

## Low dispersion near rank-two Gaussian covariance

Three centered Gaussian increments have an exact eight-path record for all sufficiently small overall scale and sufficiently small independent normal variance near a plane with nonzero relation coefficients. The proof first matches all planar moments through degree five and one specified squared cubic with eight positive nodes. In the phase observations, a joint rescaling of the dispersion and the normal variance preserves an invertible moment derivative. This covers every relative speed of approach to a fixed nonresonant plane. An exact character relation handles fixed slopes of modulus one. Eight paths are necessary at positive normal variance and in the nonresonant planar limit. General positive-definite covariance remains open. [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#eight-phase-paths-near-a-low-dispersion-gaussian-plane) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

For the zero-sum Gaussian ray of common variance \(v>0\) and pair covariance \(-v/2\), the optimum is seven paths for every variance. The measured characters form three nonzero orbits. One central point and a six-point orbit match all of them. The orbit representative comes from a self-inversive cubic whose discriminant is strictly negative for every \(a=\exp(-v/2)\) in \((0,1)\). This settles the rank-seven subcase along the equal-variance ray. [Analytic proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-optimal-paths-for-equal-variance-zero-sum-phases) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205) · [Unitary trace geometry](https://arxiv.org/abs/math-ph/0609082) · [Hexagonal cubature](https://arxiv.org/abs/0712.3093)

Every positive equal-variance zero-sum Gaussian covariance has a relative open neighborhood of rank-optimal seven-path records. Inversion reduces the observations to quadratic moments on the surface \(x^2+y^2+z^2-2xyz=1\). The four cosine vectors form a tetrahedron. Tangential derivative constraints at its three cyclic vertices yield an invertible system whose determinant is controlled by their Vandermonde product. Near the uniform seven-point grid a separate Fourier inversion gives the explicit sufficient condition \(\min\operatorname{Var}(k\cdot\Theta)\ge 2\log(41600)\) on nonzero restricted frequencies, with no equality requirement on the variances. [Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-at-unequal-covariance-and-near-haar-moments) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

For every shape with strictly negative pair covariances, seven paths also suffice at all sufficiently small positive dispersion. A center-and-hexagon rule matches planar moments through degree five. The negative covariances permit rotating the hexagon to match the one further squared cubic moment, with a nonzero angular derivative. That derivative completes the moment Jacobian for exact trigonometric lifting. [Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-at-low-dispersion-with-negative-pair-covariances)

For every rank-two zero-sum shape, seven paths already suffice at all sufficiently small positive dispersion. The rule places a weight of order (t^4) at the conjugation-fixed torus phase ((pi,-pi,0)) after a coordinate permutation. It supplies the missing fourth moment of three conjugate pairs near the origin. A three-node Jacobi spectral measure on the perpendicular coordinate matches the remaining moments, and its free diagonal entry matches the squared cubic at a simple root. A nonsingular ten-row derivative lifts the rule to the measured trigonometric moments. [Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-at-low-dispersion-for-every-zero-sum-shape) · [Jacobi-matrix quadrature](https://doi.org/10.1090/S0025-5718-69-99647-1) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

In the rank-two zero-sum Gaussian model, the largest exact deterministic
atom weight tends to \(1/2\) at vanishing phase scale. A uniform
Christoffel bound comes from the six quadratic-limit features. A
radius-two hexagon and an additional conjugate pair of weight of order
\(t^6\) give positive exact records whose central mass reaches the
limit. Separation in the positive moment cone proves exact
multiplicativity of the largest atom weight across independent
target blocks, including correlated simulator labels. Thus the
optimal min-entropy rate tends to one bit while the Choi entropy
tends to zero. This concerns the retained adaptive observations and
uses separate degenerate-memory reset hypotheses for work accounting.
[Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#one-bit-min-entropy-limit-for-zero-sum-phase-records) · [Christoffel variational principle](../Estimation/simon2008christoffel.md) · [Lean request #1237](https://github.com/the-omega-institute/trureturing-requests/issues/1237)

With any fixed positive floor on the nonzero measured variances, seven
exact paths are optimal once the largest covariance eigenvalue is
sufficiently large. Escape limits are Haar or one of two single-frequency-line
families. Subtract the identity corner and use a three-dimensional
commuting self-adjoint pair for each residual moment matrix. Exact
Jacobians lift both constructors to neighborhoods in the full even
moment space. This allows arbitrarily small fixed measured variances
along a direction of covariance escape.
[Proof and explicit matrices](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-at-large-maximum-variance-with-a-measured-variance-floor) · [Commuting extensions](https://arxiv.org/abs/math/0408076) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

Semialgebraic growth of the interior radii at the two limiting moment
curves lets the measured variance floor decay exponentially in the
maximum eigenvalue. The other observed moments decay faster by the
finite angular separation of the measured frequencies.
[Vanishing-floor proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-with-a-vanishing-measured-variance-floor)

For centered rank-two Gaussian noise on the zero-sum plane, seven
deterministic phase paths suffice whenever the largest covariance
eigenvalue is at least a universal finite threshold. The result permits
arbitrarily small positive measured variances at that eigenvalue.
For the long measured frequency, cancellation before rescaling yields
an invertible moment derivative. For the short measured frequency the
limiting derivative has rank nine, and the covariance correction lies
on the attainable side of its quadratic fold. The construction is
exact on the product-one phase torus, with Gram rank seven giving the
matching lower bound. The fixed-schedule assumption and the unresolved
bounded dispersion region are as stated in the proof. On the rank-one
boundary, compactness gives seven paths in the exterior when the
restricted frequencies are distinct. The two resonant directions
have exact counts of five and three at every positive variance by a
finite Toeplitz shift.
[No-floor proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-paths-without-a-measured-variance-floor) · [Lean request #1205](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

The resonant construction uses the classical one-level Toeplitz Vandermonde decomposition. [Carathéodory–Fejér context](https://arxiv.org/abs/1505.02510)

For a centered Gaussian covariance positive on the zero-sum plane,
equality of two marginal variances is sufficient for exact deterministic
record length seven at every dispersion. Subtract the maximal weight
at a fixed torus phase and realize the rank-three residual as the joint
spectral measure of two commuting self-adjoint matrices. An exact
coefficient sign calculation and compactness cover the whole positive
sector. The implicit function theorem also gives open neighborhoods at
the points with nonzero elimination pivots and strict spectral bounds.
The middle-dispersion region with three distinct marginal variances
outside the established neighborhoods remains open.
[Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-optimal-paths-with-two-equal-marginal-variances) · [Lean request and exact symbolic verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1205)

At zero pair covariance the independent Gaussian attenuations are
`A,B,AB`. For all `0<A,B<1` the exact minimum is seven deterministic
paths, and an optimal rule contains zero with the maximal inverse-Gram
mass. The proof uses a symbolic cubic, global sign certificates, and
exact kernel orthogonality, then compactness at exceptional lifting
parameters. The unrestricted positive planar covariance question
remains open.
[Proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-optimal-paths-on-the-independent-pair-covariance-boundary) · [Exact certificate and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1205#issuecomment-7354794551)
A nonzero product of intrinsic intersection Jacobians gives two-sided
continuation at every independent-pair covariance for symmetric rules
with zero fixed. Compact positive variance rectangles admit a uniform
band width. The exact resultant quotient extends through exceptional
parameters of the lifting coordinates.
[All-parameter proof and exact certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1205#issuecomment-7361688595)

A full even-and-odd Jacobian certificate gives two-sided continuation
around a dense open portion of the independent locus. Rules there allow
any sufficiently nearby prescribed node, including choices that yield
an asymmetric rule with no conjugation-fixed atom.
[Continuation proof and exact derivative certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1205#issuecomment-7357019901)

Along the rank-one direction (1,2,−3), a positive Gauss–Radau rule
has an invertible ten-even-moment Jacobian at every positive scale.
Consequently a neighborhood of each compact positive scale interval
has seven optimal paths for positive planar covariance. The fixed
corner is (π,0,−π), with three conjugate pairs.
[Scribe result](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#seven-optimal-paths-near-the-rank-one-direction-123) · [Proof and exact certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1205#issuecomment-7365965185)
