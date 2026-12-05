---
bibkey: chen2026noisyquantummemory
authors: Miaojiang Chen; Wenjing Xiao; Haiqiang Chen; Jiarong Liang; Anfeng Liu; Zhenrong Zhang; Athanasios V. Vasilakos; Saif Al-Kuwari; Ahmed Farouk; H. Herbert Song
year: 2026
title: Noise threshold for learning with quantum memory
doi: 10.48550/arXiv.2611.34474
url: https://arxiv.org/abs/2611.34474v1
claim: "Conjecture 1 asks whether the unoptimized sandwiched Rényi-2 coherent information is additive for Pauli memory channels."
strata_touched:
  - D5/S3/Quantum/Information/NoisyMemory/ParityResolventChord
  - D5/S3/Quantum/Information/NoisyMemory/StabilizerProductTilt
license: citation-only
triage: anchor
---

# Noise threshold for learning with quantum memory

## Verified locator

- [Pinned arXiv record](https://arxiv.org/abs/2611.34474v1) and [DOI](https://doi.org/10.48550/arXiv.2611.34474).
- [Conjecture 1](https://arxiv.org/html/2611.34474v1#Thmconjecture1) gives the all-input Pauli-channel additivity question. [Eq. (15)](https://arxiv.org/html/2611.34474v1#Sx4.E15) computes the collision quantity for stabilizer-code probes.

## Dephasing with arbitrary inputs

For a bipartite density operator \(\rho_{RB}\), put
\(F(\rho,\sigma)=\operatorname{Tr}(\rho\sigma^{-1/2}\rho\sigma^{-1/2})\)
with inverses on the support of \(\sigma\).
Take \(\sigma=I_R\otimes\rho_B\) to recover the collision quantity \(K\)
from Eq. (1). Let \(D_a\) preserve the even block and attenuate the odd
block by \(a\) under conjugation by a self-adjoint unitary. On a qubit
this is dephasing in its corresponding basis.

The collision quantity has an upper chord under simultaneous
attenuation of the state and its reference,
\[
 F(D_a\rho,D_a\sigma)\le
 (1-a^2)F(D_0\rho,D_0\sigma)+a^2 F(\rho,\sigma),\qquad 0\le a\le 1.
\]
To see this, first take \(\sigma\) strictly positive. The geometric
kernel on Hilbert–Schmidt space is the arcsine average of
\((tL_\sigma+(1-t)R_\sigma)^{-1}\). The scalar integral for positive
eigenvalues \(x,y\) is
\[
 \frac{1}{\pi}\int_0^1\frac{dt}{\sqrt{t(1-t)}[tx+(1-t)y]}=(xy)^{-1/2}.
\]
For each resolvent, the parity splitting gives diagonal blocks
independent of \(a\) and off-diagonal blocks multiplied by \(a\).
The source has odd component \(a r_-\). The inverse quadratic form
maximizes \(2\operatorname{Re}\langle v,r\rangle-\langle v,Av\rangle\).
Scaling the odd trial vector by \(a\) makes this expression affine
in \(a^2\), giving the upper chord by comparing the two suprema.
Regularize \(\sigma\) by \(\varepsilon I\) and pass to the limit on
the support. The joint state is supported on
\(I_R\otimes\operatorname{supp}\rho_B\) by positivity.

Applying the chord at successive qubits with attenuations \(a_i\)
bounds \(K_m\) by a weighted average over untouched sites. A site
is untouched with probability \(a_i^2\). Complete dephasing on the
other sites stores the outcomes of rank-one measurements in
orthogonal flags. Conditional on an outcome, the reference and
the untouched qubits remain in a pure state. For a set \(J\) of
untouched sites, the Schmidt coefficients give
\((\operatorname{Tr}\sqrt{\rho_{B_J}})^2\le 2^{|J|}\).
Averaging gives
\[
 \max_W K_m(W)=\prod_i(1+a_i^2).
\]
The equality uses a product of Bell probes. Signed attenuations
give the same value by a local Pauli conjugation. In the homogeneous
case this establishes Conjecture 1 on the dephasing family for
arbitrary memory marginals.

Lean checks the quadratic variational identity and the upper chord
for the parity blocks. The resolvent integral, support limit and
tensor-product quantum application use the analytic argument above.
The literature search found the positive resolvent representation
and general contraction results. Priority for the composed
sharp dephasing result remains unverified.

[Conjecture 1](https://arxiv.org/html/2611.34474v1#Thmconjecture1) ·
[Temme et al., quantum chi-square divergence](https://arxiv.org/abs/1005.2358) ·
[Hiai et al., resolvent representations](https://arxiv.org/abs/1212.1337) ·
[Hiai and Ruskai, noisy-channel contraction](https://arxiv.org/abs/1508.03551)

## Stabilizer codes with independent bit and phase errors

At site \(i\), let the two independent flip probabilities be \(x_i,z_i\).
Write \(p_i=(1-2x_i)^2\), \(q_i=(1-2z_i)^2\) and
\(\kappa_i=(1+p_i)(1+q_i)/2\). For stabilizer-code probes, the sharp
upper bound is \(\prod_i\max(1,\kappa_i)\). The maximization allows the
number of logical qubits to vary across codes.

Let \(D\) be the binary stabilizer subspace and \(C=D^\perp\) its
symplectic orthogonal. For a uniform \(A\in C\), logical label
\(L=A+D\), and observation \(Y=A+E\), the right side of Eq. (15)
is \(2^k\mathbb E\|P(L\mid Y)\|_2^2\). Each conditional
binary symmetric channel with attenuation \(a\) increases this
posterior moment by at most the increase from revealing the bit
with probability \(a^2\). For a conditional input probability
\(t\) and output probability \(s\),
\(s(1-s)=(1-a^2)/4+a^2t(1-t)\ge t(1-t)\).
The posterior variance comparison remains valid after conditioning
on all other outputs, so the erasure comparison iterates.

For a reveal set \(J\), define \(d(J)\) as the dimension of logical
information recovered by the coordinate projections. It equals
\(\operatorname{rank}\pi_J C-\operatorname{rank}\pi_J D\). Increasing
\(J\) by one coordinate raises \(d\) by at most one.
The complementary projection rank identity gives
\(d(J)+d(\tau(J^c))=2k\), where \(\tau\) exchanges the bit and phase
coordinates at each site. If \(r\) contains the reveal probabilities
\(p_i,q_i\), set \(w_j=1-r_{\tau(j)}\). For \(f=2^d\), the square of
the erasure bound is \(\mathbb E_r f\,\mathbb E_w(1/f)\).

The Boolean product theorem bounds these reciprocal moments by
\(\prod_j\max(1,(1+r_j)(1-w_j/2))\). Conditioning on one coordinate
reduces to the ratio of two positive conditional averages in
\([1,2]\). The resulting scalar function is an affine function
plus a nonnegative multiple of the reciprocal, so the maximum
occurs at an endpoint. The two factors per site give
\(\max(1,\kappa_i)^2\). A Bell probe or a pure stabilizer probe on
each site realizes the corresponding maximum.

Lean checks the product inequality. The stabilizer posterior and
symplectic identifications and the sharp channel endpoint above
use the analytic argument. This includes the independent-noise
CSS case discussed in the paper. The pinned main source refers to
Supplement S7. The supplementary equation itself was unavailable,
so the attribution is to the specialization of Conjecture 1 and
the collision formula in Eq. (15).

[Eq. (15)](https://arxiv.org/html/2611.34474v1#Sx4.E15) ·
[Polyanskiy and Wu, channel comparison and tensorization](https://arxiv.org/abs/1508.06025v4) ·
[Bravyi and Terhal, stabilizer cleaning](https://arxiv.org/abs/0810.1983v2)

## Stabilizer codes with correlated Pauli errors

The stabilizer bound also holds for site-dependent Pauli spectra whose
three eigenvalues, after a Pauli translation, are nonnegative numbers
\(x,y,z\) satisfying \(x\ge yz\), \(y\ge xz\), and \(z\ge xy\).
The single-site factor is \(\max(1,\kappa)\) with
\(\kappa=(1+x^2+y^2+z^2)/2\). Positive depolarizing attenuations
satisfy these inequalities.

In the binary two-dimensional character space, set \(r_g=\lambda_g^2\)
for each nonzero character, \(s=\sum_{g\ne0}r_g\), and \(c=xyz\).
A substitute observation reveals a random character subspace \(H\).
The probabilities for the full space, each line \(g\), and the zero
space are \(c\), \(r_g-c\), and \(1-s+2c\), respectively.
The last expression is the determinant of the Gram matrix of the
constant and two independent characters of the error variable.

The posterior moment is the supremum of a quadratic objective
\(\sum_{\ell,y}(2v_\ell(y)P(\ell,y)-v_\ell(y)^2P(y))\).
In Fourier coordinates, substitute test coefficients
\(\widehat v(g)=\lambda_g\widehat u(g)\). The linear coefficients
are multiplied by \(\lambda_g^2\). A surviving quadratic interaction
with indices \(g,h,g+h\) is multiplied by
\(\lambda_g\lambda_h\lambda_{g+h}\). These are exactly the inclusion
probabilities of the corresponding character spans in \(H\). Thus
the noisy moment is bounded by the average optimum of the substitute
observations. If some eigenvalues vanish, the live characters form a
subgroup. Averaging trial functions over its annihilator leaves the
linear term unchanged and can only improve the negative quadratic
term. This handles the zero eigenvalues.

For product subspaces, symplectic complement exchanges zero and full
space on each site and fixes the three lines. The same rank identity
gives the reciprocal product of moments. At one site, divide the
conditional averages by the one at the zero subspace. In base-two
logarithms their line values \(u_g\) and full-space value \(v\) satisfy
\(0\le u_g\le 1\) and \(u_g\le v\le u_g+1\).
The product with the complementary reciprocal average is a
nonnegative sum of exponentials of affine functions of these logs.
Its maximum occurs at a vertex. The vertices at \(v=0\) and \(v=2\)
give \(1\) and \(\kappa^2\). At \(v=1\) the value is
\((1+b)(1-(b+1-s+c)/2)\) with
\(b=c+\sum_{g\in J}(r_g-c)\) for a subset of lines \(J\).
Complementing \(J\) leaves this expression unchanged. For \(J\) empty,
the Gram determinant bound gives a value at most \(\kappa\).
For a singleton with square \(u\), write the other squares \(a,b'\).
The spectral inequalities give \(a\ge u b'\) and \(b'\ge u a\), hence
\((1+u)^2 a b'\ge u(a+b')^2\).
This gives \(c\ge u(s-u)/(1+u)\), which bounds the vertex value by
\(\kappa\). Induction over sites proves the sharp product bound.
A Bell or pure stabilizer probe at each site attains it.

The physical negative depolarizing interval \([-1/3,0]\) is a
mixture of complete depolarization and three basis pinchings with
output Pauli flips. At attenuation \(-a\) the mixture has weights
\(1-3a\) and \(a\) for each pinching. Revealing the independent
mixture choices can only increase the squared posterior norm by
conditional Jensen. Conditional on these choices, the channels
obey the spectral inequalities after Pauli translations, and
each of the four possibilities has single-site factor one.
The same product bound therefore applies with any combination of
negative depolarizing sites and the allowed nonnegative spectra.

The correlated extension is analytic. The search found no identical
statement in the reviewed literature. The priority question remains
open, as does the unrestricted Pauli conjecture.

[Conjecture 1](https://arxiv.org/html/2611.34474v1#Thmconjecture1) ·
[Eq. (15)](https://arxiv.org/html/2611.34474v1#Sx4.E15)

## Marginals supported on one Pauli direction

Let \(P\) be a nonidentity Hermitian Pauli string on a memory of dimension
\(d=2^m\). For a marginal \(W=(I+tP)/d\) with \(|t|\leq 1\) and
independent physical Pauli noise across the memory sites, the collision
quantity satisfies
\[
K(W)\leq\prod_i\max(1,\kappa_i),\qquad
\kappa_i=\frac{1+\lambda_{X,i}^2+\lambda_{Y,i}^2+\lambda_{Z,i}^2}{2}.
\]
This covers every one-generator stabilizer code and arbitrary site-dependent
Pauli spectra, including spectra outside the product inequalities above.

For any Pauli channel, Eq. (12) reduces to four sums over pairs of errors
whose labels differ by zero or \(P\). With \(\alpha\) the channel's
attenuation of \(P\), the expression is convex in
\((1-t^2\alpha^2)^{-1/2}\) when \(0<|\alpha|<1\). Its maximum is
attained at the maximally mixed marginal or a projector onto one
eigenspace of \(P\). The same endpoint principle holds at
\(\alpha=0\) and at \(|\alpha|=1\), using the inverse on the support.

The one-generator endpoint for product noise reduces to a sum of two
products of real numbers. CPTP positivity and \(\kappa_i\geq1\) let us
replace the unsigned factors by their signed counterparts. The Gram determinant bounds the absolute change
of the second factor by the increase of the first. For subthreshold
spectra, the intersection of the Pauli tetrahedron with the unit ball
is the convex hull of its physical unit-sphere points. Joint convexity
at Rényi order two transfers the result to each subthreshold site.

The source already solves the one-qubit case with arbitrary marginals.
The endpoint principle and product estimate above extend the
one-generator case through all memory lengths. Conjecture 1 in the
revised source still asks for the bound on all joint marginals.

[Revised source and Eq. (12)](https://arxiv.org/html/2611.34474v2) · [Frank–Lieb joint convexity](https://arxiv.org/abs/1306.5358) · [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1373)

At the threshold, assume every local spectrum is physical, has squared
attenuation sum one, and has three absolute attenuations in (0,1). The
maximally mixed joint marginal is a strict local maximum over all joint
marginals, including correlated perturbations. Pauli covariance forces
the Hessian to be diagonal in the Pauli basis. On a string with squared
attenuation a, its quadratic coefficient is at most −a(1−a)/4.
The extra negative term is a sum over even subsets of the string
support. It is strictly positive in magnitude for support size at
least two. The resulting neighbourhood can depend on the spectra and
the number of memory sites.
[Exact spectrum of the Hessian](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7379156563)

## Why two threshold comparisons lose information

For independent qubit depolarization at attenuation \(1/\sqrt{3}\),
the joint noisy probe and its memory marginal have the same ordinary
purity. Expanding the squared noise channel by erased subsets expresses
both purities as the same average of input marginal purities. The
sandwiched collision also depends on the output inverse square root.
Taking \(Z=I_R\otimes S^{-1/2}\), the difference between the Petz
expression \(\operatorname{Tr}(\rho^2 Z^2)\) and the sandwiched
collision is \(\|[\rho,Z]\|_2^2/2\). For the two-site input
\(W=(|00\rangle\langle00|+9|++\rangle\langle++|)/10\), the Petz
expression is \(2903/2900\). The sandwiched expression remains below
one after the commutator correction.

The random-subspace comparison used for stabilizer probes also has a
strict gap for general marginals. At depolarizing attenuation \(1/2\),
the single-site marginal \(\operatorname{diag}(16/17,1/17)\) gives
\(290/289\) in the comparison that retains the subgroup flag. Its product
copies preserve that gap multiplicatively. These witnesses leave the
unrestricted threshold bound as a question about the original channel
and its actual output marginal.
[Exact two-site and flagged witnesses](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7379299600)

For overlapping checks, Fourier transformation over logical cosets
expresses the objective as the trace of a product of a stabilizer
convolution matrix and the Moore–Penrose inverse of another. A four-label example at
\((1/3,2/3,2/3)\) also separates the noisy observation from every
revealed-subspace law that meets the local budget required by the
reciprocal-rank proof. The example allows the reveal law to depend on
that prior and label distribution.
[Fourier expression and exact comparison witness](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7379463531)

The same collision has a complementary-channel expression. Filter the
Stinespring vector by the inverse fourth root of the actual output
marginal. The resulting environment reduction G has squared
Hilbert–Schmidt norm K by purity of the filtered vector. Its optimized
Petz conditional affinity attains this norm. The partial transpose
of the associated filtered-channel Choi matrix can have a negative
eigenvalue even on the depolarizing threshold. A rank-two marginal
on two qubits gives a principal block with eigenvalue −1/6 and has
collision 11/12.
[Environment formula and positive-partial-transpose witness](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7379502659)

## Two-qubit memories with maximally mixed local marginals

For two identical depolarizing channels, the sharp maximum over every
two-qubit marginal with both one-qubit reductions equal to \(I/2\)
is \(\max(1,\kappa^2)\), where \(\kappa=(1+3\eta^2)/2\).
Local rotations put such a marginal in Bell-diagonal form and preserve
its collision by channel covariance. If its four Bell probabilities
are \(w_l\), put \(u=\eta^2\), \(b=(1-u)/4\), and \(v_l=b+u w_l\).
Summing over the Pauli shifts of the Bell labels gives
\[
K=\frac{u(1+u)}2\left(\sum_l\frac{w_l}{\sqrt{v_l}}\right)^2
  +b^2\left(\sum_lw_l^2\right)\left(\sum_l v_l^{-1}\right).
\]
At a fixed second moment, quadratic interpolation minimizes the
reciprocal sum at one large probability and three equal smaller
probabilities. Weighted Cauchy–Schwarz then bounds the collision.
The pure maximally entangled marginals are the full set of maximizers
below threshold. The maximally mixed joint marginal joins them at the
threshold and is the unique maximizer above it.
[Exact formula, proof and equality cases](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7379756373)

## Bell-diagonal memory below the Pauli noise threshold

Let two independent physical Pauli channels have attenuation triples
\(\lambda\) and \(\mu\) with \(\sum_d\lambda_d^2\leq1\) and
\(\sum_d\mu_d^2\leq1\). For every marginal diagonal in the Bell basis
aligned with the channel axes, the order-two sandwiched collision
relative to its actual output marginal is at most one. The four pure
Bell marginals attain one. If both squared sums are one and neither
spectrum is axial, the uniform Bell marginal is the only additional
equality case. The bound includes unequal, anisotropic channels and
arbitrary Bell rank.

For Bell labels in \(\mathbb F_2^2\), let \(w\) be the input weights,
\(q\) the convolution of the Pauli error laws, and \(v=q*w\) the output
weights. On the two nonaxial threshold spheres, output Pauli
conjugations allow positive attenuations. For a nonzero label \(d\),
let \(e,f\) be the other nonzero labels, and let \((i,j)=(0,d)\) and
\((k,l)=(e,f)\). Put \(A=q_0q_d\), \(B=q_eq_f\),
\(M=w_iw_j\), \(N=w_kw_l\), \(u_t=v_t^{-1/2}\), and
\(R=(\lambda_e\mu_e)(\lambda_f\mu_f)\). Grouping the Pauli terms by
their shifts gives this direction's contribution to \((1-K)/2\)
\[
(AM+BN)(u_i-u_j)^2+(AN+BM)(u_k-u_l)^2
+\frac R2(M-N)(u_ku_l-u_iu_j).
\]
If \(R>\lambda_d\mu_d\), one square suffices to absorb a negative
signed term in that direction. In the other directions, the Bell
Fourier moments allow at most one negative contribution after that
absorption. The remaining signed terms compensate it using the
positivity of the Bell weights and the two physical channel spectra.
For equality, two unused square directions force a uniform output
at Bell rank at least three. A mixed support of size two gives a
strictly positive deficit. At an axial spectrum, complete dephasing
reduces the bound to the one-qubit inequality conditioned on the
recorded outcome. Joint convexity in the output and the comparison
operator extends the two-sphere bound to the two subthreshold
regions independently.
[Proof and equality cases](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7381289379) · [Frank–Lieb joint convexity](https://arxiv.org/abs/1306.5358)

## Two independent uses of the same Pauli channel

For two independent uses of any physical Pauli channel, the sharp
maximum over channel-aligned Bell-diagonal marginals is
\(\max(1,\kappa^2)\), with \(\kappa=(1+s)/2\) and
\(s=\sum_d\lambda_d^2\). If \(s>1\), the uniform Bell marginal is the
unique maximizer. If \(s<1\), the four pure Bell marginals are the
only maximizers. At a nonaxial threshold spectrum these five marginals
attain the maximum. At an axial threshold spectrum every Bell marginal
attains one.

For \(s\geq1\), put \(\epsilon=(s-1)/2\), \(a_d=\lambda_d^2\), and
\(R_d=a_ea_f\), where \(e,f\) are the other two nonzero directions.
The Bell shift weights are \(q_0=(1+\epsilon)/2\) and
\(q_d=(a_d-\epsilon)/2\). Replace the off-diagonal coefficient
\(T_d=(a_d+R_d)/2\) by \((q*q)_d\) and write \(K_0\) for the
resulting collision expression with the same output weights
\(v=q*w\). Its gap again separates into squares and a signed term,
which now has coefficient \(2q_eq_f\). When \(R_d>a_d\), one square
absorbs a negative signed term. When a Fourier moment in a direction
\(d\) is below the product of the other two, the other directions
supply compensation. Writing \(r_d=R_d/a_d\) and
\(c_d=4q_eq_f/R_d\) for positive shift weights, the physical Pauli
constraints give
\[
c_e(r_e-1)\leq c_f(1-r_f).
\]
This inequality controls the weighted compensation even if a
companion direction needs square absorption. If a nonzero shift has
zero probability, the convolution splits into pairs and the gap is
a sum of squares on the support. Thus \(K_0\leq1\) for every
physical above-threshold spectrum.

For \(z_i=w_i/\sqrt{v_i}\) on the support, define
\(\widehat z_d=\tfrac14\sum_i\chi_d(i)z_i\).
The exact correction is
\[
K-K_0=4\epsilon\left[(2+\epsilon)\widehat z_0^2
  -\sum_{d\ne0}(2a_d-\epsilon)\widehat z_d^2\right].
\]
The bound \(\sum_i z_i\leq2\) then gives
\(K\leq1+\epsilon(2+\epsilon)=\kappa^2\). Above threshold equality
requires every nonconstant Fourier mode of \(z\) to vanish and
\(z_i=1/2\) for all four labels, which forces uniform \(w\).
The comparison itself can exceed one below threshold. The proof gives
a physical channel with squared attenuation sum \(1/2\) and an exact
two-state counterexample for \(K_0\).

The remaining Bell-diagonal cases in Conjecture 1 use unequal spectra
with one or both above threshold. The original conjecture also ranges
over arbitrary memory eigenbases and numbers of uses.
[Full proof and equality cases](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7381887433)

For two spectra above threshold, the sharp correction extends to
the heterogeneous Bell coefficient if the complementary-pair term
is retained. The corresponding comparison can exceed one. When the
two attenuation triples are \((1,1/2,1/2)\) and \((1,1,1)\), the
equal mixture of two Bell states whose labels differ in a direction with
attenuation \(1/2\) gives comparison value \(7/6\) and actual
collision \(2\). The conjectured upper bound in this example is
\(5/2\).
[Heterogeneous correction and exact comparison witness](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7382140688)

## One dephasing channel and an arbitrary Pauli channel

Suppose one qubit undergoes dephasing with transverse attenuation
\(\eta\in[0,1]\) and the other has Pauli probabilities \(p\).
For every channel-aligned Bell-diagonal memory marginal,
\[
K\le(1+\eta^2)\max\left\{1,2\sum_b p_b^2\right\}.
\]
Uniform Bell weights attain the bound when \(\sum_b p_b^2\ge1/2\).
For positive transverse attenuation and \(\sum_b p_b^2>1/2\),
the maximizing marginal is unique.

At the unitary endpoint, the shifted purification vectors are
orthogonal even after filtering by the actual output marginal
\(v=p*w\). The collision for input weights \(w\) is
\(\sum_b p_b^2(\sum_i w_i/\sqrt{v_{i+b}})^2\).
Cauchy–Schwarz gives the upper bound
\(\sum_i (p^{[2]}*w)_i/(p*w)_i\), where \(p^{[2]}\) denotes the
entrywise square and the quotients use the positive output support.
When \(\max_b p_b\ge1/2\) this sum is at most \(4\sum_b p_b^2\).
This is the exact optimum at the unitary endpoint in that range.
For \(p=(2/5,3/10,3/10,0)\), the equal mixture supported on labels
0 and 3 has collision \(7/5>4\sum_b p_b^2=34/25\).

For the convolution inequality, put \(u=(p^{[2]}/\sum_b p_b^2)*w\).
Compare \(\operatorname{diag}(v_i/u_i)\) with the symmetric convolution
operator carrying \(u\) to \(v\). The comparison is a congruence of
a signed graph Laplacian. The matrix-tree cofactor is a quadratic
in \(u\) after removing a positive product of weights. It is concave
in at least two Fourier directions, which reduces its minimum to
the simplex vertices and edge midpoints. Four integer polynomial
expansions certify positivity there. The cofactor stays positive
along the segment from the uniform input, which fixes the inertia
of the Laplacian. Joint convexity extends the collision bound to
physical Pauli spectra below threshold.

At complete dephasing, conditioning on the orthogonal outcome
reduces the collision to the source paper's one-qubit bound.
The parity-resolvent chord in \(\eta^2\) combines the two endpoints.
[Proof and reproducible certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7382638471)

## Reduction for two unequal spectra above threshold

The exact Bell formula compares the collision with the identical
pair having attenuation \(\nu_d=\sqrt{\lambda_d\mu_d}\). When this
spectrum is physical, both pairs have the same output marginal.
The exact Fourier correction in the identical-channel proof gives
a global quadratic deficit from the uniform Bell marginal above
threshold. A Hessian bound controls the departure of the
heterogeneous coefficient terms from their values at uniform
weights. This gives a sufficient quantitative closeness criterion
for the sharp product bound and uniqueness at the uniform input.
For example it covers \((x,7/10,3/5)\) and \((y,7/10,3/5)\) with
\(xy=16/25\) and \(0<|x-y|\le1/250\). Physicality of the
geometric-mean spectrum is a hypothesis of this comparison.

Holding a local attenuation \(x\) fixed and scaling the other
two by \(a\) preserves the same parity-resolvent convexity in
\(a^2\) on the physical interval. Above threshold the conjectured
single-site factor is affine in \(a^2\). Thus it suffices to prove
the two-use inequality on pairs drawn from the threshold sphere
and the portions of the Pauli facets on or above threshold.
This reduction holds for arbitrary memory eigenbases.
[Unequal-channel criterion and facet reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7382658350)

## Rank-two Bell marginals for arbitrary pairs of physical spectra

The conjectured product bound holds for two independent Pauli
channels with unequal spectra on every aligned Bell marginal of rank
at most two. Above threshold at both sites, every rank-two input lies
strictly below the uniform Bell marginal.

For Bell weights supported on \(0,d\), the exact gap is the sum of
two terms involving the normalized geometric means of the output
weight pairs \((v_0,v_d)\) and \((v_e,v_f)\). If both off-diagonal
coefficient differences are nonnegative, the collision is at most
its value at equal weights, the one-generator stabilizer case.
Otherwise one paired expression is monotone in its normalized
geometric mean. The resulting quadratic bound on the other pair
uses the Pauli physicality constraints and has nonpositive
discriminant. This proves the bound on the entire interval of input
weights. A rational example with two anisotropic channels has
larger collision at an unequal mixture than at either endpoint or
the equal mixture.
[Heterogeneous rank-two proof and exact example](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7383167143)

## Exact optimum near every nonaxial threshold pair

Fix two physical threshold spectra, neither axial. There is a
relative neighborhood of this pair in the product of the Pauli
tetrahedra where the maximum over aligned Bell marginals is exactly
\(\max(1,\kappa_\lambda\kappa_\mu)\). When the product exceeds one the
uniform marginal is the sole maximizer. When it is below one only
the four pure Bell states attain the bound. At product one these
five states are the full equality set.

The Bell convolution at the base pair has full support. At uniform
weights the threshold decomposition has a positive definite
quadratic deficit in the three Bell Fourier moments. On each edge
from a pure Bell vertex, the strict scalar discriminant estimate
gives a negative inward derivative. Both local estimates persist
under perturbation. The compact complement has a gap by the exact
threshold equality classification. The argument allows unequal
spectra and includes pairs crossing the threshold in opposite
directions.
[Neighborhood theorem and equality cases](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7383316448)


## Two independent symmetric Pauli facet spectra

For a physical Pauli facet spectrum of the form
\((u,(1+u)/2,(1+u)/2)\), write \(\kappa_u=(3u^2+2u+3)/4\).
For two independent parameters \(s,t\in[-1,1]\) and any relative
permutation of the Pauli axes, the Bell-diagonal collision satisfies
\(K\le\max(1,\kappa_s)\max(1,\kappa_t)\). On the square
\([1/3,1]^2\) the exact maximum is \(\kappa_s\kappa_t\).
Uniform Bell weights attain it uniquely except at
\(s=t=1/3\), where the four pure Bell states also attain it.

On the lower square \([1/3,1/2]^2\), subtract the exact Fourier
correction and use the signed pair decomposition. For a common
distinguished axis, one square absorbs the potentially negative
term and the two other directions use threshold compensation.
For different axes, all three channel ratios are at most one
and weighted arithmetic-geometric mean supplies compensation.
Substitution of nonnegative parameters certifies the needed
physical inequalities by integer coefficient positivity.

If one parameter is at least \(1/2\), apply the arithmetic-geometric
mean bound to each paired inverse square-root denominator. Clearing
the positive output denominators gives a polynomial deficit.
Bell translation and, for a common axis, interchange of the
two equal transverse coefficients reduce the positivity check
to three or six ordered weight chambers. All coefficients of the
deficit in those chambers are nonnegative. The positive coefficients
of explicit weight-difference monomials give strictness including
the one-unitary boundaries. The bound extends to the subthreshold
segment by convex mixtures with its two threshold endpoints.
When at least one spectrum is strictly above threshold, the
uniform marginal has a strictly negative tangent Hessian.
The exact correction supplies a quadratic deficit in the lower
square and the polynomial certificate supplies it in the upper
rectangle. Together with the strict equality classification,
this gives an open neighborhood of nonsymmetric spectra with
the same uniform optimizer.
[Full proof and exact coefficient certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7384196599)

## Sharp collision bounds from Pauli peak probabilities

Suppose the largest probabilities of the two channels dominate
one of the pairs \((2/3,3/4)\), \((3/5,7/8)\), or
\((5/8,4/5)\), up to exchanging the channels. Over the aligned
Bell-diagonal marginals, the exact maximum is
\(\kappa_p\kappa_{p'}\), where \(\kappa_p=2\sum_i p_i^2\).
Uniform Bell weights uniquely attain the bound. All probability
coordinates may be positive, and any zero-probability boundaries
are covered. The first spectrum may lie below its single-channel
threshold.

For each paired term, the arithmetic-geometric mean upper estimate
uses the arithmetic mean of the two inverse output weights.
The estimate retains the actual output weights. Clearing positive
denominators gives a polynomial gap in the channel probabilities
and Bell weights. Translate a largest Bell weight to zero and
write the weights as nonnegative successive differences in each
of six orders. The three windows require pairing 87, 1086, and 629 negative terms
in each order, respectively.
Allocate neighboring positive terms to form nonnegative binary
quadratics with exact integer discriminant checks. The remaining
coefficients are nonnegative. Positive monomials in each of the
three weight differences give strictness. Homogenizing lower
bounds from these surviving monomials preserves strictness on
the probability boundary. The one-unitary and dephasing-chord
results cover the remaining support cases.
[Full proof and exact integer certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7385101050)
[Lower-peak certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7385784614)

### Failure of the joint threshold for heterogeneous channels

For Pauli laws \((5/8,1/6,1/6,1/24)\) and
\((3/4,0,0,1/4)\), a balanced Bell pair along the second
channel's dephasing axis gives \(K=433/384\) with the actual
output marginal. This exceeds \(\kappa_p\kappa_{p'}=215/192\).
Full-support examples violate \(K\le\max(1,\kappa_p\kappa_{p'})\)
on either side of the joint threshold. The heterogeneous extension
with separate factors uses \(\max(1,\kappa_p)\max(1,\kappa_{p'})\).
Chen et al. state Conjecture 1 for identical channels.

For the second law \((3/4,0,0,1/4)\) and the aligned Bell
pair support, maximizing the product gap over the first law at
fixed peak gives a sharp cutoff \(a_*\) between 0.628802712 and
0.628802713. In the interior the maximizer balances the two
transverse probabilities. The cutoff makes the resulting cubic
gap and its derivative in the pair mass vanish simultaneously.
[Proof and exact counterexamples](https://github.com/the-omega-institute/trureturing-requests/issues/1373#issuecomment-7385784614)
