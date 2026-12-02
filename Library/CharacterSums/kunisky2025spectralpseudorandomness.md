---
bibkey: kunisky2025spectralpseudorandomness
authors: Dmitriy Kunisky
year: 2025
title: 'Spectral pseudorandomness and the road to improved clique number bounds for Paley graphs'
doi: 10.1080/10586458.2024.2400182
url: https://arxiv.org/abs/2303.16475
claim: 'Conjecture 1.14 asks for cancellation beyond the Gram operator-norm bound in necklace character sums with bounded anchor union.'
strata_touched:
  - D5/S3/Arith/CharacterSums/QuadraticCharacterGram
license: citation-only
triage: anchor
---

# Necklace character sums with bounded anchor union

For fixed length $k$, Conjecture 1.14 requires $o(p^{k/2+1})$ uniformly
over nonempty vertex masks with bounded anchor union. The paper proves
the one-anchor case. Appendix B.1 treats the repeated two-element mask.
The quadratic character correlation identity supplies the matrix
operator-norm bound and controls exceptional coordinates.
[Conjecture 1.14](https://arxiv.org/html/2303.16475#S1.Thmtheorem14)

A paper proof gives the uniform bound $O_{a,k}(p^{(k+1)/2})$ for
every fixed anchor bound $a$ and length $k$. Cut the cycle at one
vertex and apply quadratic middle convolution along the path.
Each nonempty mask switches the quadratic inertia at at least
two projective punctures, counting infinity for odd mask size.
Katz's Jordan-block formulas give a positive, nondecreasing rank
increment. The path sheaf has rank at least two after the first
convolution, so the closing rank-one twist has no trivial quotient.
The quadratic Gram identity controls errors from the punctures
in the normalized path sums.

The estimate proves Conjecture 1.14 and yields the mixed-moment
limits of Conjecture 4.1 by the proof of Theorem 1.17. Lemma 4.2
then gives the weak spectral convergence of Conjecture 1.8.
The spectral edge in Conjecture 1.9 and Lean verification of the
new proof remain open.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7297371660)

Keeping the length dependence in the path argument gives a necklace
bound of the form $K_a(a+1)^k p^{(k+1)/2}$ over all lengths. For fixed
$a$ and $\varepsilon>0$, the number of eigenvalues of the normalized
local adjacency $2A/\sqrt p$ outside
$[-2\sqrt{\alpha(1-\alpha)}-\varepsilon,2\sqrt{\alpha(1-\alpha)}+\varepsilon]$,
where $\alpha=2^{-a}$, is $O_{a,\varepsilon}(p^{1-\delta})$ for some
$\delta>0$, uniformly in the independent anchor set. The eigenvalue
$x$ of the Paley involution compressed to the local vertices gives
a two-dimensional block of the centered product with characteristic
polynomial $z^2-xz+\alpha(1-\alpha)$. Even powers of order proportional
to $\log p$ detect the outliers. Conjecture 1.9 requires excluding
every negative outlier at each fixed distance from the edge.
[Quantitative proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7298306416)

In square fields $q=r^2$, the two-anchor local normalized adjacency
has minimum eigenvalue $-1+O(1/r)$. Under the nonsquare affine
normalization, the squares meeting both anchor conditions contain
the subfield $\mathbb F_r$ with the two anchors removed. Centering
its indicator kills the rank-one adjacency term, and its character
Rayleigh quotient approaches one. The field-uniform necklace
estimates apply here as well. The prime-field edge requires
additional arithmetic control.
[Square-field obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7298306416)

An independently reviewed analytic argument obtains $O_k(p^{(k+1)/2})$
for two anchors when some mask occupies all but at most four positions.
It gives the entire two-anchor bound through length seven. The proof
splits four exceptional positions into two paths. Their Katz middle
convolutions have opposite inertia eigenvalue majorities after the
endpoint twist, giving geometric cancellation in the correlation.
At length eight, the original linear factors define a graphic hyperplane
arrangement with a quadratic sign local system. Over every odd
characteristic, the sign lattice's mod-two Bockstein is the Aomoto
differential. Exact ranks for 100 representatives under the dihedral
and mask symmetries give vanishing through degree six, and through
degree seven for the 25 representatives with multiplicities $(3,3,2)$.
Poincaré duality and Deligne's weight bound give $O(p^{9/2})$ uniformly
at length eight and $O(p^4)$ for the $(3,3,2)$ words. The independent
audit reproduced the rank certificate.
[Length-eight proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7295178592)

At length nine, the four-exception argument handles every word with
a mask occurring at least five times. In the remaining 124 orbits,
the same exact rank computation gives vanishing through degree seven.
Duality in dimension nine and the weight bound give $O(p^5)$ for
all masks, with a power saving over $p^{11/2}$.
[Length-nine proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7296034160)

## The quartic-residue spectral edge

Let \(A_p\) be the adjacency matrix of the Paley graph induced on
the nonzero fourth powers for a prime \(p\equiv1\pmod4\). Appendix C,
Conjecture C.1 predicts \(\lambda_{\min}(A_p)/\sqrt p\to-1/2\).
A proof using Katz's disjoint-parameter hypergeometric estimate gives
\[
\lambda_{\min}(A_p)=-\frac{\sqrt p}{2}-\frac12+O(p^{1/6}).
\]
Here the implicit constant is absolute.

The subgroup Fourier spectrum pairs the four terms in Kunisky's
character formula into two real parts of normalized Jacobi sums.
The order-four character \(\rho\) puts their Gauss-ratio parameters
in the disjoint pairs \(\{1,\rho^2\}\) and \(\{\rho,\rho^3\}\).
Every mixed moment of nonzero total frequency \(r\), including
negative frequencies, is therefore bounded by
\(2r/\sqrt p+8/p\) after omitting four exceptional characters.
A nonnegative Fourier test of width \(O(p^{-1/6})\) places both
phases near \(-1\), where the real parts have quadratic deficit.
The finite character identities and the Katz estimate at \(t=1\)
are the main formalization inputs.

[Kunisky, Conjecture C.1](https://arxiv.org/html/2303.16475#A3.Thmtheorem1)
· [Xi, Lemma 2.2](https://arxiv.org/html/1809.04286#S2.Thmlemma2)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1140)

## Paley graphs induced on multiplicative subgroups

Let \(H\le\mathbb F_p^\times\) have index \(m\), with
\(p\equiv1\pmod4\), and put \(d=m/2\) for even \(m\) and
\(d=m\) for odd \(m\). For \(p-1\ge4d\), the least eigenvalue
of the induced adjacency satisfies
\[
0\le \frac{\lambda_{\min}(A_H)+1/2}{\sqrt p}+\frac12
\le64\left(\frac{40d}{\sqrt p}\right)^{2/(d+1)}.
\]
Thus the subgroup edge tends to \(-1/2\) after normalizing
by \(\sqrt p\) whenever \(m=o(\log p)\).

At even index the subgroup is contained in the squares
and the nontrivial spectrum comes from averages of real
parts of Jacobi phases. At odd index its two cosets modulo
the subgroup of squares give a Hermitian Fourier block of
size two for each character. Its normalized eigenvalues
are the two signs of the modulus of a sum of phases
divided by \(2d\).

Disjoint Gauss-ratio parameters give a mixed-moment error
of order \(r/\sqrt p+d/p\) at total frequency \(r\). A
nonnegative circle test with Fourier coefficient sum at
most one makes the edge estimate uniform in \(d\). At fixed
index the empirical laws are the corresponding sums of
independent uniform phases. If \(d\to\infty\) and
\(d=p^{o(1)}\), the centered normalized eigenvalues
multiplied by \(2\sqrt d\) converge to \(N(0,1/2)\) for
even index and to the density \(|x|e^{-x^2}\) for odd index.
[Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1140#issuecomment-7329235211)
