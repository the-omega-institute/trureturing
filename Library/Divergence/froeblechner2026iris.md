---
bibkey: "froeblechner2026iris"
authors: "Markus B. Fröb and Gandalf Lechner"
year: 2026
title: "IRIS: State distinguishability on von Neumann algebras and axiomatic characterisations of relative entropy"
doi: "10.48550/arXiv.2612.05431"
url: "https://arxiv.org/abs/2612.05431v1"
claim: "Definition 2.4 and Theorem 2.5 describe support curves by slope measures. Lemma 3.4 and Theorem 3.7 identify the operational curve and give data processing."
strata_touched:
  - D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported
license: "citation-only"
triage: "anchor"
---

# Intrinsic relative information and finite testing records

The paper represents a pair of normal states by the attainable outcomes of binary tests. Its support curve in the relevant orientation is the positive-part mass of the first state minus a positive multiple of the reference state. The slope measure records the change in slope, and the relative-entropy representation integrates the support curve. [Primary source, Sections 2–4](https://arxiv.org/pdf/2612.05431v1)

## Sharp loss interval from two finite records

Take normalized finite input states satisfying \(a\sigma\leq\rho\leq b\sigma\) for \(0<a<1<b\), and measure the optimal testing values of the input and output pairs on the same grid of \(N\) cells. Write \(H\) and \(K\) for their full testing curves. They are call functions of mean-one slope laws on \([a,b]\), and \(K\leq H\) is the convex-order condition for a martingale from the output law to the input law. The relative-entropy loss is the integral of \((H-K)/t\).

Let \(S_K\) be the chord spline of the recorded output values. Replacing \((H,K)\) by \((\max(H,S_K),S_K)\) preserves both records and decreases the pointwise gap. The output slope law is then fixed at the grid knots. Conditional Jensen replaces each input cell in each martingale row by its mean. Minimizing the sum of the resulting relative-entropy perspectives gives the sharp lower endpoint. The upper endpoint uses the input chord spline and minimizes output entropy by averaging within cells. Finite classical channels attain both bounds, using at most \(N(N+1)\) input symbols and \(N+1\) output symbols for the lower endpoint and \(N+1\) input symbols and \(N\) output symbols for the upper endpoint.

For knots \((1/2,1,3/2)\) and central input and output values \(1/5\) and \(1/20\), the sharp interval is approximately \([0.056697902,0.099646847]\) nats. The exact lower bound is strictly greater than the lower bound from separate entropy optimizations. The result allows arbitrary finite dimensions and channels. The observations are exact optimal testing values. Converting the entropy loss into a thermodynamic cost requires specifying the implementation. [Derivation and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1618#issuecomment-7457070710)

## Reflected states and hidden entropy loss

For a normalized reference and an order-bounded signed perturbation, the
trace of the positive part of the signed pencil is the call curve of a
mean-zero law on the interval from minus one to one. The two reflected
states use opposite laws from this single curve. The supported
hockey-stick formula gives their difference in relative entropy by
integrating the odd part of the scalar entropy. Channel data processing
orders the two slope laws by convex order. Supporting lines give sharp
suprema of 0.236336462632 nats for the relative-entropy loss gap and
0.179239390551 nats when the input relative entropies agree. Here the
output reference is the image of the input reference.

For the maximally mixed reference and maximally mixed local marginals,
all labeled balanced binary product projective entropies identify the
state up to the sign of the perturbation. Equal input relative entropies
are equivalent to equal input von Neumann entropy. The exact worst-case
error of defect estimation is half the corresponding gap. Finite
local pinching in equal local dimensions approaches both suprema.
For equal input entropy, a two-qubit classical-output channel attains
the second constant exactly.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7471576055)

Local pinching can approach the two gaps with five and three projective
record sectors, respectively. Seven sectors are necessary and sufficient
for the second gap within the trace-zero Hermitian involution class.
Projection-sum bounds give the dimension-independent lower bounds.
The constructions can use equal-rank sectors, with exactly uniform
classical environment outcomes for both states.
[Arity proofs and constructions](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7471605215)

Requiring equal full spectra gives the exact minimum of four sectors.
If three sectors could approach the sharp gap, the active part of the
pinched spectrum would produce three approximate projections whose sum
has a symmetric limiting spectrum. Pairing that sum with its conjugate
and complementing the six projections places the scalar limit in a
forbidden interval. The four-sector construction pairs the two halves
of an eight-projection scalar sum. In equal local dimension eight an
explicit rational example already gives a gap of log(256/125)/4 nats.
[Isospectral proof and witness](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7471851781)

For r pairwise mutually unbiased local bases the corresponding pinched
perturbations are orthogonal in normalized Hilbert–Schmidt norm. If the
input entropies agree and p is the normalized second moment of the input
perturbation, the sum of the absolute loss gaps is at most r F(p/r).
Here F(v) is the sharp odd-entropy expectation at mean zero and second
moment at most v, given by (g(v)−v g(1))/(1+v) for 0≤v≤1/2, where
g(t)=(1+t)log(1+t)−(1−t)log(1−t). For two bases and p>0 the
fourth-moment inequality gives a strict improvement to 2F(p/2).
[Purity-dependent bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7471924209)

Over all purities, the sharp two-basis supremum is 2F(sqrt(2)−1).
A positive-polynomial trace identity bounds the third moment of
both outputs' sum.
An entropy majorant of degree three gives the sharp upper bound.
Reflected involutions in complementary tensor product bases approach
it in equal local dimensions with maximally mixed marginals. Finite
nonattainment follows from the irrational limiting spectral weight.
The sharp worst-case sum of absolute errors when estimating both losses
from the complete balanced record is half the sharp gap.
For the coherent copy of a basis outcome, the record's conditional
entropy given the retained system is the negative of the pinching
loss. Dephasing the record sets this conditional entropy to zero and
increases the joint entropy by the pinching loss. A work calculation
additionally specifies the thermal model and retained side information.
[Sharp joint theorem and stability](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7472209887)

With arbitrary input entropies, the integrated spectral-tail estimate
for two complementary local pinchings is 2B−1/40, where B is the
unrestricted single-channel constant above. Two fixed output spectral projections
control the integrated input spectral tail through their overlap.
Diagonalizing the sum of their partial traces reduces the operator
bound to centered two-atom scalar laws. The midpoint
of the two loss vectors minimizes the worst-case sum of absolute
estimation errors, giving half the joint gap on each record fiber.
Explicit examples with both outputs commuting have gaps
0.421152227817, 0.422490208880, and 0.422693738748 nats in equal local
dimensions 18, 288, and 12544. Both dephasings send each hidden cell
to its scalar mean.
For input perturbations with spectrum {−1,4/5} the sharp joint gap is
0.417770832737 nats, attained in local dimension 18. Two positive
trace polynomials with asymmetric endpoints control the sum of both
pinched cubic moments.
[Unequal-input bounds and exact fixed-spectrum theorem](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7472636606)

Classical product grids realize the sharp two-basis supremum in the
limit. Their margins give the two measured spectra, and the input
term uses the least concave majorant of the odd entropy.
Both pinchings erase the hidden basis within each grid cell in the
converse construction. For fixed margins the remaining concave
optimization has an exact dual with additive row and column
potentials. The commuting supremum is at most 2B−9/250, or
approximately 0.436672925264 nats. Independent row and column
threshold events bound the input spectral tail at every threshold.
[Commuting-output characterization and finite witnesses](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7472636606)

For the commuting supremum a positive series for the conjugate kernel
reduces additive-potential estimates to diagonal pairs of identical
laws. Rounding while preserving the two means and bounding the
interpolation error gives an exact upper certificate of 0.4226975
nats. A rational commuting witness gives more than 0.4226969489
nats and also supplies the lower bound for general outputs.
[Diagonal certificate and rational witness](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7473809188)

The exact commuting supremum is 0.422696948974170248 nats
numerically. Its exact definition uses the unique stationary point
of a scalar function of the positive weight, positive mean, and
positive-side potential. The capped conjugate kernel reduces the
dual estimate to identical two-atom laws. A global spline certificate
localizes the maximizer, and interval bounds certify an interior
saddle, grid feasibility, and strict concavity of the remaining
one-variable objective. The resulting symmetric grid has two
conditional means on each coordinate. The finite quantum grid
construction approaches the supremum in the commuting class.
[Exact sharp value and support theorem](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7473959824)


The same sharp value holds for arbitrary outputs. The positive
exponential expansion of the capped conjugate admits the trace
Golden–Thompson inequality term by term. Complementarity turns the
trace products into products of partial-trace expectations. Subtract
the linear secants of the exponentials at the two optimal output
means, then apply Kadison's inequality and the zero partial trace
of each centered output. A scalar affine majorant touches at both
optimal output means. An exact interval certificate establishes the
majorant across the whole spectral domain. The commuting
constructions give the matching lower bound, and the sharp minimax sum of absolute estimation errors is
approximately 0.211348474487 nats.
Finite attainment would force rational spectral multiplicities in
the two optimal output levels and in the hidden cell. Eliminating
the spectral parameters would then make the envelope tangency point
algebraic, in contradiction with the Hermite–Lindemann theorem.
[Sharp general-output theorem and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7474547900)
[Finite-dimensional nonattainment](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7474704648)

## Strict many-basis loss budget

Let 2v be the sharp two-basis value above. For r at least three
pairwise mutually unbiased local pinchings and arbitrary input
entropies, the sum of absolute loss gaps is at most r(v−1/3500)
nats. Retaining the Fenchel defect for each pair and using trace strong
convexity bounds the sum of the centered dual potentials' squared norms.
The centered potentials are orthogonal for distinct bases. Clipping
the original potential gives a uniform curvature bound, and an exact
scalar certificate combines the surviving Fenchel defect with the
original support slack. An opposite-sign pair has a smaller bound
from the odd-entropy envelope. Averaging over triples gives the
bound for all r.

Three commuting coordinate projectors and three product bases give
finite examples with maximally mixed marginals. In equal local
dimension 64 the loss exceeds 0.61301859261677 nats. A rational grid
in equal local dimension 262144000 raises the lower bound to
0.61487078743058 nats. The upper bound is 3(v−1/3500),
approximately 0.633188280605 nats. These estimates also
bound the minimax loss-vector error on the balanced record fiber,
whose two compatible states are reflections. For orthogonal
environment records the channel is the corresponding pinching.
Work and heat depend on the implementation and the retained
side information.
[Proof, exact checks and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7475879852)
[Improved certificate and finite witnesses](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7476027947)

Commuting outputs from three bases can have a pairwise-independent
spectral law with a fixed parity. On two measured qubits set
U=Z⊗Z and V=X⊗X, so UV=−Y⊗Y. The centered contraction
W=−(U+V+UV)/3 has outputs −U/3, −V/3 and −UV/3 under the
three Pauli product pinchings. The spectral signs are uniform
on each coordinate and their product is always minus one.
A Pauli-block lift gives both maximally mixed marginals.
Every mean-zero product law with these two output levels is
uniform on all eight sign triples. Thus even a mixture of
mean-zero product grids with these supports misses the parity
law. This is a boundary of the two-basis grid reduction.

The MUB outcome-entropy and collision bounds of Wu, Yu and Mølmer
and the relative-entropy coherence relation of Cheng and Hall are
related literature. The reflected-pair loss ambiguity estimate
above is derived here.
[Wu, Yu and Mølmer](https://doi.org/10.1103/PhysRevA.79.022104)
[Cheng and Hall](https://doi.org/10.1103/PhysRevA.92.042101)

## Realizing three pairwise-independent record coordinates

Every finite pairwise-independent grid with a centered cell function
\(F\) valued in [-1,1] gives joint losses that are approached by three
mutually unbiased local pinchings with commuting outputs. The signed
loss of the i-th coordinate is the expectation of the concave
envelope of \(g\) at \(F\) minus the expectation of \(g\) at the
conditional mean given that coordinate. Rational grid laws arise from
amalgamated Latin squares. Rotating the labels inside enlarged
row, column and symbol groups preserves the coarse law and gives
the exact coarse means on every individual line. Fourier vectors
on the lines supply the three mutually unbiased bases.

An auxiliary factor realizes the concave envelope. Centering
independent tensor copies gives the second maximally mixed
marginal with a vanishing tracial error, preserving commuting
outputs throughout. The realization can use equal even local
dimensions. A grid with no all-high cell gives finite examples
above 0.6173784005 nats. A matching upper bound remains open. The operators X tensor Z and
Z tensor X commute, while their retained X and Z coefficients
anticommute. This obstructs inferring a classical grid upper bound
by decomposing the retained coefficient algebras.
[Proof, certificate and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7477694189)
[Hilton's outline Latin squares](https://doi.org/10.1007/BFb0120908)
[Wocjan and Beth's line construction](https://arxiv.org/abs/quant-ph/0407081)

## Sharp linear scale for many complementary records

Write S_r for the supremum of the joint absolute loss differences
for r pairwise mutually unbiased local pinchings. The scaled
quantity S_r/r tends to the envelope intercept C, approximately
0.179239390551 nats, for reflected pairs with maximally mixed
marginals and arbitrary input entropies. A conditional second-moment
identity bounds the sum of the squared outputs as an operator on the
retained site. This bounds the total high output spectral tail,
even for noncommuting outputs. If a is the positive contact of the
odd-entropy envelope and f(y)=2y−g(y), the resulting upper bound is
rC+f(a)/a+O(1/r), with f(a)/a approximately 0.132525437253 nats.

An independent coordinate construction gives a limit inferior of
S_r−rC exceeding 0.077688473678 nats. The dual lines of a maximal
four-arc raise the certified lower bound to 0.089986450485 nats for the
limit superior. The construction retains lines until the covered
fraction reaches the envelope-optimal input weight. On each
noncandidate line a concentration estimate controls the output
mean, so its cubic entropy contribution vanishes in the summed
limit. The examples use both maximally mixed marginals, commuting
outputs and finite equal even local dimensions. The exact
additive asymptotic remains open.
[Proof, rational constants and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7478976135)
[Denniston's maximal arcs](https://doi.org/10.1016/S0021-9800(69)80095-5)

The limit superior of the centered loss for commuting outputs is
at most f(a)/a−1/25000 nats. The upper-bound deficit controls both
the unobserved input variance and the total squared distance of
the outputs from a times their high spectral projections. A
conditional Cauchy–Schwarz estimate then bounds the distance of
the projection sum from (W+I)/a. With commuting outputs the
projection sum has integer spectrum. The upper contact of the
input gives the value 1+1/a, separated from the integers, with
nonzero limiting spectral mass.
[Quantitative stability and commuting gap](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7479469133)

## Parity and parabola tangents

On the odd-prime Weyl bases, parity acts by negating the basis
label. Its pinching is the rank-one projector at the fixed label.
Combining the parity sector with independent flags gives an
additive lower limit of at least 0.101828681528 nats. The flag
can also come from the uncovered cells of selected parabola
tangents. The exact coverage count fixes the input spectrum
near the entropy contact, and line concentration controls the
other output eigenvalues. This gives a lower limit of at least
0.102282279786 nats over all numbers of bases, using primes
asymptotic to the number of bases. Both constructions have exact
maximally mixed marginals and noncommuting outputs.
[Proof, rational certificate and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7481103746)
[Weyl bases and finite phase space](https://doi.org/10.1103/PhysRevA.70.062101)

## Permutation symmetry and the many-basis lower bound

The standard isotypic sector on three retained tensor factors
and the sign-twisted standard sector on four joint factors give
a projection with scalar marginals. For measured dimension q
its trace fraction is 3(q−2)/(8q). In any measured basis the
conditional projection is 3/8 on retained words without the
measured label. A multiset containing the measured label and
two other distinct letters gives the eigenvalues zero and
1/4 with equal multiplicity. Each exceptional value has weight
asymptotic to 3/(2q).

Independent flags tune the input to the two entropy contact
values. The two rare output values tend to a and a/3. Using primes
q asymptotic to the number of bases gives a lower limit
of S_r−rC above 0.122452006720 nats. In the notation above the
lower bound is (3/2)[f(a)+f(a/3)]+log(3/(8θ))f(a), where
θ=a/(1+a). The finite constructions have both marginals
exactly maximally mixed.
[Proof, rational checks and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7482984542)
[Keyl and Werner on permutation symmetry in quantum information](https://arxiv.org/abs/quant-ph/0102027)

## Stronger projection-sum stability

Using the threshold 23a/40, one conditional positive block matrix
controls the unobserved variance and the error from rounding each
output to zero or a. The tracial squared distance of the resulting
projection sum from the affine input spectrum then gives an additive
upper limit of f(a)/a−1/5900 nats when the threshold projections
commute. The same stability estimate allows arbitrary outputs.

There is also an exact identity for a projection sum S=cQ with Q a
projection. If p_i is the partial trace of the i-th threshold
projection and M is the sum of the p_i, then p_i commutes with M and
p_i squared equals (M−(c−1)I)p_i. An exact nonzero sum of this form
requires M to differ from (c−1)I.
[Proof and rational certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7483340783)

## Young branching for many mutually unbiased records

Fix a Young diagram λ with n boxes, and write d_λ for the dimension
of its Specht module. The retained site is the λ-isotypic component
of n tensor factors. On the joint site select the Young projections
for a nonempty proper set T of one-box extensions λ+b. With
column minus row as the content convention, define

```text
p_b = d_(λ+b) / ((n+1)d_λ),   A_c = n d_(λ−c)/d_λ
m = Σ_(b∈T) p_b,             e_c = Σ_(b∈T) p_b/(b−c)
```

Here c ranges over removable boxes. In measured dimension q, both
normalized partial traces of the joint projection equal the scalar
Σ_(b∈T) p_b(1+b/q). Conditional on a measured letter x, the
compression is m on retained multisets without x. On a multiset
containing x once and n−1 other distinct letters, the compression
has eigenvalues m+e_c with multiplicities d_λ d_(λ−c). The
two-element stabilizer of the duplicated letter gives the extra
term in the character kernel. Young branching makes this term
diagonal on the removable-box summands simultaneously for all b.

With the Weyl flags and θ=a/(1+a), the resulting lower bound for
liminf(S_r−rC) is

```text
F(λ,T) = Σ_c A_c f(−min(a/m,1/(1−m)) e_c)
         + max(0,log(m/θ)) f(a).
```

The choice λ=(147,2,1), T={−3} gives F above 0.122753065153 nats,
with both marginals exactly maximally mixed in the finite
constructions. For a single branch the interlacing identity
Σ_c A_c/(b−c)²=1/p_b−1 and a bound on the weight at content gap
one put F below 0.125387041227 nats. This upper bound applies to
the single-branch flag construction. The unrestricted optimum
remains open.
[Proof, rational certificate and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7485329004)
[Young seminormal branching](https://doi.org/10.1017/CBO9781139192361.004)
[Kerov on interlacing Young diagrams](https://doi.org/10.1007/BF02362775)

### Uniform upper bound for selected Young branches

The reciprocal Young interlacing function gives an exact weighted
variance identity. For any real weights x_b on the addable boxes,

```text
Σ_c A_c (Σ_b p_b x_b/(b−c))² = Σ_b p_b x_b² − (Σ_b p_b x_b)².
```

For branch indicators it gives Σ_c A_c e_c²=m(1−m). If a
normalized amplitude −e_c/m exceeds 123/125, at least 121/125 of
the selected mass must come from the unit-gap branch. The interlacing
residue then controls the weight of that corner whenever its branch
mass exceeds one third, and limits every other positive amplitude.
The resulting entropy envelopes bound F for every fixed diagram and
selected branch set by f(123a/125)/((123/125)²a), strictly below
0.129833165852 nats. The same bound holds for the fixed-shape
coefficients obtained by first adding a hidden flag and then tuning
with independent flags.

For the two original flag prescriptions, let n be the diagram size
and q the measured dimension before adding flags. Stabilizer
multiplicities bound the omitted conditional spectral mass by
O(n³/q²). When q/r tends to one and n=o(r^(1/3)), the additive
correction equals F up to a uniformly vanishing error. Thus the
same upper bound applies in this growing-order regime. The unrestricted
additive optimum remains open.
[Proof, rational certificate and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7485801250)
