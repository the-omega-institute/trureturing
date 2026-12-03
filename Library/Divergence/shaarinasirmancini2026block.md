---
bibkey: shaarinasirmancini2026block
authors: Jesni Shamsul Shaari, Rinie N. M. Nasir, Stefano Mancini
year: 2026
title: Entropic Uncertainty Relations from Representations in Bases and Frames
doi: null
url: https://arxiv.org/abs/2612.01263v1
claim: Section V asks which rank profiles can support block mutually unbiased POVM pairs.
strata_touched:
  - D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility
license: citation-only
triage: anchor
---

# Block mutually unbiased POVM ranks

Definition 10 and Corollary 14 describe the maximal rank, common
singular value condition on the blocks of the POVM overlap. Section V
asks which prescribed rank profiles admit such pairs. For two binary
measurements the answer in any finite dimension is either uniform
full-rank effects, or a projective binary measurement paired with a
two-block contraction whose saturated singular values determine the
common nullity. A direct projection-compression argument fixes all
parameters and provides both necessity and attainability.

In dimension two the proof classifies arbitrary outcome counts. Both
measurements having a mixture of rank-one and full-rank effects is
impossible. The other cases are governed by cancellation of unit Bloch
vectors, and by parity when the two measurement families must use
orthogonal Bloch subspaces. All rank profiles here describe nonzero
effects. These results classify when the source's rank bound on the
entropic constant is attained in the two stated sectors.
[Source §IV.2](https://arxiv.org/html/2612.01263v1#S4.SS2) · [Open question](https://arxiv.org/html/2612.01263v1#S5) · [Proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#block-unbiased-ranks-for-binary-povms-and-qubits) · [Lean request #1239](https://github.com/the-omega-institute/trureturing-requests/issues/1239)

For arbitrary finite dimension, full-rank effects on both sides force
an entirely full-rank measurement on at least one side. Its opposing
rank profiles are exactly the ranks of projections summing to a scalar
identity. For an unequal binary profile \(a<b\), an opposing effect of
rank at least \(b\) forces complementary projections and all opposing
ranks at least \(b\). Zero-sum families of rectangular contractions
realize every such profile with three or more opposing outcomes.

In complex dimension three, the classification covers any opposing
outcome count once one measurement is binary. The \((2,2)\) branch
depends on exact simultaneous cancellation across the three matrix
off-diagonals. For example, \((1,1,3)\) is excluded and
\((1,1,2,3)\) is feasible. The argument gives a complete test for a binary qutrit measurement.
[Classification and proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#block-unbiased-ranks-with-one-binary-qutrit-measurement)

A further classification allows arbitrary outcome counts when one
qutrit measurement is uniformly rank two. Each normalized rank-two
effect on that side has spectrum (2,1,0) whenever the other side
contains rank two. A full opposing effect then fixes a common
eigenvalue-one line. On its orthogonal plane, an odd number of opposing
Bloch directions forces an integer cancellation constraint, which
excludes the boundary with one full-rank effect and exactly one more
rank-one effect than rank-two effects. The proof supplies constructions
for every allowed profile, including when the opposing ranks use only
one and three. The source question remains open for general mixed
profiles on both sides.
[Uniform rank-two classification](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#qutrit-block-unbiasedness-with-uniform-rank-two)


For two qutrit profiles in ranks one and two, the fractions p and q
of rank-two outcomes satisfy pq≤1/2 and 3(p+q)−pq≥1. At the upper
equality, each genuinely mixed pair splits along a common line into
mutually unbiased qubit frames. If each side has exactly one rank-one
effect and at least three outcomes, the only admissible rank-two
counts are two and three, in either order. The lower equality reduces
to two centered unit tight frames with a precise cross-overlap equation.
A real triangle and compatible three- and four-vector blocks settle
this boundary whenever one side has exactly three rank-one effects.
The proof also constructs a family in the strict interior, which
includes the profile (3,1) of rank-one and rank-two counts on both sides.
The general interior count question remains open.
[Mixed-rank proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#mixed-rank-one-and-rank-two-qutrit-outcomes)

At the lower boundary, a first side with five rank-one effects admits
every profile whose opposing rank-one count is a multiple of three.
A five-vector centered tight frame is compatible with a repeated
triangle. When the opposing count is indivisible by three, the
opposing frame must be supported on exactly four rays. The count pair
(5,1) and (14,3) cannot occur, since each of its two possible four-ray
multiplicity patterns is excluded. An exact integer interval certificate
controls all roots in the (4,4,4,2) pattern.
[Proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#five-rank-one-effects-on-the-qutrit-lower-boundary) · [Lean request and verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1239)

A nonuniform symmetric four-vector construction realizes the lower-boundary
profiles (35,7)/(28,6), with rank-one support multiplicities (7,10,9,9)
and (7,7,7,7), and common squared block singular value 1/490. Dividing
the two count lists by seven and two gives the excluded (5,1)/(14,3),
so count replication has no general converse. The proof reuses the existing
qutrit frame lift and classifies all compatible vectors and integer
multiplicities only within the stated symmetric support, with phases fixed
by a common positive third coordinate in the lift. Its arithmetic iff,
including the parity rule, does not classify other boundary geometries;
those and the general interior remain open.
[Scribe construction](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#nonuniform-symmetric-four-vector-qutrit-lower-boundary) · [Source](https://arxiv.org/abs/2612.01263v1) · [Lean request #1239](https://github.com/the-omega-institute/trureturing-requests/issues/1239)

### Proof for the anchored nonuniform support

Let (a,b),(c,d) count nonzero rank-one and rank-two effects of two finite qutrit POVMs, with
repeated outcome labels allowed and a,b,c,d positive. Reuse the lower-equality frame lift in
the mixed-rank section: the boundary is (a−2b)(c−2d)=8bd with a>2b,c>2d, and
τ=3/[(a+b)(c+d)+bd]. It suffices to give centered unit families U,V in C² with frame operators
aI₂/2,cI₂/2 and |u*v|²+sqrt(2)Re(u*v)=1/2 for every pair; * denotes conjugate transpose. The
construction below gives (a,b)=(35,7),(c,d)=(28,6) and an exact arithmetic classification
within the stated anchored symmetric support.

The anchoring is essential. Put m=a+b,n=c+d,p=b/m,q=d/n,A=(1+q)/2,B=(1+p)/2 and P=diag(1,1,0).
Choose the lifted unit representatives X(u)=(sqrt(A)u,sqrt(1−A)) and
Y(v)=(sqrt(B)v,sqrt(1−B)), with positive real third coordinates along the same fixed anchor. A
lifted qutrit ray then determines its raw two-vector uniquely. Multiplying a raw u or v by an
independent overall phase generally changes the lifted ray: the cross equation is not
invariant under such phases. In particular (i,0) and (−i,0) are the same projective qubit ray,
but are distinct anchored vectors and give distinct qutrit rays. All support and compatibility
statements below concern these actual vectors in this gauge.

Fix 0<t<1/2 and set ρ=sqrt((1−t²)/(1+t²)), y=ρ(−t+i), z=(1+it)²/(1+t²). The first support is
u₁=(i,0), u₂=(−i,0), u₃=(it,y), u₄=(it,−y). The second support is v₁=(1,1)/sqrt(2),
v₂=(1,−1)/sqrt(2), v₃=(−1,z)/sqrt(2), v₄=(−1,−z)/sqrt(2). The identities |y|²=1−t², |z|=1 and
Im z=2t/(1+t²)>0 give unit norms.

For multiplicities H,J,h,h on U, centering is H−J+2ht=0. The opposite y signs cancel the off-
diagonal second moments. Tightness is H+J=2h(1−2t²), so H=h(1−2t²−t), J=h(1−2t²+t),
a=4h(1−t²). Both H and J are positive in the stated interval. Conversely, positive
multiplicities on all four U vectors must have this form: their second-coordinate sum first
forces the last two multiplicities equal. Also sum v_j=0 and sum v_j v_j*=2I₂, so repeating
each V vector ℓ times gives c=4ℓ.

All sixteen cross equations follow directly. For u₁,u₂ the overlaps are purely imaginary of
modulus 1/sqrt(2). Write u=(it,εy) and e=εδ with ε,δ in {−1,1}. Against v=(1,δ)/sqrt(2),
u*v=[−eρt−i(t+eρ)]/sqrt(2), whose squared modulus is 1/2+eρt and whose sqrt(2) times real part
is −eρt. Against v=(−1,δz)/sqrt(2), use conj(y)z=ρ(t−i): u*v=[eρt+i(t−eρ)]/sqrt(2), with
squared modulus 1/2−eρt and sqrt(2) times real part eρt. Thus the same cross equation holds
for every sign.

These are all compatible unit vectors in the fixed anchor gauge. Indeed, if v=(x,w) is
compatible with u₁ and u₂, subtraction gives Im x=0 and then |x|²=1/2. Hence x=σ/sqrt(2),
w=exp(iθ)/sqrt(2), σ in {−1,1}. For u₃,u₄ the overlaps are (α±β)/sqrt(2), where α=−iσt and
β=ρ(−t−i)exp(iθ). Since |α|²+|β|²=1 and Re α=0, their two cross equations reduce to Re(β+α
conj(β))=0, or t(σ−1)cos θ+(1+σt²)sin θ=0. For σ=1 this gives exp(iθ)=±1; for σ=−1 it gives
exp(iθ)=±z. Thus v is exactly one of v₁,v₂,v₃,v₄, with no further phase freedom.

Let M₁,M₂,M₃,M₄ be nonnegative integer multiplicities of a nonempty centered multiset selected
from these four compatible vectors. Centering gives M₁+M₂=M₃+M₄ and M₁−M₂+z(M₃−M₄)=0. As Im
z>0, all four multiplicities equal a positive integer ℓ. This proves c=4ℓ is necessary for
this support, as well as sufficient for centeredness and tightness. It is not a divisibility
theorem for arbitrary boundary geometries.

There is an integer normal form for the first support. Put D=J−H=2ht. Centering and tightness
are equivalent to h(H+J)+D²=2h² and 0<D<h, with positive integral H,J,h. Thus h divides D².
Writing h=gr,D=gs with g=gcd(h,D) and gcd(r,s)=1 gives r dividing g. Write g=Nr. Every
solution therefore has coprime positive integers r>s and a positive integer N with t=s/(2r),
h=Nr², D=Nrs, a=N(4r²−s²), H=N(2r²−s²−rs)/2 and J=N(2r²−s²+rs)/2. Conversely these formulas
satisfy both moments. Positivity follows from 2r²−s²−rs=(r−s)(2r+s)>0.

The parity rule is exact: if r is even and s is odd, N must be even; if r is odd, N is any
positive integer, whether s is even or odd. Coprimality excludes r and s both even. Indeed the
two numerators 2r²−s²±rs have the same parity, that of s(s+r); they are odd exactly in the
first case. There is no additional parity restriction.

Consequently, within exactly this anchored symmetric U support with all four first
multiplicities positive and 0<t<1/2, a lower-boundary profile is realizable if and only if the
preceding integer normal form and parity rule hold, c=4ℓ for a positive integer ℓ, b is a
positive integer with a>2b, and d=2ℓ(a−2b)/(a+2b) is a positive integer. The last formula is
the boundary equation solved for d, and also gives c>2d. For sufficiency use the preceding
frame lift: AB=(1+pq)/3, (1−A)(1−B)=AB/2, and the effects are nτX(u)X(u)* and b copies of nτAP
on the first side, mτY(v)Y(v)* and d copies of mτBP on the second. The moment and cross
identities give completeness and all required block singular values. This iff does not
classify other symmetric or nonsymmetric supports; t=0 and t=1/2 are outside its scope.

For the explicit witness take r=3,s=1,N=1, so t=1/6, h=9, H=7,J=10,a=35. Choose b=7,ℓ=7 to
obtain c=28,d=6; (35−14)(28−12)=336=8·7·6. Here ρ=sqrt(35/37), y=ρ(−1/6+i), z=(35+12i)/37,
m=42,n=34,p=1/6,q=3/17, A=10/17,B=7/12 and τ=1/490. Use X(u)=(sqrt(10/17)u,sqrt(7/17)) and
Y(v)=(sqrt(7/12)v,sqrt(5/12)). The 35 first rank-one labels have multiplicities (7,10,9,9) and
effects (17/245)X(u)X(u)*; the seven rank-two labels each have effect (2/49)P. The 28 opposing
rank-one labels have multiplicity seven per V vector and effects (3/35)Y(v)Y(v)*; the six
opposing rank-two labels each have effect (1/20)P.

The first rank-one sum is diag(5/7,5/7,1), completed by (2/7)P; the opposing rank-one sum is
diag(7/10,7/10,1), completed by (3/10)P. Thus both POVMs sum to I₃ and every specified rank is
exact. To check the full block condition, use square-root rank-one factors and rank-two
factors sqrt(2/49)J₀,sqrt(1/20)J₀, where J₀:C²→C³ is the coordinate inclusion. For w=u*v,
|X(u)*Y(v)|²=(35/102)(|w|²+sqrt(2)Re w+1/2)=35/102. The three scalar smaller Gram matrices are
(17/245)(3/35)(35/102)=(17/245)(1/20)(10/17)=(2/49)(3/35)(7/12)=1/490. The rank-two block is
I₂/sqrt(490). Every block therefore has rank min(r_i,s_j), and all its nonzero singular values
are γ=1/sqrt(490).

Dividing the first count list by seven and the second by two gives (5,1)/(14,3), excluded in
the preceding five-effect section. It has the same p,q and lower equality, but τ=1/35. Thus
existence at the multiplied counts does not imply existence after dividing counts. Forward
replication remains valid: divide first-side effects by R and repeat each R times, and do the
same with S on the second side; γ is divided by sqrt(RS). In the present witness (7,10,9,9) is
not componentwise divisible by seven, so it is not seven repetitions of a five-label
measurement. The nonuniform construction lies outside the listed triangle and both-divisible-
by-four sectors.
