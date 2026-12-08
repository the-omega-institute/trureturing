---
bibkey: zhangchen2026symmetriccodelength
authors: Yu-Xuan Zhang; Jing-Ling Chen
year: 2026
title: Optimal lengths of permutation-invariant quantum codes
doi: null
url: https://arxiv.org/abs/2612.00683v1
claim: For permutation-invariant qubit codes, the paper establishes general finite lower bounds and asks for the leading coefficient of the minimum length.
strata_touched:
  - D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding
license: citation-only
triage: anchor
---

# Optimal lengths of permutation-invariant quantum codes

The Introduction and equations (11) and (16) leave a gap between the
general lower bound and the available constructions for a logical qubit
protected from arbitrary errors on (t) sites. Distance, rather than the
number of known erasure positions, is the parameter in the support result.
[Primary text](https://arxiv.org/abs/2612.00683v1)

The proof below the source's full open question uses normalized Dicke
states and Knill–Laflamme compression. Distance at least (d) requires
(d+1) occupied weights. At this support size the diagonal conditions force
alternating logical words with squared coefficients proportional to
absolute Lagrange barycentric weights. Local raising operators then
impose repeated short shifts. For (d=2t+1) and (t\ge2), the minimum gap
is at least (t+2) by strict log-concavity of the shift magnitudes after
the barycentric constraint. This gives (n\ge(2t+1)(t+2)).

At distance five, six occupied weights give a minimum length of 21.
The lower proof covers arbitrary complex occupation coefficients.
Aydin, Alekseyev and Barg supply the attaining six-weight code in
Example 5. Their 19-qubit construction uses more weights. Ouyang gives
the arithmetic-gap gnu construction reobtained at equality in the
separated-support bound. At distance seven, eight occupied weights
give a minimum length of 43 and a unique support at that length. The
unrestricted leading coefficient remains open. At distance nine with
ten occupied weights, the exact minimum is 73 with a unique support.
The attaining code comes from the same Aydin–Alekseyev–Barg family.
[Distance-nine certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7357587148)
[Distance-seven certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7356071294)
[Scribe proof](../../Blueprint/D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.md#dicke-support-constraints-for-exact-recovery) · [Aydin, Alekseyev and Barg](https://arxiv.org/html/2310.05358v3#Thmexample5) · [Ouyang](https://arxiv.org/abs/1302.3247) · [Full proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1292)

At minimum support, exact feasibility reduces to real nonnegative
polynomial interpolation for each adjacent-shift orientation. This yields
a rational semidefinite formulation. An interpolation bound excludes
quadratic coefficient two in this sector and gives
`n > (2 + 1/64) t^2` for `t >= 1024`. Bond et al.'s conjecture
concerns all supports.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7357156596) · [Bond et al., Conjecture 3.1](https://arxiv.org/html/2603.10981)

With (d+r) occupied weights the diagonal moment data reduce to a
three-component real polynomial of degree at most (r−1). The full
shift equations retain the shared row phases. At (r=2) an explicit
separated support can have no logical basis with disjoint Dicke supports.
[Exact larger-support reduction](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7357156596)

A nonsquare squared norm of the Bloch polynomial strengthens the
short-shift count. The Pauli commutator also gives a minimum-gap
bound without a norm restriction. For odd distance (d=2t+1), t≥2,
with exactly (d+2) occupied weights, the minimum
spacing in this sector is at least (t+1), giving (n≥2t²+4t+2).
[Short-shift proof](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7361688343) · [Commutator proof](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7361940944) · [Scribe proof](../../Blueprint/D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.md#dicke-support-constraints-for-exact-recovery)

The fixed support `(1,7,14,20,27,33,44,50)` at length 52 allows
complex phases for exact distance seven and excludes all real
codeword bases on that support in the given Dicke basis.
[Exact complex-versus-real witness](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7357720018)

When the Bloch polynomial has square squared norm, a polynomial
spinor frame isolates one orientation of the short-shift equations
even for changing logical eigendirections. For d=2t+1, t≥2^140 and
support size d+r with 1≤r≤2^−120 t, weighted interpolation gives the
quadratic bound n>(2+2^−120)t². This includes growing sublinear excess
in the square-norm sector.
[Proof and constants](https://github.com/the-omega-institute/trureturing-requests/issues/1292#issuecomment-7365150670)
