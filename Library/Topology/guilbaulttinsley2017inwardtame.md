---
bibkey: guilbaulttinsley2017inwardtame
authors: Craig R. Guilbault and Frederick C. Tinsley
year: 2017
title: Noncompact manifolds that are inward tame
doi: 10.2140/pjm.2017.288.87
url: https://doi.org/10.2140/pjm.2017.288.87
claim: Theorem 1.3 characterizes near pseudocollarability using absolute inward tameness and strong almost perfect semistability. Section 7 asks whether the Section 6 examples admit arbitrarily small wide homotopy collars.
strata_touched: []
license: citation-only
triage: anchor
---

# Wide homotopy collars in the Guilbault–Tinsley examples

A wide homotopy collar consists of a clean neighborhood of infinity
and a compact codimension-zero submanifold whose inclusion is a
homotopy equivalence. The second question in the published §7 asks
whether the specific examples of §6 lack arbitrarily small wide
homotopy collars. They admit no wide homotopy collar neighborhood of
infinity. In fact every connected clean neighborhood \(B\) of the end
has nonzero integral homology relative to \(\partial B\).
[Published definition and questions](https://doi.org/10.2140/pjm.2017.288.87)

A compact homotopy core can be enlarged by filling bounded components
of its complement. A mod-two intersection pairing with a proper ray
shows that components meeting the original boundary are bounded.
The enlarged core remains a homotopy equivalence, so its connected
exterior would have \(H_*(B,\partial B;\mathbb Z)=0\).

Cut a putative such \(B\) at a deep preferred neighborhood \(N_j\).
Claim 6.12 puts the homology of \((N_j,\partial N_j)\) in degree
\(n-2\) with rank three. Excision, the triple sequence and compact
Poincaré–Lefschetz duality put the homology of \((B,N_j)\) in
degree three. Thus \(N_j\to B\) induces an isomorphism on \(H_1\)
and a surjection on \(H_2\) over \(\mathbb Z\).

Write \(\pi_1(N_j)=F_3/D_j\) using the stage relators of §6.
The containment \(D_{j+1}\subseteq[D_j,D_j]\) makes consecutive
group \(H_2\) maps zero by the five-term sequence. The natural
Hopf comparison then forces \(H_2(\pi_1(B);\mathbb Z)=0\).
The map \(F_3\to\pi_1(B)\) is an isomorphism on \(H_1\) and
surjective on \(H_2\). It induces isomorphisms on lower central
quotients, so residual nilpotence makes the map injective.
The map kills the nontrivial relators in \(D_j\), yielding the
contradiction.

The general implication from wide homotopy collars to near
pseudocollarability remains open here. The complete proof for
the Section 6 examples and its formalization targets are
recorded in Requests.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1156)
