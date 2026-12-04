---
bibkey: gujralwang2025khovanovtorsion
authors: Onkar Singh Gujral; Joshua Wang
year: 2025
title: A minimality property for knots without Khovanov 2-torsion
doi: 10.2140/agt.2025.25.4073
url: https://arxiv.org/abs/2310.06163v1
claim: Theorem 1 proves minimal rational reduced Khovanov rank under proper rational tangle replacement when integral unreduced Khovanov homology has no 2-torsion.
strata_touched: []
license: citation-only
triage: anchor
---

# Khovanov torsion and proper rational tangle replacement

Shumakovitch conjectures an integral Khovanov class of order two for every nontrivial knot. Gujral and Wang prove rank minimality under proper rational tangle replacement for knots without 2-torsion. Their Corollary 2 includes unknotting-number-one knots and proper rational replacements of the unknot or trefoils.
[Original conjecture](https://arxiv.org/abs/math/0405474) · [Rank-minimality theorem](https://doi.org/10.2140/agt.2025.25.4073)

## Quantitative refinement and arbitrary fixed-tangle families

Write \(r(K)\) for the rational reduced Khovanov rank and \(t_2(K)\) for the number of cyclic 2-primary factors of integral unreduced Khovanov homology, summed over gradings. For any two knots differing by a proper rational tangle replacement,
\[
t_2(K)\ge\max(0,(r(K)-r(J))/2).
\]
The coefficient is sharp. The Bar-Natan module maps satisfy \(gf=H\) and \(fg=H\). The image of multiplication by \(H\) intersected with its kernel contains one direction per torsion factor of exponent at least two. The Gujral–Wang kernel comparison therefore bounds the rank decrease by the number of exponent-one factors. The reduced and unreduced cone ranks and the integral universal coefficient formula imply the stated count bound.

For a fixed two-strand tangle admitting a knot closure \(J\), the double branched cover of its exterior has first homology \(\mathbb Z\oplus T\). Along primitive slopes \(\gamma_h=\gamma_0+2h\beta\), with \(\gamma_0,\beta\) an integral basis and \(\ell(\beta)\ne0\) in the free homology coordinate, all closures are proper replacements. Their determinants equal \(|T|\,|\ell(\gamma_0)+2h\ell(\beta)|\). Since the determinant bounds the rational reduced Khovanov rank below, the 2-primary count grows at least linearly along these slope lines. The theorem gives a determinant threshold for arbitrary knot closures in the proper replacement class. The general conjecture remains open.
[Quantitative proof and independently checked formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1402)

## Homological-degree and signed-Jones bounds

The proper rational tangle maps also give homological-degree torsion-count inequalities. If \(K\) differs by one proper rational tangle replacement from a rationally Khovanov-thin knot, then its integral unreduced order-two subgroup has dimension at least \((\det K-1)/2\). The signed Jones evaluation on the pawn and knight decomposition, together with the torsion-length bound from proper tangle maps, proves this inequality. In particular it holds for every almost-alternating knot by changing its dealternating crossing. This establishes the existence of 2-torsion when \(\det K>1\). The determinant-one almost-alternating case and the universal conjecture remain open.
[Full proof, grading conventions and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7397465868)

## Determinant-one almost-alternating knots of nondefinite signature

The rational reduced Bar-Natan decomposition into a pawn and knights, together with the bigraded mod-two splitting of ordinary Khovanov homology, yields an extremal order-two torsion criterion. For an A-almost-alternating diagram in the precise Dasbach–Lowrance sense with negative crossing count unequal to one, a nonzero element of order two occurs in integral Khovanov homology at bidegree ((2-c_-,j_{\min}+2)). The mirrored B-almost-alternating statement holds when the positive crossing count is unequal to one.

A nontrivial determinant-one almost-alternating knot has integral Khovanov order-two torsion if its Seifert genus is not divisible by four or its absolute signature is strictly less than twice its Seifert genus. In particular this covers the determinant-one genus-at-most-three subclass, and every nontrivial almost-alternating knot of signature zero. The proof uses the extremal rational Bar-Natan knight profile, the almost-positive Rasmussen invariant, and the divisibility of the rank of a definite even unimodular Seifert lattice.

Any surviving determinant-one counterexample, after possible mirroring, is genuinely almost positive, inadequate, definite, and has positive Seifert genus divisible by four, with rational Bar-Natan knights all of length two. The independent review further excludes a type-II chosen almost-positive diagram and braid index at most three. The definite remaining class is open. Historical priority of the new subclass deduction has not been established.

[Complete proof and independent source and mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7399379001)
