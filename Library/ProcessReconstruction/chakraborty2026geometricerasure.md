---
bibkey: chakraborty2026geometricerasure
authors: Avik Chakraborty, Tanay Kibe, Ayan Mukhopadhyay, Nicolas Pinochet
year: 2026
title: 'How Black Holes Hide Information: Geometrized Eigenstate Thermalization'
doi: 10.48550/arXiv.2612.15638
url: https://arxiv.org/abs/2612.15638v1
claim: The source relates geometric erasability to annular entropy comparisons, proves global optimality for one and two gaps, and conjectures global optimality for every finite number of gaps.
strata_touched: []
license: citation-only
triage: anchor
---

# Global optimality of recursive geometric erasure

For every positive circumference and temperature in the nonrotating leading-order continuum BTZ model, and every integer \(m\ge 1\), the unrestricted erased-length supremum is
\[
E_{\le m}^{\max}=C-\mathcal P_m(C-L_1).
\]
Here \(L_1\) is the one-gap threshold and \(\mathcal P_m\) is the infimum of the final retained length for the disk-rule recursion with \(m\) leaves. This proves Conjecture 4.8 of Chakraborty, Kibe, Mukhopadhyay and Pinochet. [Source, §4.4 and Appendices A.3–A.4 and C.1–C.2](https://arxiv.org/html/2612.15638v1) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1984)

## Partition inequalities

Rescale lengths by the positive BTZ parameter and remove the common entropy factor and endpoint constant. Write \(s(x)=\log\sinh x\) for the geodesic contribution and \(H=C\) for the horizon contribution. Monotonicity of \(s\) and the threshold equality \(H+s(L_1)=s(C-L_1)\) give \(H+s(g)\le s(C-g)\) exactly for \(g\le L_1\).

On a line of span \(L\), or on a circle of circumference \(C\), consider positive retained intervals separated by positive gaps. Selecting a subset \(S\) of gaps partitions the retained intervals into consecutive blocks. Write \(\ell_B\) for the span of a block, including gaps internal to that block. Allow the empty selection on the line and take its sole block to have length \(L\). On the circle require a nonempty selection. Call the profile feasible for the partition inequalities if every allowed selection satisfies
\[
\sum_B s(\ell_B)\ge K+\sum_{i\in S}s(g_i),\qquad
K=\begin{cases}s(L)&\text{on the line},\\ H&\text{on the circle}.\end{cases}
\]

For a fully connected recovery wedge the circle inequalities follow from the source's entropy model. Cut in a selected gap. The matching with an enclosing arc for each block and an individual arc for every internal gap is horizon-free and noncrossing. Appendix A.3 realizes this ordered pairing as a homology candidate. Comparing its cost to the horizon plus all individual gaps and cancelling the internal-gap costs gives the required inequality. The source's compression theorem reduces the upper bound to fully connected recovery wedges. [Theorem 4.1 and Appendices A.3–A.4](https://arxiv.org/html/2612.15638v1)

The partition comparisons are necessary for a fully connected recovery wedge. The induction works with this relaxed input and constructs a new arrangement. Its full geometric feasibility follows from Theorem 4.7.

## Rearranging feasible profiles

Mark each original retained interval by its length and order. On the line, we prove that a feasible profile can be rearranged by successive disk splits within its span. On the circle, we prove that a feasible profile can be rearranged by starting with a single gap of some length \(g\le L_1\) and performing disk splits within the remaining span \(C-g\). During this construction we use the algebraic disk inequality at all lengths in \((0,C)\). In both cases the final retained set is a union of the relocated marked intervals, with their original lengths and order. Adjacent marked intervals may touch.

Suppose a partition into at least two and fewer than the original number of blocks is tight. Form a smaller outer profile whose retained intervals are the block spans and whose gaps are the selected gaps. Its partition inequalities follow by coarsening the tight partition. Within each block \(B\), refine the tight partition only inside \(B\) and subtract its equality. This gives every line inequality for the profile inside \(B\).

Use induction to construct the outer profile followed by each inner profile in its assigned block span. A block can form part of a larger retained interval if two relocated blocks touch. Keeping any flanks on either side preserves every inner disk split. At fixed erased length \(x\), the slack
\[
s(u)+s(v)-s(u+x+v)-s(x)
\]
increases with either retained length \(u,v\), because \(s'\) decreases. Apply this along the inner tree, assigning an attached flank to the child on its side. The final number of physical intervals is at most the number of original marked intervals.

If no such partition is tight, choose two gaps of lengths \(x\ge y\) and change them to \(x+t,y-t\), with all other lengths fixed. By concavity the comparison selecting all gaps survives for \(0\le t<y\). All intermediate comparisons start with positive slack and there are finitely many of them. Stop at the first tight intermediate comparison or when the smaller gap vanishes. On the circle also stop if the larger gap reaches \(L_1\), so every single-cut comparison stays valid. A tight intermediate comparison gives the preceding reduction. When a gap vanishes, merge its bordering intervals. Every comparison of the merged profile is a limit of a comparison omitting that gap. Its block spans and its selected gaps have positive limiting lengths. Induction applies to the merged profile, and the two original marked intervals can be marked consecutively within their relocated merged interval.

For the line induction, one retained interval needs no split and two are governed by the disk rule itself. With three or more there are at least two gaps for the transfer, and the empty cut is identically tight. A proper tight partition or a gap merger reduces the number of intervals in every recursive problem.

For the circle induction, the single-cut comparisons imply \(g_i\le L_1\) for every gap. One gap is the base case. Whenever a gap reaches \(L_1\), cut there. Each line comparison on the complement follows from the circle comparison that also selects this gap, using \(H+s(L_1)=s(C-L_1)\). Apply the line result. Otherwise use the tight partition or transfer operation. A proper tight partition reduces the outer circle problem and leaves line profiles inside its blocks. If a gap vanishes at the transfer endpoint, handle the merger first. This completes the circle induction.

## Returning to geometric erasability

The rearrangement preserves the total retained length. If its initial gap has length \(g<L_1\), uniformly shrink the entire disk construction by \((C-L_1)/(C-g)\) and place it in the complement of a gap of length \(L_1\). Every disk rule continues to hold by Proposition C.2 since \(x s'(x)=x\coth x\) is increasing and convex. The retained length weakly decreases. Pad to \(m\) leaves if necessary by adding short positive gaps. Their disk inequalities follow from \(s(x)\to-\infty\) at zero. Theorem 4.7 makes the resulting construction geometrically erasable. It erases at least as much as the original fully connected profile. The same theorem gives the reverse bound because every recursive construction is included in the unrestricted supremum. [Theorems 4.1 and 4.7 and Proposition C.2](https://arxiv.org/html/2612.15638v1)

The proof also gives the comparison theorem for any increasing differentiable interval entropy with strictly decreasing derivative, increasing convex \(x s'(x)\), and divergence to negative infinity at zero, under the same annular compression, matching, threshold and disk-construction hypotheses. The rotating BTZ interval formula has those analytic properties by Appendix B.3. The application to rotating geometry depends on the corresponding geometric hypotheses. [Appendix B.3](https://arxiv.org/html/2612.15638v1)

## Sharp dependence on the gap budget

Fix circumference and temperature, let \(\ell=C-L_1\), and put \(d=\log 2/\log(1+\sqrt 2)\). The optimal retained length is of order \(m^{1-1/d}\). In particular,
\[
\mathcal P_m(\ell)\ge\ell\,m^{1-1/d}.
\]

For any allowed split \((u,x,v)\) of length \(L\), Proposition C.2 permits shrinking the lengths by a common factor tending to zero. The limiting disk inequality is \(uv\ge Lx\). Write \(U=u/L\), \(V=v/L\), and \(f(U)=(1-U)/(1+U)\). Then \(V\ge f(U)\). To show \(U^d+f(U)^d\ge 1\), the involution \(f\) reduces the domain to \(0\le U\le r=\sqrt 2-1\). The endpoint values are both one. In the interior the sign of the derivative is the sign of \(R(U)-1\), where \(R(U)=(U/f(U))^{d-1}(1+U)^2/2\). The logarithmic derivative of \(R\) has numerator \((d-1)+2dU-(d+1)U^2\) over the positive denominator \(U(1-U^2)\). The numerator is negative at zero and positive at \(r\) since \(d>3/4>1/\sqrt 2\). Its unique zero on \((0,r)\) therefore separates a decreasing branch of \(R\) from an increasing one. Because \(R(0^+)=+\infty\) and \(R(r)=1\), the derivative of \(U^d+f(U)^d\) changes sign only from positive to negative in the interior. This proves the endpoint minimum.

It follows that \(u^d+v^d\ge L^d\) at every split. For leaf lengths \(a_j\), induction and concavity give \(\ell^d\le\sum_j a_j^d\le m^{1-d}(\sum_j a_j)^d\). The symmetric construction of Appendix B.2 gives a matching upper bound along powers of two. Adding short gaps extends that bound to every gap budget. The full equality in Conjecture 4.8 transfers the rate to unrestricted geometric erasure. [Proposition C.2 and Appendix B.2](https://arxiv.org/html/2612.15638v1)


## Quantum recovery on a limiting Cantor set

Section 5.7 asks whether the microscopic state remains recoverable from
the observables surviving countably many erasures. For a fixed finite
logical shell and a common normal encoding, the optimum of a continuous
logical channel loss on the decreasing intersection equals the limit of
the stage optima. [Decoder compactness](https://github.com/the-omega-institute/trureturing-requests/issues/1981)

In the vacuum massive scalar field on a spatial line, the intersection
of the local one-particle spaces over neighborhoods of a compact null
set consists of its supported \(H^{-1/2}\) field smearings. The
\(H^{1/2}\) momentum smearings vanish. The Weyl lattice identity gives
an abelian retained algebra. At positive Hausdorff dimension a
Frostman measure has finite logarithmic energy and supplies a
nonconstant field observable.

For the vacuum chiral \(U(1)\) current, the outer retained algebra of
a compact null set is scalar. In \(H^{1/2}(S^1)\) modulo constants,
the representatives in the intersection are constant outside every
neighborhood and hence almost everywhere on the circle. For positive
Hausdorff dimension, primitives of signed Frostman measures on four
ordered pieces of the set give a symplectic pair commuting with every
complement-localized observable. The commutant of the open complement
is therefore noncommutative in this model.

With a compatible fixed normal encoding of a \(d\)-dimensional
logical shell, the limiting entanglement fidelity is at most
\(1/d\) in the massive scalar model and equals \(1/d^2\) in the
current model. These bounds apply to recovery from the outer retained
algebra. [Source, §5.7](https://arxiv.org/html/2612.15638v1#S5.SS7) · [Free-field proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/2007) · [Weyl lattices](https://doi.org/10.1063/1.1703912)


### Coherent energy at a spatial cutoff

In the vacuum chiral current, use the angular rotation generator
\(L_0\). For two smooth coherent displacements with smearing derivatives
supported in an open set of angular length \(s\), fixing the Weyl
commutator phase to \(e^{i\theta}\), \(|\theta|\leq\pi\), gives the
sharp total mean excitation energy infimum \(2\pi|\theta|/s\).
Compressing the derivative support onto a circle of length \(s\)
preserves the oriented symplectic area and the derivative energy.
The sharp periodic Fourier inequality gives the lower bound and
a circular path gives smooth approximants with exact phase.

For ordinary smearing support in separated intervals, each component
path is closed. The longest component length replaces \(s\) in the
sharp infimum. At binary Cantor stage \(n\) this increases the
cost by \(2^n\). The derivative-localized smooth optimizers can converge
strongly in the current one-particle norm to a singular Weyl pair with
infinite \(L_0\) energy.

If the limiting smearings \(f,g\) are specified, the optimal energy
times the stage length has a finite limit inferior exactly when
\(df=a\mu\) and \(dg=b\mu\) for square-integrable densities against the
equal-weight Cantor measure \(\mu\). The minimum is
\(k(\lVert a\rVert_2^2+\lVert b\rVert_2^2)\), where
\(k\int|f'|^2\) is the mean excitation energy of the coherent vector.
Square-integrable densities give recovery sequences by averaging
the charges within each cell. Duality forces the densities in any
sequence with bounded normalized energy. [Energy proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/2008) · [Current model](https://arxiv.org/html/2012.14401v3#S4.SS1) · [Two-interval duality](https://arxiv.org/abs/1809.00026)
