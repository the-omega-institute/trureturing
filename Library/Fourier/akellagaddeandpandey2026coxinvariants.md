---
bibkey: akellagaddeandpandey2026coxinvariants
authors: Sriram Akella, Abhijit Gadde, Jay Pandey
year: 2026
title: 'Multi-invariants in stabilizer states'
doi: 10.48550/arXiv.2601.16258
url: https://arxiv.org/abs/2601.16258v1
claim: 'Section V.3 conjectures a product formula for finite-Coxeter stabilizer multi-invariants. The parabolic coset basis below proves the formula for arbitrary pure qubit stabilizers and finite Coxeter systems.'
strata_touched: []
license: citation-only
triage: anchor
---

# Stabilizer multi-invariants on finite Coxeter groups

Let \((W,S)\) be a finite Coxeter system, with parties indexed by the simple reflections and \(m\) physical qubits in total. Write \(W_J\) for the standard parabolic subgroup on \(J\subseteq S\), \(G_J\) for the stabilizers supported on those parties, and \(D(w)=\{s\in S:\ell(ws)<\ell(w)\}\) for the right descents. The invariant places a copy of the state tensor on each even chamber and a conjugate copy on each odd chamber. Every edge contracts the index of its color. Inverting group elements transports the paper's left-action convention to the right action used here. For every normalized pure qubit stabilizer state,
\[
 |Z_W|^2=2^{-m|W|/2}\prod_{w\in W}|G_{D(w)}|.
\]
This is the conjectured count of Eq. (48) after its normalization by \(|G_S|^{|W|/2}\). [Source, §V.2–V.3](https://arxiv.org/html/2601.16258v1#S5.SS3)

## A basis for the color constraints

For \(w\in W\), let \(b_w\) be the indicator of the parabolic coset \(wW_{D(w)}\). Each coset \(xW_J\) has a unique minimum-length representative, and length is additive on its products with elements of \(W_J\). The maximum is the product with the longest element of \(W_J\). Equivalently, this maximum is the unique member whose right descents contain \(J\). Thus \(b_w\) takes value one at \(w\) and is supported elsewhere at strictly smaller length. These functions form a triangular basis of functions on \(W\). For each \(J\), the subset with \(J\subseteq D(w)\) lies in the space of functions constant on the cosets of \(W_J\). There is exactly one such \(w\) per coset, so the subset is a basis of that space. [Björner and Brenti, §§2.3–2.4](https://doi.org/10.1007/3-540-27596-7)

Let \(L\) be a binary label space with party projections \(p_s\), and \(L_J=\{v\in L:p_s v=0\text{ for }s\notin J\}\). A compatible assignment \(f:W\to L\) obeys \(p_s f(w)=p_s f(ws)\). Writing \(f=\sum_w b_w v_w\), the basis property gives precisely \(v_w\in L_{D(w)}\). For unsigned stabilizer labels, \(L_J\) is isomorphic to \(G_J\). This gives \(\prod_w |G_{D(w)}|\) assignments. Setting \(k_J=\prod_{I\subseteq J}|G_I|^{(-1)^{|J|-|I|}}\) and inverting gives \(|G_D|=\prod_{J\subseteq D}k_J\). Hence the count is \(\prod_J k_J^{[W:W_J]}\), the inclusion-exclusion product in Eq. (48).

## The phase of the graph-state sum

The contraction is invariant under independent local unitaries, which cancel on the edges. Use local Clifford graph normal form with binary adjacency \(A\). A bit at qubit \(u\) in party \(s\) is now a function \(x_u\) constant on pairs \(w,ws\), because a color edge identifies the two indices. The space \(E_s\) of such binary functions equals its orthogonal complement under the coefficient dot product. Thus the character sum of the graph amplitudes is the average of \((-1)^{Q(x)}\) over a space of dimension \(m|W|/2\), with
\[
 Q(x)=\sum_{w\in W}\sum_{u<v} A_{uv}x_u(w)x_v(w).
\]
The polar form is \(B(x,y)=\sum_w x(w)^{\mathsf T} A y(w)\). By \(E_s^\perp=E_s\), the radical consists exactly of the \(x\) for which \(Ax\) has the same party-wise edge constraints. The map \(x\mapsto(x,Ax)\) identifies that radical with compatible graph stabilizer labels.

On the radical, \(Q\) is linear. A basis of compatible labels comes from the direct sum \(\bigoplus_w b_w L_{D(w)}\). On any summand with nonempty \(D(w)\), the phase is constant on a coset of even cardinality, and its sum vanishes in \(\mathbb F_2\). The empty descent set has only the zero label. Thus the radical has zero quadratic phase. Squaring the average and summing over the first argument of the polar form gives \(2^{-m|W|/2}\) times the radical cardinality, proving the stated equality.

The invariant is nonnegative by chamber reflection. A reflection hyperplane divides the chambers into conjugate halves with opposite parity. A chamber edge crossing the hyperplane has its two endpoints exchanged by the reflection, which also preserves its color. Contracting the two halves is therefore a sum of modulus squares over the cut-edge indices. The squared formula gives strict positivity for every pure stabilizer state.

## Information from cuts

For \(m_J\) qubits in \(J\), the reduced purity is \(\operatorname{Tr}\rho_J^2=|G_J|2^{-m_J}\). For each simple reflection \(s\), the pairing \(w\leftrightarrow ws\) shows that it is a descent in exactly half the chambers. Moreover, left multiplication by the longest element complements the right descent set since \(\ell(w_0w)=\ell(w_0)-\ell(w)\). Consequently,
\[
 Z_W=\prod_{\{J,J^c\}}(\operatorname{Tr}\rho_J^2)^{|\{w:D(w)=J\}|},
\]
with one term for each unordered nontrivial cut. Every such invariant of a pure qubit stabilizer state is determined by its two-block purities. In the commuting Coxeter case, each descent set occurs once, recovering the arbitrary-party replica-two factorization.

[Proof and formalization request #1996](https://github.com/the-omega-institute/trureturing-requests/issues/1996)
