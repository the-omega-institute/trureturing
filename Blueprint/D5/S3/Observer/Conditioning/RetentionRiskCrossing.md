# A finite retain-or-refresh crossing from block moments

## Abstract

Which probabilities of retaining a hidden height reverse the ranking of two preparations in a finite pulse experiment?

Consider n+1 pulses, with a fresh address at each pulse. A boundary retains the hidden height with probability r and otherwise refreshes the height independently. Given a height, the address is ambiguous with probability a. Each preparation supplies moments m(j) or v(j) of a. In an independent block of j pulses the ambiguity probability is its jth moment. The formal statement permits arbitrary real moment profiles. The probability interpretation uses moments of actual preparations.

A retention pattern determines a composition c of n+1, an ordered list of positive block lengths. Let b be the number of blocks, k=n+1−b the number of retained boundaries, and w(c) the product of m over the blocks minus the product of v. Write g(r) for the sum of w(c) times rᵏ(1−r)ⁿ⁻ᵏ over all compositions. The odds polynomial P(z) sums w(c)zᵏ over the same patterns, combining equal powers. Its sign variations count the changes between successive nonzero coefficients.

**Theorem 1.1 (Odds factorization and the unique bracketed reversal).**

$$\begin{aligned}&r<1\Rightarrow g(r)=(1-r)^{n}P(\frac{r}{1-r})\\&0<l<h<1,\quad\operatorname{var}(P)\leq1,\quad g(l)>0>g(h)\\&\Rightarrow \exists t\in (l,h)\quad g(t)=0,\\&\forall u\in (0,1)\quad (g(u)=0\Leftrightarrow u=t),\\&0<u<t\Rightarrow g(u)>0,\quad t<u<1\Rightarrow g(u)<0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/RetentionRiskCrossing.retention_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factor (1−r)ⁿ from the composition sum. The remaining monomials are evaluated at the odds r/(1−r). Descartes' rule bounds the number of positive polynomial roots, counted with multiplicity, by the coefficient variation. Opposite strict signs at l and h force an interior zero by continuity. The odds increase strictly on the physical interval, giving uniqueness. Continuity also places the entire left interval on the positive side and the right interval on the negative side.

For three pulses take one preparation with ambiguity 1/6 or 5/6 with equal probability. The other has ambiguity 1/4 with probability 5/8 and 11/12 with probability 3/8. Both means are 1/2. The second-moment difference is 1/144 and the third-moment difference is −1/144. The resulting gap is r(1−2r)/144. Independent rational calculation gives the crossing at 1/2.

In the waist-route experiment g is twice the difference of equal-prior minimax errors. Its five-node and continuous preparations supply numerical moment brackets. The comparison for ten pulses uses positive and negative endpoint values near 0.922934 and 0.922935. The underlying zero-window, quadrature and coefficient estimates are supplied by the experimental source. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7335593272

## References

- Truth anchor: `D5/S3/Observer/Conditioning/RetentionRiskCrossing.retention_crossing`
