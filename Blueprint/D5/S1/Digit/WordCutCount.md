# Distinct cuts of a word

## Abstract

Coincidences and exact number of distinct prefix-suffix cuts of a word written in a fixed number of digits.

A word of N base-B digits is a natural number w below B^N, with leading zeros allowed. Cutting it after c digits gives two numbers, the value of the first c digits and the value of the last N − c digits. All variables are natural numbers.

**Definition 1.1 (The cut after c digits).**

$$\operatorname{cut}(B,N,w,c)=(\lfloor w/B^{N-c}\rfloor, w \operatorname{mod} B^{N-c})$$

*Formalization.* `D5/S1/Digit/WordCutCount.cut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first entry is the prefix and the second is the suffix. The definition is used for c ≤ N.

**Theorem 1.2 (Which cuts coincide, and how many are distinct).**

$$\begin{aligned}&\forall B,N,w\in\mathbb{N},\quad w<B^{N}\implies\\&(\forall c,d\in\mathbb{N}, c<d\land d\le N\implies (\operatorname{cut}(B,N,w,c)=\operatorname{cut}(B,N,w,d)\iff d\le N-\operatorname{s}(B,w)))\\&\land \lvert\{\operatorname{cut}(B,N,w,c)\mid 0\le c\le N\}\rvert=\operatorname{s}(B,w)+1\\&\land (1\le N\implies ((\forall c,d\le N, \operatorname{cut}(B,N,w,c)=\operatorname{cut}(B,N,w,d)\implies c=d)\iff B^{N-1}\le w))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WordCutCount.cut_coincidences_and_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here s(B,w) is the number of base-B digits of w without leading zeros, with s(B,0) = 0. The first clause says that exactly the cuts 0, 1, …, N − s(B,w) coincide with one another. The second counts the distinct pairs. The third says that all N + 1 cuts differ exactly when the leading digit of the N-digit word is nonzero.

For c < d the prefix at d is the prefix at c followed by d − c further digits, so the prefix at c is the quotient of the prefix at d by B^(d−c). A positive number is strictly larger than its quotient by a number above one. Two equal prefixes are therefore both zero, and the prefix at d is zero exactly when w < B^(N−d), that is s(B,w) ≤ N − d. Conversely every cut with prefix zero is the pair (0, w).

Every cut before N − s(B,w) equals the cut at N − s(B,w), and the cuts from there up to N are pairwise different, which leaves s(B,w) + 1 pairs. Zero digits after the first nonzero digit cause no coincidence. No condition on the base is needed. For B = 0 and B = 1 the bound w < B^N leaves only w = 0, and B = 0 also forces N = 0, so the first and third clauses are then empty. The condition 1 ≤ N in the third clause is needed, because for N = 0 the single cut is trivially distinct while w = 0 lies below B^0 = 1. The other two hypotheses are needed as well, as two examples checked by hand show. The bound w < B^N is needed for the count: for B = 2, N = 0 and w = 1 there is one cut while s(B,w) = 1. The condition d ≤ N is needed in the first clause: a cut beyond N equals the cut at N, so for N = 0 and w = 0 the cuts 0 and 1 agree although 1 > N − s(B,w).

## References

- Truth anchor: `D5/S1/Digit/WordCutCount.cut`
- Truth anchor: `D5/S1/Digit/WordCutCount.cut_coincidences_and_count`
