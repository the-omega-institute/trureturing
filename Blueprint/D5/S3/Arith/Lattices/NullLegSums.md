# Sums of Integer Null Legs

## Abstract

An integer displacement with one time component and finitely many space components need not be a sum of integer null vectors that point to the future, even when its interval and parity allow it. Pairing with a vector of interval at least 2 and odd support gives an obstruction. Pairing with a null vector gives a sufficient condition on the interval, which is also necessary when the pairing is 2 and all components of the null vector are odd.

**Theorem 1.1 (Interval at least two and odd support).**

$$\begin{aligned}\forall c\in \mathbb{Z} \times \mathbb{Z}^{I}: c_{0}>0 \land Q(c)\ge 2 \land c_{0}\text{ odd } \land (\forall i\in I, c_{i}\text{ odd } \lor c_{i}=0)\\\implies (\forall n\text{ null leg }, \langle c,n\rangle\ge 2)\\\land (\forall v, \langle c,v\rangle\le 3 \land Q(v)\neq 0 \implies \neg \operatorname{Laid}(v))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/NullLegSums.not_laid_of_odd_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here I is a finite index set. A displacement v has an integer time component v_0 and integer space components v_i for i in I. The pairing is ⟨v,w⟩ = v_0 w_0 - Σ v_i w_i, and the interval is Q(v) = ⟨v,v⟩. A null leg is a displacement n with n_0 > 0 and Q(n) = 0. Laid(v) means that v is the sum of a finite list of null legs with at least one member; repetitions are allowed.

Let S be the set of indices with c_i ≠ 0, let s be the sum of the squares n_i² over S, and write Q for Q(c). The Cauchy–Schwarz inequality on S gives (c_0 n_0 - ⟨c,n⟩)² ≤ (c_0² - Q) s, and s ≤ n_0². Hence ⟨c,n⟩ ≥ 1. Suppose that ⟨c,n⟩ = 1. Since c_0 and the c_i with i in S are odd, n_0² - s has the parity of ⟨c,n⟩, so it is odd and s ≤ n_0² - 1. The inequality then becomes (c_0 - n_0)² + (Q - 1)(n_0² - 1) ≤ 0. As Q ≥ 2, this forces c_0 = n_0 = 1 and contradicts c_0² ≥ Q.

A sum of two or more null legs therefore has pairing at least 4 with c, and a single null leg has interval 0. In particular c itself is not a sum of null legs if Q(c) is 2 or 3, because ⟨c,c⟩ = Q(c). For example, for every d ≥ 7 the displacement with time component 3, seven space components 1 and d - 7 space components 0 has interval 9 - 7 = 2, so it is not a sum of null legs.

The conditions on c cannot be weakened. The displacement c = (3; 1, 1, 1, 1, 1, 1, 1, 1, 0) has interval 1 and pairing 1 with the null leg (3; 1, 1, 1, 1, 1, 1, 1, 1, 1). The displacement (2; 1, 1) has interval 2 and even time component, and its pairing with (1; 1, 0) is 1. The displacement (3; 2, 1, 1, 1) has interval 2 and a nonzero even space component, and its pairing with (2; 1, 1, 1, 1) is 1. With c_0 = -3 and seven space components 1 the pairing with (1; 1, 0, 0, 0, 0, 0, 0) is -4. Both constants of the conclusion are best possible. For c = (3; 1, 1, 1, 1, 1, 1, 1) the null legs (1; 1, 0, 0, 0, 0, 0, 0) and (1; 0, 1, 0, 0, 0, 0, 0) have pairing 2 with c, and their sum has pairing 4 and interval 2.

For c = (3; 1, 1, 1, 1, 1, 1, 1) the lower bound is a known property of the anticanonical class of the plane blown up in seven points. Artebani and Pérez Garbayo (arXiv:2403.09945, proof of Proposition 1.2) derive it for nef classes from the genus formula and the Hodge index theorem.

**Theorem 1.2 (A sufficient condition on the interval).**

$$\begin{aligned}\forall w,v\in \mathbb{Z} \times \mathbb{Z}^{I}: w\text{ null leg } \land \langle v,w\rangle>0 \land Q(v)\ge 0 \land 2\langle v,w\rangle\mid Q(v)\\\implies \operatorname{Laid}(v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/NullLegSums.laid_of_two_mul_pair_dvd_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index set I is finite, and no parity of w is assumed. Write Q(v) = 2a⟨v,w⟩. Then a ≥ 0, and n = v - a w satisfies Q(n) = Q(v) - 2a⟨v,w⟩ = 0 and ⟨n,w⟩ = ⟨v,w⟩ > 0. If n_0 were at most 0, the Cauchy–Schwarz inequality would give ⟨n,w⟩ ≤ 0. So n is a null leg, and v is the sum of n and a copies of w.

The sign conditions are needed. For w = (1; 1) the displacement (0; 0) has pairing 0 and interval 0, and (0; -2) has pairing 2 and interval -4. Neither is a sum of null legs, because the time component of such a sum is positive.

**Theorem 1.3 (Pairing two with an odd null leg).**

$$\begin{aligned}\forall w,v\in \mathbb{Z} \times \mathbb{Z}^{I}: w\text{ null leg } \land w_{0}\text{ odd } \land (\forall i\in I, w_{i}\text{ odd }) \land \langle v,w\rangle=2\\\implies (\operatorname{Laid}(v) \iff 0\le Q(v) \land 4\mid Q(v))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/NullLegSums.laid_iff_four_dvd_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index set I is finite. Let n be a null leg. Because all components of w are odd, ⟨n,w⟩ has the parity of Q(n) = 0, and the Cauchy–Schwarz inequality gives ⟨n,w⟩ ≥ 0. If ⟨n,w⟩ = 0, then the sum of the squares (w_0 n_i - n_0 w_i)² vanishes, so w_0 n = n_0 w. Pairing with v gives w_0⟨v,n⟩ = 2n_0. As w_0 is odd, ⟨v,n⟩ is an even number 2a, and n = a w with a > 0.

Let v be a sum of null legs. Their pairings with w are even, nonnegative and add up to 2. So one leg n has pairing 2 and every other leg is a positive integer multiple of w. Hence v = n + a w with an integer a ≥ 0, and Q(v) = 2a⟨n,w⟩ = 4a.

The converse is the preceding theorem with ⟨v,w⟩ = 2.

The parity of the components of w matters. With w = (2; 1, 1, 1, 1) the displacement (2; 1, 1, 0, 0) has pairing 2 and interval 2 and is the sum of (1; 1, 0, 0, 0) and (1; 0, 1, 0, 0).

A vector with all components odd is a characteristic vector of the odd unimodular lattice: its pairing with any v has the parity of Q(v). The norm of a characteristic vector is congruent to the signature modulo 8 (van der Blij's lemma; see Borcherds, arXiv:math/9911195, section 0.1), so an odd null leg exists only if the number of space components is congruent to 1 modulo 8.

**Theorem 1.4 (All intervals congruent to two modulo four).**

$$\begin{aligned}\forall d\ge 9, d\equiv 1\pmod{8}, \forall q>0, q\equiv 2\pmod{4},\\\exists v\in \mathbb{Z} \times \mathbb{Z}^{d}, v_{0}>0 \land Q(v)=q \land \neg \operatorname{Laid}(v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/NullLegSums.exists_not_laid_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write d = 8m + 1 with m ≥ 1 and q = 4k - 2 with k ≥ 1. The displacement w = (2m + 1; 2m - 1, 1, ..., 1) is a null leg with odd components, because (2m + 1)² - (2m - 1)² = 8m. Let f and g be the unit vectors of two space directions in which w has component 1, and put v = k w - f - g. Then v_0 = k(2m + 1) > 0, ⟨v,w⟩ = 2 and Q(v) = 4k - 2 = q. Since q is not divisible by 4, the preceding criterion shows that v is not a sum of null legs.

The interval is preserved by every integral Lorentz transformation. Displacements with different intervals are therefore inequivalent, and in each of these dimensions infinitely many classes of future-pointing displacements with positive even interval are not sums of null legs.

## References

- Truth anchor: `D5/S3/Arith/Lattices/NullLegSums.exists_not_laid_interval`
- Truth anchor: `D5/S3/Arith/Lattices/NullLegSums.laid_iff_four_dvd_interval`
- Truth anchor: `D5/S3/Arith/Lattices/NullLegSums.laid_of_two_mul_pair_dvd_interval`
- Truth anchor: `D5/S3/Arith/Lattices/NullLegSums.not_laid_of_odd_support`
