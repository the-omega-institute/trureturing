# The fivefold return-gap bound

## Abstract

Three flank labels and predecessor survival force a fivefold return gap.

For a one-sided word, the minimum gap is the least positive distance between starts of equal length-n factors. For a uniformly recurrent word these positive repeat gaps exist, and there is a finite maximum gap over consecutive occurrences of all length-n factors. Uniform recurrence means that at each length some finite window size suffices to contain every factor of that length. UR denotes uniform recurrence and EP denotes eventual periodicity. The gap and recurrence functions are written for the displayed word u.

**Theorem 1.1 (Five minimum gaps at unbounded lengths).**

$$\forall \operatorname{A}: \operatorname{Type}, \forall \operatorname{u}: \operatorname{Nat} \Rightarrow \operatorname{A}, \operatorname{Finite}\left(\operatorname{A}\right) \land \operatorname{UR}\left(\operatorname{u}\right) \land \neg\operatorname{EP}\left(\operatorname{u}\right) \implies \forall \operatorname{N}: \operatorname{Nat}, \exists \operatorname{n}, \operatorname{N} \leq \operatorname{n} \land 0 < \operatorname{n} \land 5 \cdot \operatorname{m}\left(\operatorname{n}\right) \leq \operatorname{M}\left(\operatorname{n} + 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ReturnWords/CassaigneFiveBound.unbounded_five_mul_minGap_le_maxGap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julien Cassaigne (2008). *On extremal properties of the Fibonacci word*. DOI: [10.1051/ita:2008003](https://doi.org/10.1051/ita:2008003). URL: <https://www.numdam.org/item/10.1051/ita:2008003.pdf>.

*Commentary.*

For every finite alphabet and every uniformly recurrent word that is not eventually periodic, each threshold has a positive length at or beyond it where the maximum gap at length n + 2 is at least five times the minimum gap at length n. Every finite prefix of a common continuation occurs with each of two distinct preceding letters, and arbitrarily long prefixes are right-special. If the strict opposite gap bound held throughout a tail, each of ten successive special-prefix lengths supplies a window of three visits from a selected copy with sufficient right context, giving two ordinary flanks and one exceptional flank. Each step deletes the exceptional visit. The surviving starts give the merger rows, the lower bound for the skipped third gap, and the consecutive predecessor bounds. For the deletion pattern 212, the same physical predecessor and copy survive both of the last two transitions. The finite obstruction excludes the resulting nine-step rows.

**Theorem 1.2 (The finite-invariant product is at least five).**

$$\forall \operatorname{A}: \operatorname{Type}, \forall \operatorname{u}: \operatorname{Nat} \Rightarrow \operatorname{A}, \operatorname{Finite}\left(\operatorname{A}\right) \land \operatorname{indStar}\left(\operatorname{u}\right) < \infty \land \operatorname{rhoStar}\left(\operatorname{u}\right) < \infty \implies 5 \leq (\operatorname{toReal}\left(\operatorname{indStar}\left(\operatorname{u}\right)\right) - 1) \cdot (\operatorname{toReal}\left(\operatorname{rhoStar}\left(\operatorname{u}\right)\right) - 1)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ReturnWords/CassaigneFiveBound.five_le_source_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julien Cassaigne (2008). *On extremal properties of the Fibonacci word*. DOI: [10.1051/ita:2008003](https://doi.org/10.1051/ita:2008003). URL: <https://www.numdam.org/item/10.1051/ita:2008003.pdf>.

*Commentary.*

For every one-sided word over a finite alphabet with both asymptotic invariants finite, the product of the two invariants after subtracting one from each is at least five. The asymptotic index uses the least positive period of each actual block, and the recurrence quotient uses the least covering window length. Finiteness of the recurrence quotient gives uniform recurrence. Finiteness of the asymptotic index excludes eventual periodicity. Least-distance repetitions bound the index from below, and longest return gaps determine the recurrence function. Both estimates use the same arbitrarily large base length n, taking the exponent of a repeated block of length n + m(n) and the recurrence ratio at n + 2. A positive error absorbs the shift and the one-sided recurrence correction R(k) = k + M(k) − 1 before tending to zero. This gives a lower bound for the infimum in Cassaigne's 2008 Open Problem 1. The exact infimum and its attainment remain open.

## References

- Truth anchor: `D5/S1/Words/ReturnWords/CassaigneFiveBound.five_le_source_product`
- Truth anchor: `D5/S1/Words/ReturnWords/CassaigneFiveBound.unbounded_five_mul_minGap_le_maxGap`
- Dependency: [D5/S1/Words/ReturnWords/CassaigneFiveFlanks](CassaigneFiveFlanks.md)
- Dependency: [D5/S1/Words/ReturnWords/CassaigneFiveTransitions](CassaigneFiveTransitions.md)
