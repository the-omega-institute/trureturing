# Return gaps and Cassaigne’s asymptotic product

## Abstract

Return gaps and the product of Cassaigne's asymptotic invariants.

For a one-sided word, the minimum gap is the least positive distance between starts of equal length-n factors. The maximum gap is taken over consecutive occurrences of a length-n factor and then over all factors. Uniform recurrence means that at each length some finite window size suffices to contain every factor of that length. UR denotes uniform recurrence and EP denotes eventual periodicity. The gap and recurrence functions are written for the displayed word u.

**Theorem 1.1 (Four minimum gaps at unbounded lengths).**

$$\forall \operatorname{A}: \operatorname{Type}, \forall \operatorname{u}: \operatorname{Nat} \Rightarrow \operatorname{A}, \operatorname{Finite}\left(\operatorname{A}\right) \land \operatorname{UR}\left(\operatorname{u}\right) \land \neg\operatorname{EP}\left(\operatorname{u}\right) \implies \forall \operatorname{N}: \operatorname{Nat}, \exists \operatorname{n}, \operatorname{N} \leq \operatorname{n} \land 0 < \operatorname{n} \land 4 \cdot \operatorname{m}\left(\operatorname{n}\right) \leq \operatorname{M}\left(\operatorname{n} + 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.unbounded_four_mul_minGap_le_maxGap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julien Cassaigne (2008). *On extremal properties of the Fibonacci word*. DOI: [10.1051/ita:2008003](https://doi.org/10.1051/ita:2008003). URL: <https://www.numdam.org/item/10.1051/ita:2008003.pdf>.

*Commentary.*

For every finite alphabet and every uniformly recurrent word that is not eventually periodic, each threshold has a positive length at or beyond it where the maximum gap at length n + 2 is at least four times the minimum gap at length n. A common infinite continuation admits two distinct preceding letters. Its prefixes have a different right extension at unbounded lengths. A hypothetical upper bound below four minimum gaps forces the three resulting contexts to cycle. The offset of the context with the different right letter identifies the preceding letter from a finite right block, contradicting the two preceding letters.

**Theorem 1.2 (Recurrence windows and consecutive occurrences).**

$$\forall \operatorname{A}: \operatorname{Type}, \forall \operatorname{u}: \operatorname{Nat} \Rightarrow \operatorname{A}, \operatorname{UR}\left(\operatorname{u}\right) \implies \forall \operatorname{n}: \operatorname{Nat}, \operatorname{R}\left(\operatorname{n}\right) = \operatorname{ENat}\left(\operatorname{n} + \operatorname{M}\left(\operatorname{n}\right) - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.recurrenceFunction_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julien Cassaigne (2008). *On extremal properties of the Fibonacci word*. DOI: [10.1051/ita:2008003](https://doi.org/10.1051/ita:2008003). URL: <https://www.numdam.org/item/10.1051/ita:2008003.pdf>.

*Commentary.*

For every uniformly recurrent word and every factor length, including zero, the least covering window length equals the factor length plus the maximum consecutive return gap minus one. A longest gap obstructs shorter covering windows. A missed factor in any proposed window would also be missed in a sufficiently late copy of that window. Consecutive occurrences bracketing the copy would exceed the largest gap.

**Theorem 1.3 (The finite-invariant product is at least four).**

$$\forall \operatorname{A}: \operatorname{Type}, \forall \operatorname{u}: \operatorname{Nat} \Rightarrow \operatorname{A}, \operatorname{Finite}\left(\operatorname{A}\right) \land \operatorname{indStar}\left(\operatorname{u}\right) < \infty \land \operatorname{rhoStar}\left(\operatorname{u}\right) < \infty \implies 4 \leq (\operatorname{toReal}\left(\operatorname{indStar}\left(\operatorname{u}\right)\right) - 1) \cdot (\operatorname{toReal}\left(\operatorname{rhoStar}\left(\operatorname{u}\right)\right) - 1)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.four_le_source_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julien Cassaigne (2008). *On extremal properties of the Fibonacci word*. DOI: [10.1051/ita:2008003](https://doi.org/10.1051/ita:2008003). URL: <https://www.numdam.org/item/10.1051/ita:2008003.pdf>.

*Commentary.*

For every one-sided word over a finite alphabet with both asymptotic invariants finite, the product of the two invariants after subtracting one from each is at least four. The asymptotic index uses the least positive period of each actual block, and the recurrence quotient uses the least covering window length. Finiteness of the recurrence quotient gives uniform recurrence. Finiteness of the asymptotic index excludes eventual periodicity. Least-distance repetitions bound the index from below, and longest return gaps determine the recurrence function. The tail estimates retain the shift by two before passing to the limit. The exact infimum and attainment in Cassaigne's Open Problem 1 remain open.

## References

- Truth anchor: `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.four_le_source_product`
- Truth anchor: `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.recurrenceFunction_eq`
- Truth anchor: `D5/S1/Words/ReturnWords/CassaigneReturnGapBound.unbounded_four_mul_minGap_le_maxGap`
- Dependency: [D5/S1/Words/Complexity/MorseHedlund](../Complexity/MorseHedlund.md)
