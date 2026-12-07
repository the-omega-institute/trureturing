# Exchange symmetry of an exact throat reading

## Abstract

Which primitive component pairs give exactly the same unsigned throat reading?

For two nonnegative integer magnitudes (a,b) with greatest common divisor one, put F(a,b)=1/2+ab/(a²+b²). The pair may lie on either coordinate axis. This measurement is symmetric under exchange, and its defect from the maximum is (a−b)²/[2(a²+b²)]. Thus nearby balanced ratios can have very close readings, making exact equality a stronger observation than agreement to finite precision.

**Theorem 1.1 (The complete fibre on primitive nonnegative pairs).**

$$F(p) = F(q) \Leftrightarrow p = q \lor p = swap(q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/PrimitiveThroatFibres.same_reading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write p=(a,b), q=(c,d). Coprimality excludes (0,0), so both squared norms are positive. Clearing the two denominators gives (ad−bc)(ac−bd)=0. If ad=bc then coprimality of a and b gives a∣c and b∣d. Coprimality of c and d supplies c∣a and d∣b. Antisymmetry of divisibility on natural numbers identifies the two components in order. If ac=bd the same argument identifies them after exchanging c and d. In the reverse direction each identification gives equality of readings by symmetry.

The two primitive axes (1,0) and (0,1) both read 1/2. The only primitive balanced pair (1,1) reads 1. The distinct ordered pairs (1,2) and (2,1) both read 9/10. On arbitrary nonzero integer vectors a common scale and component signs are also invisible, so this fibre statement applies to the reduced magnitudes. Recovering a sequence of prime-rotor turns from such a pair additionally requires arithmetic information about the allowed rotor subgroup. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356430763

## References

- Truth anchor: `D5/S3/Observer/Conditioning/PrimitiveThroatFibres.same_reading_iff`
