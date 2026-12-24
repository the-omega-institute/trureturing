# Reznick's Stern Divisibility Conjecture

## Abstract

The dyadic Stern divisibility counts modulo 22 and 27 agree.

**Theorem 1.1 (Equal dyadic counts modulo 22 and 27).**

$$\forall r \in \mathbb{N},\; \operatorname{card}\left(\{n \mid 0 \leq n < 2^{r} \land 22 \mid \operatorname{stern}\left(n\right)\}\right) = \operatorname{card}\left(\{n \mid 0 \leq n < 2^{r} \land 27 \mid \operatorname{stern}\left(n\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result` (`✓ std3`). ∎

*Resolves.* `Problems/reznick-2008-dyadic-stern-divisibility` (proved) by `D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"reznick-2008-dyadic-stern-divisibility","declaration_gid":"D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Bruce Reznick (2008). *Regularity Properties of the Stern Enumeration of the Rationals*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL11/Reznick/reznick4.pdf>.

*Commentary.*

Reznick poses the equality in Section 1 after equation (15). The count uses every natural index below the dyadic cutoff, including zero. For any positive modulus, the adjacent Stern residues at indices 2n and 2n+1 are obtained from (a,b) at n by replacing b or a, respectively, with a+b modulo the modulus.

Splitting each dyadic index range into even and odd indices turns the divisibility count into the iterated backward sum of the indicator of a zero first residue, starting at the residues of (0,1). The transitions preserve the states where the two residues and the modulus have greatest common divisor one.

The integer residual of a monic recurrence of order thirteen vanishes on these states for both moduli. Each successive residual is the sum of the previous residual at the two successors, so the relation holds at every depth. The two counts start with eight ones followed by 5, 13, 29, 53 and 105. The common recurrence then gives equality for every natural exponent.

## References

- Truth anchor: `D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result`
- Dependency: [D5/S3/PrimeForms/SternBrocot/AdamsonSternFareyInverse](AdamsonSternFareyInverse.md)
