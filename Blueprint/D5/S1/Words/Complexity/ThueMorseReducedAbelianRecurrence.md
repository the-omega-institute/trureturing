# Signed Gap and Recurrence for Reduced Abelian Thue–Morse Complexity

## Abstract

Binary digits determine the signed even-length gap and both even recurrence branches.

Write R for the reduced abelian complexity over all starting positions. Campbell, Currie and Rampersad ask how to determine the sign of R(4n+2) - R(4n) when it is nonzero and how to recur for R(4n). Both questions appear in Section 3, the Conclusion, on page 15 of arXiv:2509.16034v1 and printed page 14 of the journal version.

**Definition 1.1 (Four parity coordinates).**

$$\operatorname{AlternationParity}.\operatorname{mk} : \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \operatorname{AlternationParity}$$

*Formalization.* `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.AlternationParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the computed state the first two natural numbers are the minimum and maximum parities at n edges. The last two are those parities at n+1 edges. The corresponding factor lengths are n+1 and n+2. The computed state has each coordinate in {0, 1}.

**Definition 1.2 (Binary digit transitions).**

$$\begin{aligned}A : \mathbb{N} \to \operatorname{AlternationParity}\\A(0) = (0, 0, 0, 1)\\\forall (n : \mathbb{N}), \forall (a,b,c,d : \mathbb{N}), A(n) = (a, b, c, d) \Rightarrow \\A(2 \cdot n) = (b, a, 1 - d, 1 - a) \land \\A(2 \cdot n + 1) = (1 - d, 1 - a, d, c)\end{aligned}$$

*Formalization.* `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.alternationParity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John M. Campbell, James Currie, Narad Rampersad (2025). *Reduced complexities for sequences over finite alphabets*. DOI: [10.48550/arXiv.2509.16034](https://doi.org/10.48550/arXiv.2509.16034).

*Commentary.*

Write A for alternationParity. Starting from A(0), read the binary digits from most to least significant. Appending 0 or 1 replaces n by 2n or 2n+1. Induction using the two extrema recurrences from the paper's Lemma 2 identifies the four coordinates with the promised extrema modulo two. The base uses the empty edge interval and the one-edge factors 11 and 01.

**Theorem 1.3 (Both even branches and their signed difference).**

$$\begin{aligned}\forall (n : \mathbb{N}),\\R(4 \cdot n) = (\operatorname{if} n = 0 \operatorname{then} 1 \operatorname{else} R(n + 1) + 1 + a(n)) \land \\R(4 \cdot n + 2) = (\operatorname{if} n = 0 \operatorname{then} 3 \operatorname{else} R(n + 1) + 1 + b(n)) \land \\(R(4 \cdot n + 2) : \mathbb{Z}) - (R(4 \cdot n) : \mathbb{Z}) = (\operatorname{if} n = 0 \operatorname{then} 2 \operatorname{else} (b(n) : \mathbb{Z}) - (a(n) : \mathbb{Z}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.reducedAbelianComplexity_even_recurrence_and_signed_difference` (`✓ std3`). ∎

*Resolves.* `Problems/campbell-currie-rampersad-sign-and-recurrence` (proved) by `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.reducedAbelianComplexity_even_recurrence_and_signed_difference`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"campbell-currie-rampersad-sign-and-recurrence","declaration_gid":"D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.reducedAbelianComplexity_even_recurrence_and_signed_difference","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* John M. Campbell, James Currie, Narad Rampersad (2025). *Reduced complexities for sequences over finite alphabets*. DOI: [10.48550/arXiv.2509.16034](https://doi.org/10.48550/arXiv.2509.16034).

*Commentary.*

Here a(n) and b(n) are the first two coordinates of A(n). Lemma 3 gives the weighted run interval endpoints. For positive n the two intervals share the interval for R(n+1) shifted up by 2n. The weight 1 + (r mod 2) is invariant under that translation. The lower and upper endpoints contribute 1+a(n) and 1+b(n) respectively. Subtracting the two counts in the integers gives b(n)-a(n). At n equal to zero, the empty factor gives R(0)=1 and R(2)=3.

For n positive, n+1 is smaller than both 4n and 4n+2. At odd lengths 2n+1 with n positive, the argument n+1 is also smaller by `D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd.reducedAbelianComplexity_odd`. The remaining initial value R(1)=2 counts the two single letters. Together the branches give a recursion at every factor length.

For n positive, the signed gap is +1 when (a(n), b(n)) is (0, 1), and -1 when it is (1, 0). Equal bits give zero. Equation (11) is the absolute-value identity proved in `D5/S1/Words/Complexity/ThueMorseReducedAbelianEven.reducedAbelianComplexity_even_difference`. Its letters at the paper's indices n+1 and 3n+1 are the zero-indexed letters at n and 3n. The factor lengths are identical in both conventions.

## References

- Truth anchor: `D5/S1/Words/Complexity/ThueMorseReducedAbelianEven.reducedAbelianComplexity_even_difference`
- Truth anchor: `D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd.reducedAbelianComplexity_odd`
- Truth anchor: `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.AlternationParity`
- Truth anchor: `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.alternationParity`
- Truth anchor: `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.reducedAbelianComplexity_even_recurrence_and_signed_difference`
- Dependency: [D5/S1/Words/Complexity/ThueMorseReducedAbelianEven](ThueMorseReducedAbelianEven.md)
