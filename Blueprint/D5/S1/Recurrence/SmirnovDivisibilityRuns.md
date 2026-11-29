# Unbounded Fibonacci–Tribonacci Divisibility Runs

## Abstract

Smirnov's maximal initial Fibonacci–Tribonacci divisibility run tends to infinity as the seed box grows.

**Definition 1.1 (The seed-box maximum).**

$$E\left(B\right)=\operatorname{max}_{s \in C_{B}} L\left(s\right)$$

*Formalization.* `D5/S1/Recurrence/SmirnovDivisibilityRuns.E` (`✓ std3`).

*Citation.* Nicholas Smirnov (2026). *Finite Divisibility Runs Between Generalized Fibonacci and Tribonacci Sequences*. DOI: [10.5281/zenodo.23217284](https://doi.org/10.5281/zenodo.23217284). URL: <https://doi.org/10.5281/zenodo.23217284>.

*Commentary.*

For a positive natural B, the finite set C_B contains each integer quintuple (x,y,a,b,c) with all coordinates between −B and B, with (x,y) different from (0,0) and (a,b,c) different from (0,0,0). There is no primitivity condition on either tuple. At B = 0 the empty maximum is defined as zero.

The denominator recurrence has P(1)=x and P(2)=y, with each subsequent term the sum of the preceding two. The numerator recurrence has Q(1)=a, Q(2)=b and Q(3)=c, with each subsequent term the sum of the preceding three. The Lean recurrences count from index zero, so index i represents paper index i+1.

L(s) is the supremum in the extended natural numbers of the lengths ℓ for which P(n) is nonzero and divides Q(n) in the integers at every index 1 through ℓ. Length zero is allowed. A zero P(n) ends the run. An infinite run would have length ∞. Smirnov's Theorem 1 rules that out for the admissible seeds. The construction below proves its own finiteness.

**Theorem 1.2 (The eventual bound for every length).**

$$\forall r \in \mathbb{N}, \exists B_{0} \in \mathbb{N}, (1 \le B_{0} \land (\forall B \in \mathbb{N}, B_{0} \le B \Rightarrow r \le E\left(B\right)))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SmirnovDivisibilityRuns.result` (`✓ std3`). ∎

*Resolves.* `Problems/smirnov-2026-divisibility-runs` (proved) by `D5/S1/Recurrence/SmirnovDivisibilityRuns.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"smirnov-2026-divisibility-runs","declaration_gid":"D5/S1/Recurrence/SmirnovDivisibilityRuns.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Smirnov (2026). *Finite Divisibility Runs Between Generalized Fibonacci and Tribonacci Sequences*. DOI: [10.5281/zenodo.23217284](https://doi.org/10.5281/zenodo.23217284). URL: <https://doi.org/10.5281/zenodo.23217284>.

*Commentary.*

Section 7 asks whether E(B) tends to infinity. For a target r, let Mᵣ be the product F(1)⋯F(r) of the positive-index Fibonacci numbers, with the empty product equal to one. Choose (1,1,Mᵣ,Mᵣ,Mᵣ), which belongs to every C_B with B ≥ Mᵣ. The denominator is F(n), and the numerator is Mᵣ times the Tribonacci sequence seeded by (1,1,1). Each of the first r denominators divides Mᵣ.

Every term of the unit-seeded Tribonacci sequence is odd. At index n = 3·2^(Mᵣ+1), Lang's dyadic divisibility theorem supplies the divisor 2^(Mᵣ+3) of F(n). If F(n) divided the numerator there, coprimality with the odd factor would force 2^(Mᵣ+3) to divide Mᵣ, which is positive and smaller. Thus the witness has a finite run of length at least r and the same witness gives the bound at every B ≥ Mᵣ.

The threshold proof also gives the real-B interpretation because membership in the integer seed box depends only on the floor of B. A matching growth rate for E(B) and further counting asymptotics remain open here.

## References

- Truth anchor: `D5/S1/Recurrence/SmirnovDivisibilityRuns.E`
- Truth anchor: `D5/S1/Recurrence/SmirnovDivisibilityRuns.result`
- Dependency: [D5/S1/Recurrence/LangFibDyadicIndexDivisibility](LangFibDyadicIndexDivisibility.md)
