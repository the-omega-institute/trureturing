# Ateş, Problem 7.3

## Abstract

Conjugate membership on the other right cosets forces all output displacements into the normal core.

**Theorem 1.1 (The distinct-right-coset condition implies (H1)).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3` (`✓ std3`). ∎

*Resolves.* `Problems/ates-2026-coset-preservation-problem-7-3` (proved) by `D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ates-2026-coset-preservation-problem-7-3","declaration_gid":"D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Fırat Ateş (2026). *Relations among coset generators in Zappa–Szép products*. DOI: [10.48550/arXiv.2612.18299](https://doi.org/10.48550/arXiv.2612.18299). URL: <https://arxiv.org/abs/2612.18299v1>.

*Commentary.*

Let H be a subgroup of a group G. The states are the right cosets Ha. Suppose that at each state Ha and input u, the output displacement d = θ(Ha,u)u⁻¹ belongs to b⁻¹Hb for every b with Hb ≠ Ha. Then every displacement belongs to the normal core of H, which is (H1) in Theorem 6.6. At the state H, writing κ(u) = θ(H,u), this gives κ(u) ∈ Hu, the coset-preservation condition in Lemma 4.2(a).

The hypothesis tests all but the conjugate indexed by Ha. If Had = Ha, the right-coset equality gives ada⁻¹ ∈ H. Otherwise b = ad lies in a different right coset, and (ad)d(ad)⁻¹ = ada⁻¹ supplies the missing membership. This gives the full intersection of conjugates. The argument applies to arbitrary subgroups and output maps and uses only the distinct-coset condition of Corollary 6.3.

## References

- Truth anchor: `D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3`
