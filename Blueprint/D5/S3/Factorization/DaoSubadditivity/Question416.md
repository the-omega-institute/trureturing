# Generator counts along the full Dao tail

## Abstract

In dimension two, multiplying by the maximal ideal increases the minimum number of generators by one from the full Dao threshold onward.

**Theorem 1.1 (Generator growth at and after the threshold).**

Lean statement: `D5/S3/Factorization/DaoSubadditivity/Question416.spanFinrank_succ_of_daoNumber_le`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/DaoSubadditivity/Question416.spanFinrank_succ_of_daoNumber_le` (`✓ std3`). ∎

*Citation.* Junzo Watanabe (1987). *m-Full Ideals*. DOI: [10.1017/S0027763000000908](https://doi.org/10.1017/S0027763000000908). URL: <https://doi.org/10.1017/S0027763000000908>.

*Commentary.*

Let R be a two-dimensional regular local ring with maximal ideal m and infinite residue field. Let I have radical m, and let n be any natural number at least the full Dao number of I. Then the minimum number of generators of I times m to the power n + 1 is one more than that of I times m to the power n.

The full and m-full tails coincide. Write J for the shift at n. Choose a common general parameter x for J and Jm. For each of these ideals H, multiplication by x embeds R/H into R/Hm with cokernel R/(Hm + (x)). The natural quotient R/Hm onto R/H has kernel H/Hm. Subtracting the finite length of R/H identifies the length of H/Hm with the length of that cokernel. Nakayama's lemma identifies the length of H/Hm with the minimum number of generators of H.

The images of Jm and (Jm)m in R/(x) are nonzero and are consecutive powers of its maximal ideal. Their quotient lengths differ by one. The surjective scalar map from R preserves the submodule lattices, so the lengths over R agree with the lengths over R/(x).

Taking n equal to the full Dao number gives the equality in Question 4.16, whose setting assumes that the weakly full Dao number is at least one. The theorem also applies when the full Dao number is zero, including the step from I to I times m.

## References

- Truth anchor: `D5/S3/Factorization/DaoSubadditivity/Question416.spanFinrank_succ_of_daoNumber_le`
- Dependency: [D5/S3/Factorization/DaoSubadditivity/Question23](Question23.md)
