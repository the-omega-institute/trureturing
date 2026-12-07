# Subadditivity of Dao numbers

## Abstract

In a commutative Noetherian regular local ring of Krull dimension two with infinite residue field, all three Dao numbers are subadditive on finite nonempty products of maximal-ideal-primary ideals.

**Theorem 1.1 (Radical of a shifted ideal).**

Lean statement: `D5/S3/Factorization/DaoSubadditivity/Question23.radical_mul_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/DaoSubadditivity/Question23.radical_mul_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R be a commutative ring, let m be a prime ideal, and let I have radical m. For every natural number n, the radical of I times m to the power n equals m.

**Definition 1.2 (Dao number).**

Lean statement: `D5/S3/Factorization/DaoSubadditivity/Question23.daoNumber`

*Formalization.* `D5/S3/Factorization/DaoSubadditivity/Question23.daoNumber` (`✓ std3`).

*Citation.* Cleto B. Miranda-Neto, Douglas S. Queiroz, and Rafael H. Trajano (2026). *Dao Numbers of Reductions, Blowup Algebras, and a Conjecture of Hanes*. DOI: [10.48550/arXiv.2612.03737](https://doi.org/10.48550/arXiv.2612.03737). URL: <https://arxiv.org/abs/2612.03737v1>.

*Commentary.*

For a maximal-ideal-primary ideal and a choice of fullness, the Dao number is the least nonnegative exponent from which every shift by a power of the maximal ideal has that fullness.

**Theorem 1.3 (Dao numbers of a finite product).**

$$\forall R \in \operatorname{RegLocalRing},\; (\operatorname{Infinite}(R/\operatorname{maxIdeal}(R)) \land \operatorname{dim}(R) = 2) \longrightarrow \forall T \in Type,\; \forall S \in \operatorname{Finset}(T),\; \forall I \in T \to \operatorname{Ideal}(R),\; \forall r \in \{1,2,3\},\; (S \neq \emptyset \land \left(\forall i \in S,\; \operatorname{rad}(I(i)) = \operatorname{maxIdeal}(R)\right)) \Rightarrow d_{r\operatorname{maxIdeal}(R)}(\prod_{i \in S}I(i)) \le \sum_{i \in S}d_{r\operatorname{maxIdeal}(R)}(I(i))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/DaoSubadditivity/Question23.question23` (`✓ std3`). ∎

*Resolves.* `Problems/miranda-neto-queiroz-trajano-question-2-3` (proved) by `D5/S3/Factorization/DaoSubadditivity/Question23.question23`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"miranda-neto-queiroz-trajano-question-2-3","declaration_gid":"D5/S3/Factorization/DaoSubadditivity/Question23.question23","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cleto B. Miranda-Neto, Douglas S. Queiroz, and Rafael H. Trajano (2026). *Dao Numbers of Reductions, Blowup Algebras, and a Conjecture of Hanes*. DOI: [10.48550/arXiv.2612.03737](https://doi.org/10.48550/arXiv.2612.03737). URL: <https://arxiv.org/abs/2612.03737v1>.

*Commentary.*

Let R be a commutative Noetherian regular local ring of Krull dimension two with maximal ideal m and infinite residue field. The set S is finite and nonempty. Each I(i) is an ideal with radical m. The product also has radical m. The three indices r correspond in order to m-full, full-m, and weakly m-full.

The Dao number of an ideal is the least natural exponent a such that every shift by the kth power of m has the indicated fullness for every k at least a. The three colon conditions on an ideal J are Jm:x = J, J:x = J:m, and Jm:m = J, respectively. In the first two, the condition holds for every lift of a cotangent class on a nonempty basic Zariski open.

In the Rees algebra of m, saturation by the positive-degree ideal stabilizes. Avoiding the finitely many associated primes of the saturated quotient selects a nonempty open of parameters. Artin–Rees gives eventual fullness for every primary input. A general regular parameter has a principal ideal ring as quotient. Principal images give the colon identity for a product of two full primary ideals. Full-m and m-full agree on general regular parameters, and backward induction identifies the weakly m-full tail with the m-full tail.

At any exponent k at least the sum of the individual thresholds, give each factor its threshold exponent and put all the excess on one factor. Each shifted factor is full and has radical m. Repeated product closure shows fullness of the shift of the product at k, giving the bound for the least exponent of the entire tail.

## References

- Truth anchor: `D5/S3/Factorization/DaoSubadditivity/Question23.daoNumber`
- Truth anchor: `D5/S3/Factorization/DaoSubadditivity/Question23.question23`
- Truth anchor: `D5/S3/Factorization/DaoSubadditivity/Question23.radical_mul_pow`
- Dependency: [D5/S3/Factorization/DaoSubadditivity/FullIdeals](FullIdeals.md)
