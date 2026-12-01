# When a finite principal intersection has z-closure Q

## Abstract

The zero-set criterion for Estaji's Problems 6.2 and 6.3.

**Theorem 1.1 (The generator zero sets must lie in the common zero set).**

$$I_{z} = Q \iff \cup_{i \in Fin(k)} Z(f_{i}) \subseteq K(Q).$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff` (`✓ std3`). ∎

*Resolves.* `Problems/estaji-problems-6-2-6-3` (proved) by `D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"estaji-problems-6-2-6-3","declaration_gid":"D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

Take any topological space X, a z-ideal Q of real-valued continuous functions on X, and a family f indexed by Fin(k) for any natural k. Let I be the intersection of Q with the singleton spans of the generators. Write Z for the zero set of a function, K(Q) for the intersection of the zero sets of all members of Q, and I_z for the functions h such that some g in I has Z(g) contained in Z(h).

A closure witness is divisible by every generator, so every generator zero set lies in the zero set of the function it witnesses. The z-ideal property also puts the witnessed function in Q. Conversely, for a member h of Q vanishing on all generator zero sets, multiply h by the product of the generators. This function belongs to I and has exactly the zero set of h. The empty product is one, and the criterion holds for the empty family.

Problem 6.2 uses the stated prime intersection as Q. The same formula answers Problem 6.3 on spaces without first-countability. This equivalence uses the z-ideal property for Q alone.

## References

- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff`
- Dependency: [D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation](EstajiProblem61Refutation.md)
