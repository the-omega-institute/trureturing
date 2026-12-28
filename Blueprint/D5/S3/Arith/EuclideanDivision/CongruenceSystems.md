# Systems of finitely many congruences

## Abstract

Finitely many congruences for integers: when they have a solution, which congruence class the solutions form, and the one solution below the least common multiple.

The moduli are the entries of a finite list s of natural numbers, and mem(m, s) says that m occurs in s. The product prod(s) and the least common multiple lcm(s) of the empty list are 1. The letter m stands for natural numbers, x and y stand for integers, and congruent(m, y, x) says that m divides the difference of y and x. Congruence modulo zero is equality.

The letter a stands for a family of integers, one for every position of the list. The integer x solves the system, written solves(s, a, x), when for every position i it is congruent to a(i) modulo the entry at i. The family is compatible, written compatible(s, a), when for all positions i and j the integers a(i) and a(j) are congruent modulo the greatest common divisor of the entries at i and j.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Finitely many congruences glue to one).**

$${(\forall s, a, \left(\left(\operatorname{pairwiseCoprime}\left(s\right) \Rightarrow {(\exists x, {(\forall y, \operatorname{solves}\left(s, a, y\right) \Leftrightarrow \operatorname{congruent}\left(\operatorname{prod}\left(s\right), y, x\right))})}\right) \land \left(\operatorname{compatible}\left(s, a\right) \Leftrightarrow {(\exists x, {(\forall y, \operatorname{solves}\left(s, a, y\right) \Leftrightarrow \operatorname{congruent}\left(\operatorname{lcm}\left(s\right), y, x\right))})}\right)\right) \land \left({(\forall m, \operatorname{mem}\left(m, s\right) \Rightarrow m \ne 0)} \Leftrightarrow {(\forall x, {(\exists y, y \ne x \land {(\forall m, \operatorname{mem}\left(m, s\right) \Rightarrow \operatorname{congruent}\left(m, y, x\right))})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/CongruenceSystems.finite_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pairwise coprime moduli every family of residues has a solution, and the solutions are one congruence class modulo the product. In general there is a solution exactly when the residues are compatible, and then the solutions are one congruence class modulo the least common multiple.

The last clause says that without a zero modulus no integer is determined by its residues. If zero is a modulus, a solution is determined, because congruence modulo zero is equality.

This is Omega.Arithmetic.NatList.finite_crt_gluing.

**Theorem 1.2 (Every choice of residues has a solution only for pairwise coprime moduli).**

$${(\forall s, {(\forall a, {(\exists x, \operatorname{solves}\left(s, a, x\right))})} \Leftrightarrow \operatorname{pairwiseCoprime}\left(s\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/CongruenceSystems.every_choice_solvable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the moduli 2 and 4 the residues 0 and 1 have no solution.

This is Omega.Arithmetic.NatList.pairwiseCoprime_iff_all_solvable with the two sides exchanged.

**Theorem 1.3 (One solution below the least common multiple).**

$${(\forall s, a, \left(0 < \operatorname{lcm}\left(s\right) \land \operatorname{compatible}\left(s, a\right)\right) \Rightarrow {(\exists x, \left(\left(0 \le x \land x < \operatorname{lcm}\left(s\right)\right) \land \operatorname{solves}\left(s, a, x\right)\right) \land {(\forall y, \left(\left(0 \le y \land y < \operatorname{lcm}\left(s\right)\right) \land \operatorname{solves}\left(s, a, y\right)\right) \Rightarrow y = x)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/CongruenceSystems.unique_solution_below_lcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least common multiple is positive exactly when no modulus is zero. In the Lean statement x and y are natural numbers, so the two lower bounds are part of their type.

This is Omega.Arithmetic.NatList.crt_unique_below_lcm.

**Theorem 1.4 (One solution below the product).**

$${(\forall s, a, \left(\operatorname{pairwiseCoprime}\left(s\right) \land 0 < \operatorname{prod}\left(s\right)\right) \Rightarrow {(\exists x, \left(\left(0 \le x \land x < \operatorname{prod}\left(s\right)\right) \land \operatorname{solves}\left(s, a, x\right)\right) \land {(\forall y, \left(\left(0 \le y \land y < \operatorname{prod}\left(s\right)\right) \land \operatorname{solves}\left(s, a, y\right)\right) \Rightarrow y = x)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/CongruenceSystems.unique_solution_below_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No condition on the residues is needed. The numbers below the product therefore correspond to the families of residues. In the Lean statement x and y are natural numbers.

This is Omega.Arithmetic.NatList.crt_unique_below_prod.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/CongruenceSystems.every_choice_solvable_iff`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/CongruenceSystems.finite_gluing`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/CongruenceSystems.unique_solution_below_lcm`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/CongruenceSystems.unique_solution_below_product`
