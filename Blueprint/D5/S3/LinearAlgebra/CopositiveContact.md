# Copositive contact and the order-four SPN theorem

## Abstract

Off-diagonal copositive contact, positive-entry minimization, and the order-four SPN theorem.

All matrices are real with a finite index type. Write q_A(z) for zᵀAz.

**Definition 1.1 (Symmetric coordinate-pair matrix).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.offDiagPair`

*Formalization.* `D5/S3/LinearAlgebra/CopositiveContact.offDiagPair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter J. C. Dickinson; Mirjam Dür; Luuk Gijben; Roland Hildebrand (2013). *Irreducible elements of the copositive cone*. DOI: [10.1016/j.laa.2012.10.014](https://doi.org/10.1016/j.laa.2012.10.014). URL: <https://pure.rug.nl/ws/portalfiles/portal/132912633/Irreducible_elements_of_the_copositive_cone.pdf>.

*Commentary.*

For indices i,j the matrix Fᵢⱼ is eᵢeⱼᵀ + eⱼeᵢᵀ, where eᵢ is a coordinate vector. At distinct indices its two indicated off-diagonal entries are one, as in the direction used in Theorem 2.6. The Lean definition gives the entry two at i = j.

**Theorem 1.2 (Quadratic value under coordinate-pair subtraction).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.quad_sub_offDiagPair`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.quad_sub_offDiagPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real matrix A, real vector x, scalar ε, and pair i,j, the quadratic value for A − εFᵢⱼ is q_A(x) − 2εxᵢxⱼ.

**Theorem 1.3 (Contact from relative irreducibility).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.exists_contact_of_forall_not_cop_sub_offDiagPair`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.exists_contact_of_forall_not_cop_sub_offDiagPair` (`✓ std3`). ∎

*Citation.* Peter J. C. Dickinson; Mirjam Dür; Luuk Gijben; Roland Hildebrand (2013). *Irreducible elements of the copositive cone*. DOI: [10.1016/j.laa.2012.10.014](https://doi.org/10.1016/j.laa.2012.10.014). URL: <https://pure.rug.nl/ws/portalfiles/portal/132912633/Irreducible_elements_of_the_copositive_cone.pdf>.

*Commentary.*

Let A be copositive and i,j distinct. If A − εFᵢⱼ fails copositivity for every ε > 0, there is a nonzero z ≥ 0 with q_A(z) = 0, zᵢ + zⱼ > 0, and (Az)ᵢ = (Az)ⱼ = 0. This is the forward direction of Theorem 2.6 for distinct indices. For perturbations tending to zero, minimize the quadratic form on the nonnegative unit sphere. The Rayleigh inequality gives the active-coordinate equations by applying the copositive zero-gradient lemma to the shifted matrix. A convergent subsequence gives a unit zero with both gradients zero. If both endpoint coordinates vanished, pairing the limiting zero with the active-coordinate equations would contradict its nonnegative gradient.

**Theorem 1.4 (Relative irreducibility and contact are equivalent).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.forall_not_cop_sub_offDiagPair_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.forall_not_cop_sub_offDiagPair_iff` (`✓ std3`). ∎

*Citation.* Peter J. C. Dickinson; Mirjam Dür; Luuk Gijben; Roland Hildebrand (2013). *Irreducible elements of the copositive cone*. DOI: [10.1016/j.laa.2012.10.014](https://doi.org/10.1016/j.laa.2012.10.014). URL: <https://pure.rug.nl/ws/portalfiles/portal/132912633/Irreducible_elements_of_the_copositive_cone.pdf>.

*Commentary.*

For copositive A and distinct i,j, every ε > 0 makes A − εFᵢⱼ fail copositivity exactly when there exists a nonzero z ≥ 0 with q_A(z) = 0, zᵢ + zⱼ > 0, and both (Az)ᵢ and (Az)ⱼ zero. The contact can have one endpoint coordinate zero. In that case a copositive perturbation would have a negative gradient at that endpoint of its nonnegative zero, a contradiction. This is the distinct-index case of Theorem 2.6.

**Theorem 1.5 (A copositive minimum in the positive-entry box).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.exists_irreducible_offDiag_below`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.exists_irreducible_offDiag_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter J. C. Dickinson; Mirjam Dür; Luuk Gijben; Roland Hildebrand (2013). *Irreducible elements of the copositive cone*. DOI: [10.1016/j.laa.2012.10.014](https://doi.org/10.1016/j.laa.2012.10.014). URL: <https://pure.rug.nl/ws/portalfiles/portal/132912633/Irreducible_elements_of_the_copositive_cone.pdf>.

*Commentary.*

For every copositive C there is a copositive B with the same diagonal and the same nonpositive off-diagonal entries as C. Wherever Cᵢⱼ is positive off the diagonal, Bᵢⱼ lies in the closed interval from zero to Cᵢⱼ. For every distinct i,j with Bᵢⱼ > 0, all positive subtractions in direction Fᵢⱼ fail copositivity. Minimize the sum of off-diagonal entries on the closed copositive box. A feasible positive subtraction would also permit a smaller one inside the box, decreasing the sum. The directional irreducibility condition uses Definition 1.1.

**Theorem 1.6 (Copositive Z-matrices are positive semidefinite).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.posSemidef_of_offDiag_nonpos`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.posSemidef_of_offDiag_nonpos` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

If A is copositive and Aᵢⱼ ≤ 0 for all distinct i,j, then A is positive semidefinite. This is the forward direction of Lemma 2.7. Taking coordinatewise absolute values of a real test vector leaves the diagonal terms unchanged and can only decrease the quadratic value. The Lean statement also permits the empty index type.

**Theorem 1.7 (Diananda's order-four theorem).**

Lean statement: `D5/S3/LinearAlgebra/CopositiveContact.spn_of_card_le_four`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CopositiveContact.spn_of_card_le_four` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Every copositive matrix indexed by at most four elements is SPN. First consider the case of a strictly positive diagonal. The box minimum is PSD if all its off-diagonal entries are nonpositive. Otherwise the contact at a remaining positive entry either has large support or has support of size two with a further zero-gradient index. In the two-coordinate case, positive diagonals and the positive pair exclude both endpoints lying in the support. The support criteria give SPN, and entrywise dominance returns SPN for the original matrix. Diagonal regularization and SPN closedness handle a nonnegative diagonal. Shaked-Monderer's Theorem 5.1 restates Diananda's order-four result.

## References

- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.exists_contact_of_forall_not_cop_sub_offDiagPair`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.exists_irreducible_offDiag_below`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.forall_not_cop_sub_offDiagPair_iff`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.offDiagPair`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.posSemidef_of_offDiag_nonpos`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.quad_sub_offDiagPair`
- Truth anchor: `D5/S3/LinearAlgebra/CopositiveContact.spn_of_card_le_four`
- Dependency: [D5/S3/LinearAlgebra/Copositive](Copositive.md)
