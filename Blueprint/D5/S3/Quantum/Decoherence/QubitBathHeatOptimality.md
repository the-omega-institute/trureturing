# Heat optimality for a qubit bath

## Abstract

The unitary heat interval and its minimum for a maximally mixed qubit with a qubit bath.

**Theorem 1.1 (Joint output with two prescribed diagonal marginals).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.signed_bias_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.signed_bias_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergey Bravyi (2004). *Requirements for compatibility between local and multipartite quantum states*. DOI: [10.48550/arXiv.quant-ph/0301014](https://doi.org/10.48550/arXiv.quant-ph/0301014). URL: <https://arxiv.org/abs/quant-ph/0301014v2>.

*Commentary.*

For scalar r ≥ 0 and signed biases s,y with |s|+|y| ≤ r, there is a rank-two orthogonal projection P for which (1−r)I₄/4+rP/2 has diagonal system and bath marginals of signed biases s and y, respectively. The even and odd projection blocks give both biases using the same joint state.

**Theorem 1.2 (Exact attainable heat interval).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.unitary_heat_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.unitary_heat_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergey Bravyi (2004). *Requirements for compatibility between local and multipartite quantum states*. DOI: [10.48550/arXiv.quant-ph/0301014](https://doi.org/10.48550/arXiv.quant-ph/0301014). URL: <https://arxiv.org/abs/quant-ph/0301014v2>.

*Commentary.*

The input is I₂/2 tensored with the independent bath state diag((1+r)/2, (1−r)/2). The orbit ranges over all joint unitaries. Imposing energy conservation on those unitaries would restrict the model. Heat is the increase in the expectation of the fixed bath Hamiltonian diag(0, Δ). The input identity, projection orbit and heat calibration are given by `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.supportedInput_eq`, `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.supported_unitary_orbit_iff` and `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.bathHeat_eq_energy_change`.

For r ≥ 0, Δ > 0 and an exact diagonal system target of signed bias s, the attainable heats fill the closed interval from Δ|s|/2 to Δ(r−|s|/2). The interval is empty when |s| > r and collapses when |s| = r. The physical bath bias lies in [0,1]. At Δ=0 every feasible output has zero heat, and target feasibility still requires |s| ≤ r.

Write a, b, c, d for the rank-two projection's diagonal in system-first order. The signed ground biases x and y obey x+y = r(a−d) and x−y = r(b−c), with each diagonal between zero and one. These identities concern populations and allow bath coherence. For r > 0 the converse chooses rank-one even and odd blocks with first-coordinate weights (1+(x+y)/r)/2 and (1+(x−y)/r)/2. The resulting joint outputs have diagonal marginals at both endpoints and every intermediate heat. At r=0 the orbit consists of I₄/4 and the only feasible pair is s=0 and zero heat.

**Definition 1.3 (Matrix of an optimal output).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimumHeatState`

*Formalization.* `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimumHeatState` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In basis order 00, 01, 10, 11, the matrix has diagonal entries (1+r)/4, (1−r)/4+s/2, (1−r)/4+(r−s)/2, (1−r)/4. Its only possible off-diagonal entries are w at (01,10) and its conjugate at (10,01).

**Theorem 1.4 (All outputs at heat Δs/2).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_output_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_output_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* M. Hamed Mohammady, Masoud Mohseni and Yasser Omar (2016). *Minimising the heat dissipation of quantum information erasure*. DOI: [10.1088/1367-2630/18/1/015011](https://doi.org/10.1088/1367-2630/18/1/015011). URL: <https://arxiv.org/abs/1510.02062v2>.

*Commentary.*

For any real r and Δ ≠ 0, an output lies in the input orbit with system marginal of bias s and heat Δs/2 exactly when it has the displayed matrix form and |w|² = s(r−s)/4. The difference from Δs/2 is (Δr/2)((1−a)+d). For r ≠ 0, equality forces the projection to fix 00 and annihilate 11. The odd-sector projection then has rank one and first-coordinate weight s/r. Conversely, each coherence of the prescribed magnitude gives a rank-two projection and hence an implementing joint unitary. At r=0 both sides force s=w=0 and the unique output I₄/4.

For Δ > 0 and the ground-aligned target 0 ≤ s ≤ r ≤ 1, Δs/2 is the attained physical minimum. For an excited-aligned target −r ≤ s < 0 in the physical bias range, exchanging the two system basis vectors takes the ground-aligned optimal family at |s| to the signed target. This unitary preserves the bath marginal and moves the coherence to the even block. The minimum heat is Δ|s|/2.

In Appendix C.4, Theorem C.2 of Mohammady, Mohseni and Omar concerns the errors attained by sequential swaps and entanglement of evolved input eigenvectors. Here the output is the joint mixed state at a continuously specified system bias.

**Theorem 1.5 (Separable and entangled optimal outputs).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_separable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_separable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Asher Peres (1996). *Separability Criterion for Density Matrices*. DOI: [10.1103/PhysRevLett.77.1413](https://doi.org/10.1103/PhysRevLett.77.1413). URL: <https://arxiv.org/abs/quant-ph/9604005v2>.

*Acknowledgement.* Michał Horodecki, Paweł Horodecki and Ryszard Horodecki (1996). *Separability of mixed states: necessary and sufficient conditions*. DOI: [10.1016/S0375-9601(96)00706-2](https://doi.org/10.1016/S0375-9601(96)00706-2). URL: <https://arxiv.org/abs/quant-ph/9605038v2>.

*Acknowledgement.* Frank Verstraete, Koenraad Audenaert and Bart De Moor (2001). *Maximally entangled mixed states of two qubits*. DOI: [10.1103/PhysRevA.64.012316](https://doi.org/10.1103/PhysRevA.64.012316). URL: <https://arxiv.org/abs/quant-ph/0011110v2>.

*Commentary.*

Under the sole premise |w|² = s(r−s)/4, membership in the separable cone is equivalent to positive semidefiniteness after transposing the bath, and to 4s(r−s) ≤ 1−r². The implication from the separable cone uses `D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef` at local dimensions two and two. The transposed 00–11 block gives the determinant bound. Together with the coherence equation, the bound gives |r| ≤ 1 and places s between 0 and r in either order. For the converse, a four-phase average of positive product matrices preserves the middle coherence and the remaining diagonal weights are nonnegative. A zero pivot forces zero coherence, so diagonal products suffice.

For Δ > 0 and ground-aligned 0 ≤ s ≤ r ≤ 1, all optimal outputs at a fixed bias share the same separability status. The endpoints s=0 and s=r give product outputs, and equality in the determinant bound is separable. For a pure bath, r=1, every strict interior target has entangled optimizers. For signed physical bath bias −1 ≤ r ≤ 1, the doubled-spectrum orbit contains entangled states exactly when |r| > 1/√2 by the fixed-spectrum optimization of Verstraete, Audenaert and De Moor. The determinant condition specifies which prescribed biases attain entangled minimum-heat states.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.bathHeat_eq_energy_change`
- Truth anchor: `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.supportedInput_eq`
- Truth anchor: `D5/S3/Quantum/Decoherence/ExactQubitBathErasure.supported_unitary_orbit_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimumHeatState`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_output_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.minimum_heat_separable_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.signed_bias_witness`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.unitary_heat_iff`
- Truth anchor: `D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef`
- Dependency: [D5/S3/Quantum/Decoherence/ExactQubitBathErasure](ExactQubitBathErasure.md)
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](../Entanglement/AbsolutePPT/Bipartite.md)
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose](../Entanglement/AbsolutePPT/SeparablePartialTranspose.md)
- Dependency: [D5/S3/Resource/CompositeCones](../../Resource/CompositeCones.md)
