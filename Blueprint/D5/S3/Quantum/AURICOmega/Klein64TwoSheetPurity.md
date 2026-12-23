# Purity of the two-sheet quaternion channel

## Abstract

Averaging the 64 native quaternion gates retains the trace of each block. The block traces determine purity and give the exact reachable set at every positive depth.

Each sheet carries the four rational quaternion coordinates in the order 1, i, j, k. The channel and its purity question come from Quantum Geometry, §39.11.3, as specified in formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1452.

**Theorem 1.1 (The uniform gate average on a quaternion matrix block).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.uniform_gate_twirl`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.uniform_gate_twirl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the left and right rotors independently and uniformly among the eight Hurwitz units with real part 1/2. The resulting gate G multiplies a quaternion on the left by the first rotor and on the right by the conjugate of the second. For every rational four-by-four matrix X, the mean of G X Gᵀ is tr(X) I₄/4. In particular, this holds for a nonsymmetric block between the two sheets, because both sheets use the same draw of G.

**Theorem 1.2 (Purity of the averaged state after any positive number of steps).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.two_sheet_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.two_sheet_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each step draws a fresh gate, applies it to both sheets, swaps the sheets and sends each quaternion q to its conjugate times i on the right. Dephasing then multiplies every off-diagonal entry in the full eight-dimensional coordinate basis by the same factor r = 1 − η.

For any rational eight-by-eight input, let a, b, c, d be its four block traces in row order. At depth n ≥ 1 the trace of the squared output is (a² + d² + 2 r²ⁿ b c)/4. Each swap interchanges the two diagonal traces and the two cross traces. Dephasing scales each cross trace by r.

For a symmetric trace-one rational input, let a be the trace of the first diagonal block and c the trace of the upper cross-sheet block. The swap alternates the first-sheet mass between a and 1 − a. The cross-sheet trace after n steps is rⁿ c. From step n = 1 onward the purity of the averaged state is 1/8 + ((a − 1/2)² + (rⁿ c)²)/2.

For a density input and rational dephasing strength 0 ≤ η ≤ 1, the two squares show that finite-step purity equals 1/8 exactly when a = 1/2 and either c = 0 or η = 1. If a = 1/2, c is nonzero and 0 < η < 1, the purity approaches 1/8 while staying above it at every finite step.

**Theorem 1.3 (Exact reachable states after any positive number of steps).**

$$\begin{aligned}&\forall r \in \mathbb{Q}, k \in \mathbb{N}, N \in \operatorname{Mat}_{8}(\mathbb{Q}),\\&(\exists M \in \operatorname{Mat}_{8}(\mathbb{Q}), \operatorname{PSD}(M) \land \operatorname{tr}(M) = 1 \land (\operatorname{step}_{r})^{\circ(k + 1)}(M) = N)\\&\Leftrightarrow (\exists X, Z \in \mathbb{Q}, N = \operatorname{output}(X, Z) \land\\&\quad((r = 0 \land X = 0 \land Z^{2} \le 1) \lor\\&\quad(r \neq 0 \land (\frac{X}{r^{k + 1}})^{2} + Z^{2} \le 1)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.two_sheet_reachability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S(x,z) be the symmetric two-by-two matrix with diagonal entries (1 + z)/2 and (1 − z)/2 and off-diagonal entries x/2. The partial trace over the payload of a rational positive semidefinite trace-one input is S(x,z) with x² + z² ≤ 1. Conversely every rational point of that disk has the input S(x,z) ⊗ I₄/4.

At positive depth n = k + 1, a disk point (x,z) gives the output S(rⁿ x,(−1)ⁿ z) ⊗ I₄/4. Each step multiplies x by r and reverses z. The physical dephasing model takes 0 ≤ r ≤ 1.

An arbitrary rational eight-by-eight target is reachable exactly when it has the form output(X,Z) = S(X,Z) ⊗ I₄/4 and its coordinates satisfy the range condition. For nonzero rational r this is (X/rⁿ)² + Z² ≤ 1. For r = 0 it is X = 0 and Z² ≤ 1. Both cases include their boundaries. See formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1485.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.two_sheet_purity`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.two_sheet_reachability`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity.uniform_gate_twirl`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](HurwitzGateRelation.md)
