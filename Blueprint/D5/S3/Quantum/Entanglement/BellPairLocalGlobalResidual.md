# An Orthogonal Bell Pair in the Local-Global Residual

## Abstract

Orthogonal Bell pure states have identical complete local marginals.

**Definition 1.1 (Negative-phase Bell coefficients).**

Lean statement: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusCoefficients`

*Formalization.* `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusCoefficients` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The named two-by-two coefficient matrix has entries one and minus one on the diagonal and zero off the diagonal.

**Definition 1.2 (Negative-phase Bell vector).**

Lean statement: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusVector`

*Formalization.* `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Dividing the named coefficient matrix by the square root of two gives the vector represented by 00 minus 11.

**Definition 1.3 (Negative-phase Bell density).**

Lean statement: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusDensity`

*Formalization.* `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The outer product of the negative-phase Bell vector with its adjoint is its named rank-one density matrix.

**Definition 1.4 (Two-qubit local-global residual).**

Lean statement: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.twoQubitLocalGlobalResidual`

*Formalization.* `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.twoQubitLocalGlobalResidual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the two-factor instance of the source definition. It consists of distinct positive trace-one matrices whose two canonical partial traces agree.

**Theorem 1.5 (The orthogonal Bell pair is locally indistinguishable).**

$$(rhoPlus, rhoMinus) \in QLGRes2 \land\\{}\operatorname{rank}\left(rhoPlus\right) = 1 \land \operatorname{rank}\left(rhoMinus\right) = 1 \land\\{}\operatorname{inner}\left(PhiPlus, PhiMinus\right) = 0.$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bell_pair_local_global_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The imported positive-phase witness supplies positivity, trace one, rank one, and both local marginals for the first state.

Direct finite calculations give the same data for the negative-phase state. Their off-diagonal density entries differ, while the inner product of the defining vectors is zero.

**Theorem 1.6 (Complete local data do not determine the global state).**

$$QLGRes2 \neq \emptyset.$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.two_qubit_local_global_residual_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive- and negative-phase Bell densities give an explicit member of the two-qubit local-global residual.

**Theorem 1.7 (Degenerate equal pairs are excluded).**

$$\forall \rho, \neg {(\rho, \rho) \in QLGRes2}.$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.diagonal_pair_not_mem_two_qubit_local_global_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every self-pair is excluded by global distinctness. In particular, this covers the zero pair, identity pair, and every constant self-pair.

## Exact four-block entanglement loss and stability

For a pure input with one measured qubit on each side, write the amplitude matrix V=U+Q as its even and odd outcome blocks. Put a=‖U‖²_F and b=‖Q‖²_F with a+b=1. Use entropies in bits and W(c)=h₂((1+√(1−c²))/2). Dong et al. bound the deficit J=S(VV*)−a S(UU*/a)−b S(QQ*/b)−W(|a−b|)+1 below by zero in Eq. (S7). Terms with zero weights are omitted. For unbiased measurements the two within-parity entropies are one bit on the positive groups. Then J=Δ−W(|a−b|), where Δ is pure input entanglement minus mean conditional entanglement.

Let A and B be Hermitian dilations of U and Q, with zero diagonal blocks and U,U* or Q,Q* off diagonal. Equality J=0 holds exactly when [A,B]=0 and b A²=a B². With M=‖A‖²_∞+‖B‖²_∞, the quantitative bound is J≥3(Tr[(b A²−a B²)²]+(ab/3)‖[A,B]‖²_F)/(10 M ln 2). In the zero-weight cases one matrix vanishes and both conditions and equality follow.

Apply Heinävaara's simultaneous joint spectral representation to the dilations. After rescaling the measure to ν=3μ, the undilated pencil satisfies Tr|sU+tQ|^p=p(p+1)∫|sx+ty|^p dν/6. In particular ∫x² dν=a and ∫y² dν=b. Put r=x²+y² and use the probability dP=r dν with z=x²/r on its support. The mean of z is a. The coordinate moment formulas as p tends to infinity give |x|≤‖A‖_∞ and |y|≤‖B‖_∞ almost everywhere, so r≤M.

For h(u)=−u log₂u and C=sU+tQ, the pencil identity at exponent two gives Tr h(CC*)=∫h((sx+ty)²)dν −5‖C‖²_F/(3 ln 2). Differentiate the exponent identity at two, using integrable powers of order 3/2 to dominate near zero. The matrices U+Q and U−Q have the same singular values by the two local parity conjugations. Pointwise, averaging h((x+y)²) and h((x−y)²) and subtracting h(x²)+h(y²) gives r[G(z)−1] with G(z)=W(|2z−1|)−h₂(z). The affine terms cancel and normalization of the two parity blocks gives J=E_P G(z)−G(a).

W is nondecreasing and convex. Its second derivative on the interior is (atanh u−u)/(u³ ln 2) for u=√(1−c²). The binary negative entropy is 4/ln 2 strongly convex. Consequently J is at least 2 Var_P(z)/ln 2, with zero deficit precisely for z=a almost surely. Comparing the six words of bidegree (2,2) in the fourth trace moment gives ∫x²y² dν=(3/20)(Tr(A²B²)−‖[A,B]‖²_F/6). The pure fourth moments are 3/20 of Tr(A⁴) and Tr(B⁴). Therefore ∫(b x²−a y²)² dν equals 3/20 of the sum of the two matrix terms in the bound. This integral detects exactly the zero variance case. Since it equals E_P[r(z−a)²], r≤M yields the quantitative result.

## An exact loss interval with the same observed branches

Use two qubits for the unmeasured remainder and take Vγ=(√a I⊗I+exp(iγ)√b X⊗Z)/2 for a,b>0. Here X and Z are Pauli matrices and the first factor indexes the measured qubits. The even conditional branches are Φ⁺ and the odd branches are Φ⁻, up to phases. The four outcome probabilities are a/2,b/2,b/2,a/2. The measured pair has fixed state a|Φ⁺⟩⟨Φ⁺|+b|Ψ⁺⟩⟨Ψ⁺| because the two remainder flags are orthogonal. This pair is entangled whenever a differs from b.

The input marginal eigenvalues are (1±2√(ab) cos γ)/4, each twice, by diagonalizing X⊗Z. Each branch contains one bit of entanglement, so Δ=h₂(1/2+√(ab) cos γ). Varying γ from zero to π/2 gives the full interval [W(|a−b|),1]. The lower endpoint holds for all states in this pure four-qubit observation fiber by Eq. (S11). The upper endpoint follows from the dimension-four input marginal and the fixed one-bit branches. The selected marginal together with all classical outcome probabilities and conditional remainder states therefore leaves an exact interval of compatible entanglement losses.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusCoefficients`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusDensity`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bellMinusVector`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.bell_pair_local_global_residual`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.diagonal_pair_not_mem_two_qubit_local_global_residual`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.twoQubitLocalGlobalResidual`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.two_qubit_local_global_residual_nonempty`
- Dependency: [D5/S3/Quantum/Entanglement/LocalMarginalCorrelationBlindSpot](LocalMarginalCorrelationBlindSpot.md)
