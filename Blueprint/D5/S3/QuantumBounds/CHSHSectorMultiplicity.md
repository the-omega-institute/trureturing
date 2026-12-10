# CHSH Sector Multiplicities

## Abstract

The commutator eigenspaces determine the finite-dimensional CHSH multiplicities.

The index types m and n are finite and have decidable equality. The matrices A0 and A1 act on complex columns indexed by m, and B0 and B1 act on columns indexed by n. In the spectral statements the four matrices are Hermitian and square to the identity, except that the commutator sign equivalence assumes these conditions just for A0. The definitions and the local trace formula use no Hermitian or involution hypotheses. Write d(c) and m(s) for the complex dimensions of the C and S eigenspaces. The real spectrum consists of real numbers whose complex scalar shift of the matrix is singular. Empty index types are allowed.

**Definition 1.1 (The four-term CHSH matrix).**

$$S=\operatorname{kron}(A_{0},B_{0})+\operatorname{kron}(A_{0},B_{1})+\operatorname{kron}(A_{1},B_{0})-\operatorname{kron}(A_{1},B_{1})$$

*Formalization.* `D5/S3/QuantumBounds/CHSHSectorMultiplicity.chsh` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here kron is the Kronecker product.

**Definition 1.2 (The commutator term).**

$$C=-\operatorname{kron}(A_{0}A_{1}-A_{1}A_{0},B_{0}B_{1}-B_{1}B_{0})$$

*Formalization.* `D5/S3/QuantumBounds/CHSHSectorMultiplicity.area` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Landau's identity gives the CHSH square as four times the identity plus C.

**Definition 1.3 (The complex matrix eigenspace).**

$$E_{M}(x)=\ker (M-xI)$$

*Formalization.* `D5/S3/QuantumBounds/CHSHSectorMultiplicity.sector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any finite complex square matrix M and complex x, the columns in this submodule satisfy Mv = xv.

**Definition 1.4 (Opposite CHSH eigenspaces).**

$$s^{2}\neq4\Rightarrow E_{S}(s)\sim E_{S}(-s)$$

*Formalization.* `D5/S3/QuantumBounds/CHSHSectorMultiplicity.chshSignEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For complex s with s squared different from four, multiplication by the lifted left commutator is a complex linear equivalence. Its inverse multiplies by the lifted right commutator scaled by minus the inverse of s squared minus four.

**Definition 1.5 (Opposite commutator eigenspaces).**

$$E_{C}(c)\sim E_{C}(-c)$$

*Formalization.* `D5/S3/QuantumBounds/CHSHSectorMultiplicity.areaSignEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every complex c, the first left observable tensored with the identity is an involution that interchanges the two eigenspaces.

**Theorem 1.6 (The lower endpoint is the CHSH kernel).**

$$E_{C}(-4)=\ker S$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.lowerEndpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Hermitian square vanishes on precisely the kernel of S.

**Theorem 1.7 (The two roots fill a sector).**

$$r\neq0\Rightarrow \operatorname{d}(r^{2}-4)=\operatorname{m}(r)+\operatorname{m}(-r)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.sectorDimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonzero complex r, the two projectors using S divided by r split the sector into eigenspaces at r and minus r.

**Theorem 1.8 (Nonzero area splits evenly).**

$$r\neq0\land r^{2}\neq4\Rightarrow \operatorname{d}(r^{2}-4)=2\operatorname{m}(r)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.balancedSectorDimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For such complex roots, the sign equivalence gives the same dimension for the two summands.

**Theorem 1.9 (The commutator spectrum lies between minus four and four).**

$$c\in \operatorname{spec}_{\mathbb{R}}(C)\Rightarrow -4\leq c\leq4$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.areaSpectrumBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square law gives the lower bound for a real spectral value c. Apply it to minus c to obtain the upper bound.

**Theorem 1.10 (The two real roots occur with equal multiplicity).**

$$r=\sqrt{4+c}\quad\pm r\in \operatorname{spec}_{\mathbb{R}}(S)\quad\operatorname{m}(r)=\operatorname{m}(-r)\quad\operatorname{d}(c)=2\operatorname{m}(r)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.rootsOfArea` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume c is in the real spectrum of C, is greater than minus four, and is different from zero. The positive dimension of the commutator eigenspace ensures that both CHSH roots occur.

**Theorem 1.11 (The CHSH trace gives the zero-sector sign excess).**

$$\Re \operatorname{tr}(S)=2(\operatorname{m}(2)-\operatorname{m}(-2))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.zeroSectorTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count the Hermitian eigenvalues with their eigenspace dimensions. Opposite eigenvalues distinct from plus and minus two cancel, and zero contributes zero. The complementary sum of the two multiplicities is d(0).

**Theorem 1.12 (The trace uses only the four local traces).**

$$\operatorname{tr}(S)=\operatorname{tr}(A_{0})(\operatorname{tr}(B_{0})+\operatorname{tr}(B_{1}))+\operatorname{tr}(A_{1})(\operatorname{tr}(B_{0})-\operatorname{tr}(B_{1}))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.traceLocal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace is linear and the trace of a Kronecker product is the product of the traces.

**Theorem 1.13 (The two-point area hypothesis fixes every multiplicity).**

$$\operatorname{spec}_{\mathbb{R}}(C)\subseteq\{N,-N\}\quad s=0\Rightarrow 2\operatorname{m}(s)=D\quad s\neq0\Rightarrow 4\operatorname{m}(s)=D$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHSectorMultiplicity.twoPointMultiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume N is real and positive and the real root s satisfies s squared equal to four plus N or four minus N. D is the cardinality of the joint index type. If D is positive these dimensions ensure occurrence. At N equal to four, the zero root has multiplicity D divided by two.

## References

- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.area`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.areaSignEquiv`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.areaSpectrumBounds`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.balancedSectorDimension`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.chsh`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.chshSignEquiv`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.lowerEndpoint`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.rootsOfArea`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.sector`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.sectorDimension`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.traceLocal`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.twoPointMultiplicity`
- Truth anchor: `D5/S3/QuantumBounds/CHSHSectorMultiplicity.zeroSectorTrace`
- Dependency: [D5/S3/QuantumBounds/LandauIdentity](LandauIdentity.md)
