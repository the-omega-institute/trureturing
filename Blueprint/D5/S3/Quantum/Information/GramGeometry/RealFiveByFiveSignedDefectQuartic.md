# Pointwise signed Gram defect on a four-plane

## Abstract

A signed fourth-moment slack bounds every pointwise Gram defect on a real four-plane.

**Theorem 1.1 (Quartic bound for the selected Gram determinant).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSignedDefectQuartic.pointwise_defect_quartic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSignedDefectQuartic.pointwise_defect_quartic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and H be real symmetric five-by-five matrices and K a real skew matrix. Assume (xᵀPy)² + (xᵀ(H+K)y)² ≤ (xᵀx)(yᵀy) for every x and y. Take V with VᵀV = I₄ and set R = VVᵀ. Write B(A,C) = tr(RAR)tr(RCR) + 2tr(RARCR). Use L = I − P², S = I − H² − KᵀK, T = HK − KH, M = (PH + HP)/2 and N = (PK − KP)/2. Set c = 2B(M,N) + B(L,T) and δ = B(L,S) − B(M,M) − B(N,N) − |c|. Choose s = 1 for c ≥ 0 and s = −1 otherwise. For every y = Vz, the determinant of (yᵀy)I₂ minus the Gram matrix of Py and (H+sK)y lies between zero and (5/12)δ(yᵀy)². The determinant is zero throughout the plane when δ = 0.

A positive quadrature agrees with the retained-moment twelve-direction average on products of quadratic forms. Its selected-sign defect mean is δ/24. The chosen pair of antipodes carries mass 1/10, so nonnegativity bounds its value by 10 times the mean. An orthogonal frame change preserves R, and quartic homogeneity extends the estimate from unit vectors to every plane vector. The estimate is conditional on the stated cap and frame.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSignedDefectQuartic.pointwise_defect_quartic`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment](RealFiveByFiveRetainedMoment.md)
