# Trace Norm of the Compressed Power Defect

## Abstract

The squared Hilbert-Schmidt crossing bounds the trace norm of the power defect.

**Theorem 1.1 (A binomial bound for compressed powers).**

$$\begin{gathered}\forall H: \operatorname{Type}, [\operatorname{NormedAddCommGroup}(H)], [\operatorname{InnerProductSpace}(\mathbb{C}, H)], [\operatorname{CompleteSpace}(H)],\\{}P: \operatorname{ContinuousLinearMap}(\mathbb{C}, H, H), S: \operatorname{ContinuousLinearMap}(\mathbb{C}, H, H), w: \operatorname{Set}(H), b: \operatorname{HilbertBasis}(w, \mathbb{C}, H),\\{}\operatorname{IsStarProjection}(P) \Rightarrow \operatorname{IsSelfAdjoint}(S) \Rightarrow \left\lVert S \right\rVert \leq 1 \Rightarrow\\{}C := (1 - P)SP,\quad \operatorname{IsHilbertSchmidt}(C) \Rightarrow \forall n: \mathbb{N},\\{}D := PS^{n}P - (PSP)^{n}P,\quad \exists t: \operatorname{IsTraceClass}(D),\\{}\operatorname{traceNorm}(D, t) \leq (\operatorname{choose}(n, 2): \mathbb{R}) \cdot \sum'_{i: w} \left\lVert C(b(i)) \right\rVert^{2}.\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect.compressed_power_defect_traceNorm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B = PSP and C = (1 - P)SP. The orthogonal projection P is idempotent, self-adjoint, and has norm at most one. Its idempotence makes P the identity on the corner at order zero and gives BP = B, so the last P in the compressed power can be dropped at positive orders. The projection 1 - P is onto the orthogonal complement. Because P and S are self-adjoint, the return crossing PS(1 - P) equals the adjoint of C.

Without self-adjointness of S the bound can fail even on a two-dimensional complex space. Take P = diag(1, 0) and let S have rows (0, 1) and (e, 0) with 0 < e < 1. Then S has norm one, B = 0, and the order-two defect is eP. Its trace norm is e, while the squared Hilbert-Schmidt norm of C is e². This matrix calculation is uncompiled.

Let T at order n be the adjoint of C followed on its right by the nth power of S and the projection P. Its next term is T multiplied on the right by B plus the product of the adjoint of C, the nth power of S, and C. Contractivity of S keeps every power of S and the compression B at norm at most one. The Hilbert-Schmidt hypothesis makes the basis square sum for C finite and gives its adjoint the same Hilbert-Schmidt norm. The product of the adjoint of C with the power of S is Hilbert-Schmidt with norm at most that of C. Multiplying by C therefore gives a trace-class term with trace norm at most the squared Hilbert-Schmidt norm of C. Since T starts at zero, its trace norm grows at most linearly.

The next power defect is the current defect multiplied on the left by B plus T at the current order. Multiplication by B on either side preserves trace class and does not increase the trace norm. Summing the linear bounds for T gives the binomial coefficient.

The proof uses the adjoint and trace-ideal results for complete complex inner-product spaces, with the crossing measured by a Hilbert-basis sum. These results apply in arbitrary dimension, so the bound also controls the error at a fixed power when the ambient space is infinite-dimensional.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect.compressed_power_defect_traceNorm_le`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Banach](../../Analysis/TraceClass/Banach.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](../../Analysis/TraceClass/IdealNorm.md)
