# Trace Norm of the Compressed Power Defect

## Abstract

The squared Hilbert-Schmidt crossing bounds the trace norm of the power defect.

**Theorem 1.1 (A binomial bound for compressed powers).**

$$\begin{gathered}\forall H: \operatorname{Type}, [\operatorname{NormedAddCommGroup}(H)], [\operatorname{InnerProductSpace}(\mathbb{C}, H)], [\operatorname{CompleteSpace}(H)],\\{}P: \operatorname{ContinuousLinearMap}(\mathbb{C}, H, H), S: \operatorname{ContinuousLinearMap}(\mathbb{C}, H, H), w: \operatorname{Set}(H), b: \operatorname{HilbertBasis}(w, \mathbb{C}, H),\\{}\operatorname{IsStarProjection}(P) \Rightarrow \operatorname{IsSelfAdjoint}(S) \Rightarrow \left\lVert S \right\rVert \leq 1 \Rightarrow\\{}C := (1 - P)SP,\quad \operatorname{IsHilbertSchmidt}(C) \Rightarrow \forall n: \mathbb{N},\\{}D := PS^{n}P - (PSP)^{n}P,\quad \exists t: \operatorname{IsTraceClass}(D),\\{}\operatorname{traceNorm}(D, t) \leq (\operatorname{choose}(n, 2): \mathbb{R}) \cdot \sum'_{i: w} \left\lVert C(b(i)) \right\rVert^{2}.\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect.compressed_power_defect_traceNorm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B = PSP be the compressed contraction and C = (1 - P)SP be the crossing from the range of P to its orthogonal complement. The final factor P in the compressed power makes the defect vanish at order zero. For positive orders, BP = B implies that this final factor can be dropped.

Let T at order n be the adjoint of C followed on its right by the nth power of S and the projection P. Its next term is T multiplied on the right by B plus the product of the adjoint of C, the nth power of S, and C. The last product has trace norm at most the squared Hilbert-Schmidt norm of C by the trace-ideal product inequality and contractivity. Since T starts at zero, its trace norm grows at most linearly.

The next power defect is the current defect multiplied on the left by B plus T at the current order. The trace-ideal inequality bounds the first term by the current defect's trace norm. Summing the linear bounds for T gives the binomial coefficient.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect.compressed_power_defect_traceNorm_le`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Banach](../../Analysis/TraceClass/Banach.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](../../Analysis/TraceClass/IdealNorm.md)
