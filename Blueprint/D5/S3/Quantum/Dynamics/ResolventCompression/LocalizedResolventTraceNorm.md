# Trace norm of the right-localized resolvent defect

## Abstract

A right-projected trace-class commutator controls the localized resolvent defect.

**Theorem 1.1 (Mixed resolvent factorization and cubic trace-norm bound).**

$$\begin{gathered}\forall H: \operatorname{CompleteComplexHilbertSpace}, K, P, W: \operatorname{BoundedComplexOperator}(H), t: \mathbb{R},\\{}\operatorname{IsPositive}(K) \Rightarrow \operatorname{IsSelfAdjoint}(P) \Rightarrow (PP = P) \Rightarrow (W = PWP) \Rightarrow (0 < t) \Rightarrow\\{}J := (KW - WK)P,\quad \forall hJ: \operatorname{IsTraceClass}(J),\\{}R := (K + tI)^{-1},\quad S := (PKP + tI)^{-1},\quad D := P(R - S)P,\\{}(DW = (SP - PR)JS) \land (\exists hDW \in \operatorname{IsTraceClass}(DW),\; \left\lVert DW \right\rVert_{1} \leq \left\lVert PK(I - P) \right\rVert \left(t^{3}\right)^{-1} \left\lVert J \right\rVert_{1}).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/ResolventCompression/LocalizedResolventTraceNorm.localized_resolvent_trace_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The space is any complete complex Hilbert space, including the zero space. The positivity of K and of its compression PKP makes both shifted operators invertible, with inverse norms at most the reciprocal of the positive shift t. The trace-class premise concerns only the right-projected commutator J. The crossing PK(I − P) is measured in operator norm.

Multiplying out the two resolvent sandwiches of J gives WS − SW and WS − PRW. Subtracting these gives DW. The resolvent equations give SP − PR = SPK(I − P)R. The two-sided trace-ideal inequality then gives membership and the bound, with two factors of S and one factor of R.

This is the abstract operator estimate behind the localized-product part of the divided Cauchy-window argument. With W equal to multiplication by the window-supported function, S restricts to the retained inverse and SP extends that inverse by zero. The factorization supplies the mixed identity in equation (23) and the trace-norm estimate supplies the cubic decay in equation (25) when the model supplies a uniform trace-norm bound for J. The commutator identity in equation (22), the small-shift estimates, and the trace-norm integration are separate steps. [Books #9873, equations (23) and (25)](https://github.com/the-omega-institute/trureturing-books/issues/9873#issuecomment-7612673925).

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/ResolventCompression/LocalizedResolventTraceNorm.localized_resolvent_trace_norm`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](../../Analysis/TraceClass/IdealNorm.md)
