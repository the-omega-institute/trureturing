# RH Locates ZeroData on the Critical Line

## Abstract

Every zero in supplied ZeroData lies on the critical line.

**Theorem 1.1 (RH puts every supplied ZeroData zero on the critical line).**

$$\forall hRH: \operatorname{RiemannHypothesis}, \forall Z: \operatorname{ZeroData}, \forall n\in \mathbb{N}, \Re(Z.zero(n)) = \operatorname{criticalAbscissa}$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaBridge/RhLocatesZeroData.zeroData_zero_on_critical_line_of_rh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ZeroData field zero_isNontrivial supplies the nontrivial-zero premise. Through the definitional identification with Zeta23.IsNontrivialZero, the frozen RH_implies_on_line theorem then gives real part one half; unfolding criticalAbscissa closes the displayed equality. Trivial-zero and pole exclusion are already inside that frozen theorem.

The R-F application takes hRH to be the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis. Its conclusion locates each indexed zero, independently of the number of zeros in a given height interval.

## References

- Truth anchor: `D5/S3/Weil/ZetaBridge/RhLocatesZeroData.zeroData_zero_on_critical_line_of_rh`
