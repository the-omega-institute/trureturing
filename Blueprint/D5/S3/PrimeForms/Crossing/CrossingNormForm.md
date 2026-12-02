# An integral shear of the Eisenstein norm

## Abstract

Every integral member of the crossing family has discriminant minus three and represents exactly the integers represented by the Eisenstein norm.

For integers t,p,q, let Qₜ(p,q)=p²−(2t+1)pq+(t²+t+1)q² and let N(x,y)=x²+xy+y². The coordinate change x=p−(t+1)q, y=q is integral in both directions.

**Theorem 1.1 (The shear preserves the value).**

$$\forall t \in \mathit{Integers},\; \forall p \in \mathit{Integers},\; \forall q \in \mathit{Integers},\; \operatorname{Qform}\left(t, p, q\right) = \operatorname{eisNorm}\left(\operatorname{shear}\left(t, p, q\right), q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_eq_eisNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute x=p−(t+1)q in x²+xq+q². The mixed coefficient is −2(t+1)+1=−(2t+1), and the q² coefficient is (t+1)²−(t+1)+1=t²+t+1. The formal proof uses the pinned integer polynomial certificate.

**Theorem 1.2 (The discriminant is always minus three).**

$$\forall t \in \mathit{Integers},\; \operatorname{formDiscriminant}\left(\operatorname{mixedMagnitude}\left(t\right), \operatorname{lastCoefficient}\left(t\right)\right) = -3$$

*Proof.* Machine-checked in Lean as `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_discriminant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For coefficients 1, −(2t+1), t²+t+1 the discriminant is (2t+1)²−4(t²+t+1). The terms depending on t cancel, leaving −3.

**Theorem 1.3 (The same integers have representations).**

$$\forall t \in \mathit{Integers},\; \forall n \in \mathit{Integers},\; \left(\exists p \in \mathit{Integers},\; \exists q \in \mathit{Integers},\; \operatorname{Qform}\left(t, p, q\right) = n\right) \Leftrightarrow \left(\exists x \in \mathit{Integers},\; \exists y \in \mathit{Integers},\; \operatorname{eisNorm}\left(x, y\right) = n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_range_eq_eisNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A witness (p,q) for Qₜ(p,q)=n gives (p−(t+1)q,q) for N=n. Conversely, from N(x,y)=n take p=x+(t+1)y and q=y. Applying the shear returns x and yields the required crossing representation. This gives both witness maps for every integer n. Equivalently, the ranges of the two integer-valued functions on pairs of integers are equal. The mixed Lean check proves this equivalence using the two directions of set membership. This equality supplies the norm-state interpretation of the crossing form. The continued-fraction orbit criterion requires further results.

## References

- Truth anchor: `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_discriminant`
- Truth anchor: `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_eq_eisNorm`
- Truth anchor: `D5/S3/PrimeForms/Crossing/CrossingNormForm.Qform_range_eq_eisNorm`
