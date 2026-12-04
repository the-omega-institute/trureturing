# Two rate resonances control collisions of the four readings

## Abstract

When do the four native readings agree, and what information do the eight masks retain?

Compare the two specified wrong i and j half-turns in the global bit frame of the four-event calibration. Each chart may fit its own duration measure. The readings are the three one-bit marginals and the probability that the first two reported bits differ. The rates a,b,c are positive, both measures have integrable first and second powers, and the first measure has nonzero mean.

**Theorem 1.1 (A coincidence leaves exactly a third-moment difference in the full native masks).**

$$resonantLaw(e, observation(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw.native_resonant_mask_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four readings coincide exactly when the means agree at m, the second moments agree at s, (a+b)s=m, and either a=b or c=a+b. The measured XOR first recovers the mean, the third single-bit reading compares the second moments, and the two remaining singles give the rate alternatives.

Suppose further that the measures are probability measures with integrable third powers. Expanding each of the eight inverse-chart product weights under its own duration integral shows that, at a four-reading coincidence, each signed mask gap has magnitude abc times the absolute third-moment difference. Its sign alternates with the mask parity. Half the sum of the eight absolute differences gives total variation 4abc times the absolute third-moment difference. A probability interpretation of the mask weights requires ax, bx and cx in the unit interval almost surely under both duration measures.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw.native_resonant_mask_law`
- Dependency: [D5/S3/Geometry/UnitQuaternions/WrongTurnParitySeparation](WrongTurnParitySeparation.md)
