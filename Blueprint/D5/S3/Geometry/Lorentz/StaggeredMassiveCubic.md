# Equal-mass staggered cubic nonresonance

## Abstract

Two equal positive-mass staggered scalar legs and a nonzero massless output have no cubic frequency resonance at strict CFL.

**Theorem 1.1 (Equal-mass staggered scalar phases at strict CFL).**

Lean statement: `D5/S3/Geometry/Lorentz/StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On any finite set of spatial axes choose nonnegative weights and a positive rescaled scalar mass square whose sum with the weights is less than one. Take scalar momenta at p and k minus p and the massless output at k. Require a nonzero half-angle sine in an output coordinate of positive weight.

All three time-step phases lie strictly between zero and pi. Every signed sum avoids every integer multiple of a full turn. The argument represents the three cosines by a Gram matrix with a common nonzero coordinate and an opposite mass coordinate for the middle vector.

The live Gram determinant is positive. A signed resonance would make it vanish through the cosine addition law.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance`
