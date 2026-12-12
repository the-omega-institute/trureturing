# Euclidean amplification under the axial Lorentz boost

## Abstract

The exterior square of the axial Lorentz boost in oriented Weyl coordinates.

**Theorem 1.1 (The induced boost and its curvature norm).**

Lean statement: `D5/S3/Geometry/Lorentz/BivectorBoost.axialBivector_geometry`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/BivectorBoost.axialBivector_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exterior square sends the wedge of two vectors to the wedge of their boosts. In the oriented pair basis, the boost mixes 01 with 31 and 02 with 23. It fixes 03 and 12. The sums and differences in the two coupled planes give a real orthonormal eigenbasis for every rapidity.

The two nonconstant rates are the exponential of rapidity and its reciprocal, each occurring twice. The complexified action has Euclidean operator norm equal to the exponential of absolute rapidity. Pullback of a complex curvature matrix uses this operator on both sides. Applying the Euclidean bound to every column gives the Frobenius bound with twice the absolute rapidity.

The radiation curvature estimate uses this bound to compare bivector components in the adapted and laboratory frames. [Pair creation and crossed scattering](https://github.com/the-omega-institute/trureturing-experiments/blob/67b4694197a610078c144732c80c49f224904ade/experiments/quantum-geometry/radiation-crossed-curvature/README.md)

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/BivectorBoost.axialBivector_geometry`
- Dependency: [D5/S3/Geometry/Lorentz/SL2CLorentzCover4D](SL2CLorentzCover4D.md)
- Dependency: [D5/S3/Geometry/Lorentz/Urbantke](Urbantke.md)
- Dependency: [D5/S3/Geometry/Lorentz/WeylNullScreen](WeylNullScreen.md)
