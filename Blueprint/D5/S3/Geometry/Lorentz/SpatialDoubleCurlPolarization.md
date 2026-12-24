# Spatial double curl and transverse traceless polarization

## Abstract

Spatial double curl classifies the transverse traceless response.

**Theorem 1.1 (The response depends on trace-free transverse compression).**

Lean statement: `D5/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization.spatial_double_curl_polarization`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization.spatial_double_curl_polarization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real three-component spatial wave covector and a real spatial matrix. Applying the cross-product matrix on both indices yields the complement of the transposed transverse compression in the transverse plane. The denominator-free identity also holds at zero wave number.

At nonzero wave number the existing normalized transverse traceless projector reads that response as the transverse traceless part of the transposed input multiplied by minus the squared wave number. For a symmetric input the transpose has no effect.

This readout is zero exactly when the transverse compression is a scalar multiple of the transverse projector. The nonzero wave number is needed to normalize the direction and cancel the readout scale. The statement is algebraic and applies to flat spatial derivative symbols.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization.spatial_double_curl_polarization`
- Dependency: [D5/S3/Geometry/Lorentz/GRLinearizedWavesQuadrupole4D](GRLinearizedWavesQuadrupole4D.md)
