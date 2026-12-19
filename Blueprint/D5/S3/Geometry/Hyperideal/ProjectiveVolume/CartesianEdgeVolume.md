# Volume density in Cartesian Fermi coordinates

## Abstract

Cartesian Fermi edge coordinates have unit volume density.

Wenlin Zhang supplied the original Cartesian calculation in pull request #42943. The hyperboloid chart sends (z,x,y) to (a cosh z,a sinh z,x,y), where a=√(1+x²+y²).

For a Klein point (s,u,v) with s²+u²+v²<1, its positive unit lift is (T,Ts,Tu,Tv), where T=1/√(1−s²−u²−v²). The inverse in Cartesian coordinates is x=Tu, y=Tv and z=arsinh(Ts/a). The chart orientation fixes the sign of z through S=a sinh z, and the formula includes the axis.

For the Lorentz tangent Gram matrix, differentiating the chart gives zero axial-normal pairings. The axial squared length is a² and the normal block has determinant 1/a². Their product is one.

**Theorem 1.1 (The actual Klein Jacobian cancels the projective volume density).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_jacobian_density`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_jacobian_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Gabai, G. Robert Meyerhoff, and Peter Milley (2001). *Volumes of tubes in hyperbolic 3-manifolds*. DOI: [10.4310/jdg/1090348088](https://doi.org/10.4310/jdg/1090348088). URL: <https://doi.org/10.4310/jdg/1090348088>.

*Commentary.*

The map divides the axial and two normal components by the time component. The actual Fréchet derivative in that ordering has signed determinant T⁻⁴. The future unit equation gives 1−|u|²=T⁻² at the Klein image u, so multiplication by the standard Klein volume weight gives pointwise density one. The axial derivative is 1/cosh²(z), and the two normal derivatives in the axial row vanish. This multiplies the determinant of the quotient-rule normal block.

Direct calculation gives Lorentz pairing a sinh(z−b) with the polar normal (sinh b,cosh b,0,0). The pairing vanishes on the entire slice z=b, and its sign determines the side. Normal rotations preserve x²+y², so they fix a, time and the axial component. Integrating this local density over a glued edge star requires actual seams, measurable guarded domains and a change-of-variables argument.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_jacobian_density`
