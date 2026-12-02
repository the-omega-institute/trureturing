# Line resolution from two native reference squares

## Abstract

Which line separations can two labelled reference probabilities hide at a given accuracy?

Prepare the unit transverse body reference j and write its laboratory coordinates as (c,d). The pure native row (0,0,1,0) reads U=c². The native row (1,1,1,1)/2 reads V=(c+d)²/4. Reversing the reference has no effect. For two unit references let s be the absolute determinant of their two coordinate vectors, the sine of the angle between their unoriented lines. A(s,e) means some pair with separation s differs by at most e in each labelled probability.

**Theorem 1.1 (The complete attainable separation range).**

$$A(s,e) \Leftrightarrow 0\le s\le 1 \land 0\le e \land s^2\le 5e^2$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/NativeReferenceResolution.reference_resolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every pair, the squared determinant is exactly (ΔU)²+4(ΔV)². Expand the products and use both unit norm equations. The identity proves the budget bound, and the dot product identity bounds s by one. At zero coordinate discrepancy only a common unoriented line is possible.

For attainment set k=1/√5 and m=√(1−s²). The doubled-angle coordinates of the two desired unit directions are k(−2m+s,m+2s) and k(−2m−s,m−2s). Each point has squared norm one. A doubled-angle point (x,y) lifts to a unit reference by taking c=√((1+x)/2) and d=y/(2c) when x>−1. At x=−1 take (0,1). Their native probabilities are (1+x)/2 and (1+y)/4. Both coordinate differences between the constructed references equal ks, so they realize the claimed separation.

If each reported probability has closed absolute uncertainty r, two exact pairs can produce the same report exactly when both coordinate differences are at most 2r. Taking the coordinate midpoints then gives a common report. The largest possible sine separation is min(1,2√5 r). Perpendicular reference lines first admit a shared report at r=1/(2√5). The underlying reference calibration is used before the independent balanced-pilot exposures in the book’s mounting experiment. https://github.com/the-omega-institute/trureturing/issues/38474#issuecomment-7352486675

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/NativeReferenceResolution.reference_resolution`
- Dependency: [D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion](SingleAxisPhaseInversion.md)
