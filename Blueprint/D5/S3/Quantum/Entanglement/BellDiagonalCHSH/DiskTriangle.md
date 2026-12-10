# Area of a triangle clipped by a disk

## Abstract

Area of a triangle clipped by a disk.

**Theorem 1.1 (Area from interval sections).**

$$a\le b,Continuous(f),(\forall x\in Icc(a,b),f(x)\ge0)\implies V(G(a,b,f))=ofReal(integral(a,b,f))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_underGraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fubini integrates the Lebesgue length of each vertical interval. The height is continuous on ℝ and nonnegative on the closed base interval Icc(a,b). The measure V uses extended nonnegative reals, and ofReal is the map ENNReal.ofReal from the real interval integral.

**Theorem 1.2 (Area of the triangle).**

$$a\le b,s\ge0\implies V(T(a,b,s))=s(b-a)^2/2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrating the linear height gives half the product of its base and its height.

**Theorem 1.3 (The circular primitive).**

$$0\le a\le b\le R\implies integral(a,b,arc)=J(b)-J(a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.integral_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Differentiate the square-root and arcsine terms inside the radius interval. Continuity at the endpoints permits the closed-interval integral.

**Theorem 1.4 (Disk intersection area).**

$$0\le a<R,a<b,0<s,R^2<b^2+(s(b-a))^2\implies area=s(k-a)^2/2+J(min(b,R))-J(k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle_inter_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here T is the triangle with slope s, k is the abscissa of the line and circle crossing, and J is the circular primitive. When the radius lies between the two support endpoints, the section height follows the sloped side until the unique crossing and then follows the circular arc.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.integral_arc`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle_inter_disk`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_underGraph`
