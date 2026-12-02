# Transport between equivariant orbit readings

## Abstract

Which point on a translation orbit has the same value in a second reading?

Consider coordinates that change by right multiplication whenever a point is translated. Moving the point can preserve its numerical value while changing the coordinate used to read it.

**Theorem 1.1 (Matching the two readings).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reads`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reads` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the group product multiplicatively and denote translation by x·a. Changing from f to g moves x by g(x)⁻¹f(x). Reading the new point by g gives f(x), by target equivariance and cancellation. The source reading can be arbitrary. On the regular action of a two-element group, a constant target reading cannot recover a source value outside its image.

**Theorem 1.2 (Recovering the unique displacement).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_unique`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each a, both g(x·a) = f(x) and x·a = T(f,g)(x) are equivalent to a = g(x)⁻¹f(x). Applying g and cancelling on the left recovers a itself. These two conclusions need only target equivariance. Even a translation operation without a composition law satisfies the criterion whenever it supports such a reading.

**Theorem 1.3 (Composing changes of readings).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_comp`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If translations compose, T(g,h) after T(f,g) equals T(f,h). Both points belong to the same orbit and give the same h-reading. The uniqueness criterion then identifies them. This argument requires equivariance of g and h and permits an arbitrary f.

**Theorem 1.4 (Transporting a translated point).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_equivariant`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_equivariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When f and g are both equivariant, translating by a commutes with changing readings. Translating the starting point conjugates the displacement by a. For ordinary permutations the factor order matters. On the regular action of S₃ the reverse order fails on 648 of the 1,296 tested choices of three labels and a point.

**Theorem 1.5 (The exact endpoint of a round trip).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing from f to g and back returns x·e for any associative translation operation. It returns x precisely when e fixes x. In a unital action the two transports are mutual inverses, and restriction at any prescribed value bijects the two reading fibers. For the trivial group acting by a constant map on two points, translations compose and the constant reading is equivariant. The round trip from the other point ends at the constant image.

In the square-divisible modular carry comparison, shift the two projection coordinates together. After normalizing the common unit increment, both obstruction readings are equivariant. Transport pairs every pair of corresponding fibers before counting. The full Smith-form classification is given in the book’s written proof. [Carry calculation and mod-nine census](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7254370561) [Noncommutative replay](https://github.com/the-omega-institute/trureturing/issues/35879#issuecomment-7254522884) [Displacement and round-trip boundaries](https://github.com/the-omega-institute/trureturing/issues/35879#issuecomment-7254603119)

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_comp`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_equivariant`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reads`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_reverse`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport.transfer_unique`
