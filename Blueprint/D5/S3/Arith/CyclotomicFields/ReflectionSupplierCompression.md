# Weighted rotation annihilation and the two-supplier test

## Abstract

Weighted rotation annihilation and the two-supplier test.

**Theorem 1.1 (The centered transfer kills the weighted rotation operator in characteristic p).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.centered_transfer_kills_weighted`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.centered_transfer_kills_weighted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a field F of prime characteristic p mapped into a commutative characteristic-p ring, let xy=1 and x^p=1. The shifted positive nested rotation sum x^h weighted(x,p), multiplied by x+y−2, is zero. The proof reuses the prime trace polynomial and factors the centered transfer as y(x−1)².

**Theorem 1.2 (The reduced integral operator annihilates the centered transfer ideal).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.reduced_comb_kills_centered`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.reduced_comb_kills_centered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose an additive reduction red of the integral carrier intertwines S with multiplication by x. The original nested operator comb reduces to x^h weighted(x,p)·red(b). In the characteristic-p ring with xy=1 and x^p=1, whenever red(b) lies in the principal image of multiplication by x+y−2, this reduction of comb is zero.

**Theorem 1.3 (Two nondegenerate columns certify the reduced integral supplier under the centered-kernel condition).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_reflection_suppliers`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_reflection_suppliers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the foregoing rotation and reduction hypotheses, suppose the supplier is linear over F and equals the reduction of the original integral comb. Suppose the two linear jet readouts have a common kernel whose reduction lies in the centered transfer ideal. Then the actual reduced integral operator annihilates that kernel. For two columns z,w with nonzero readout determinant, a target lies in the supplier image exactly when it is an F-linear combination of supplier(z),supplier(w). The domain at this step is the characteristic-p reduced module. The arithmetic application must identify the two local readouts, prove the centered-kernel hypothesis, lift its elements to eligible reflection-fixed integral units, and identify the reduced operator with the global Kummer test. A singular selected pair leaves the certificate unresolved.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.centered_transfer_kills_weighted`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.reduced_comb_kills_centered`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression.two_certified_reflection_suppliers`
- Dependency: [D5/S3/Arith/CyclotomicFields/OrdinaryWidthCapitulation](OrdinaryWidthCapitulation.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier](ReflectionUnitSupplier.md)
