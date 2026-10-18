# Native CRT restriction for prime-extension collision subgroups

## Abstract

The Chinese remainder equivalence on actual unit groups restricts the prime-extension comap subgroup to the product of its local subgroup and the new-prime unit group.

All groups here are the actual unit groups of ZMod. The reduction map is the canonical units map from modulus r ell to modulus r. A subgroup K is transported through the Chinese remainder equivalence and its comap is identified with K times the full unit group at ell.

**Definition 1.1 (CRT equivalence on units).**

$$\forall (r:\mathbb{N}), \forall (ell:\mathbb{N}), \forall (h:\operatorname{Coprime}(r, ell)), \operatorname{crtUnits}(h) = \operatorname{trans}(\operatorname{unitsMapEquiv}(\operatorname{chineseRemainder}(h)), \operatorname{prodUnits}())$$

*Formalization.* `D5/S3/ArithUnits/MercaCollisionNative.crtUnits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For coprime r and ell, crtUnits is the multiplicative equivalence obtained from the Chinese remainder ring equivalence followed by the native product-units equivalence.

**Theorem 1.2 (CRT first coordinate is reduction).**

$$\forall (r:\mathbb{N}), \forall (ell:\mathbb{N}), \forall (h:\operatorname{Coprime}(r, ell)), \forall (x:(\mathbb{Z}/r\times ell\mathbb{Z})^{\times}), \operatorname{fst}(\operatorname{crtUnits}(h, x)) = \operatorname{reduceUnits}(r, ell, x)$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/MercaCollisionNative.crtUnits_fst_reduceUnits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first CRT coordinate of a unit is exactly its canonical reduction modulo r.

**Theorem 1.3 (The comap maps to a product subgroup).**

$$\forall (r:\mathbb{N}), \forall (ell:\mathbb{N}), \forall (h:\operatorname{Coprime}(r, ell)), \forall (K:\operatorname{Subgroup}((\mathbb{Z}/r\mathbb{Z})^{\times})), \operatorname{map}(\operatorname{comap}(\operatorname{reduceUnits}(r, ell), K), \operatorname{crtUnits}(h)) = \operatorname{prod}(K, \operatorname{top}((\mathbb{Z}/ell\mathbb{Z})^{\times}))$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_map_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of the actual comap subgroup is K times the top subgroup of the new-prime units.

**Definition 1.4 (Native restricted CRT equivalence).**

$$\forall (r:\mathbb{N}), \forall (ell:\mathbb{N}), \forall (h:\operatorname{Coprime}(r, ell)), \forall (K:\operatorname{Subgroup}((\mathbb{Z}/r\mathbb{Z})^{\times})), \operatorname{crtComapEquivProd}(h, K): \operatorname{MulEquiv}(\operatorname{comap}(\operatorname{reduceUnits}(r, ell), K), K\times (\mathbb{Z}/ell\mathbb{Z})^{\times})$$

*Formalization.* `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_equiv_prod` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The restricted comap subgroup is multiplicatively equivalent to K times the full unit group at ell.

**Theorem 1.5 (Prime-extension comap cardinality).**

$$\forall (r:\mathbb{N}), \forall (ell:\mathbb{N}), \operatorname{Prime}(ell) \Rightarrow \forall (h:\operatorname{Coprime}(r, ell)), \forall (K:\operatorname{Subgroup}((\mathbb{Z}/r\mathbb{Z})^{\times})), \operatorname{card}(\operatorname{comap}(\operatorname{reduceUnits}(r, ell), K)) = \operatorname{card}(K)\times (ell-1)$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When ell is prime, the restricted comap has cardinality equal to the cardinality of K times ell minus one.

## References

- Truth anchor: `D5/S3/ArithUnits/MercaCollisionNative.crtUnits`
- Truth anchor: `D5/S3/ArithUnits/MercaCollisionNative.crtUnits_fst_reduceUnits`
- Truth anchor: `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_card`
- Truth anchor: `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_equiv_prod`
- Truth anchor: `D5/S3/ArithUnits/MercaCollisionNative.crt_comap_map_prod`
- Dependency: [D5/S3/ArithUnits/MercaCosetFiberLift](MercaCosetFiberLift.md)
