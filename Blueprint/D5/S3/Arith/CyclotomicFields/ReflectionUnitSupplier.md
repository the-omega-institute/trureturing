# Reflection-fixed reduction of the integral norm witness

## Abstract

Reflection-fixed reduction of the integral norm witness.

**Theorem 1.1 (An exact relative-norm exponent-one certificate through the reflected unit carrier).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier.norm_iff_reflection_power`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier.norm_iff_reflection_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let U be an additive commutative group, S and R additive endomorphisms, N an integral-valued additive map, and e the chosen golden generator with N(e)=p. Assume p>0, 2h=p+1, R(e)=−e, R²=S^p=id, RS^h=S^(p−h)R, NS=N, NR=−N, and Σ_(i<p) S^i y=N(y)e for every y. There is y with N(y)=1 exactly when there are R-fixed b and y with py=e−Σ_(i<p)Σ_(j<i)S^(j+h)b. The forward proof constructs a reflected norm-one element and telescopes the nested rotation sum. Using this as a number-field unit test requires identifying the integral unit carrier, treating signs and torsion, taking N as the exponent of the chosen base unit in the relative norm, and identifying the operators on the genuine reflection extension.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier.norm_iff_reflection_power`
- Dependency: [D5/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus](OrdinaryGoldenGenus.md)
