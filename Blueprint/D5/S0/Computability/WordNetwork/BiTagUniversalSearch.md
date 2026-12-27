# Increasing search with bounded probes

## Abstract

A bounded evaluator expressed as syntax yields a fixed interpreter by executable increasing search.

The probe receives two numbers: the budget and the encoded query. An exhausted probe returns a continuation carrying the next budget and the same query. A successful probe returns a stop indicator followed by its value. The search begins at budget zero.

**Theorem 1.1 (An exact universal search from a correct probe).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalSearch.from_probe_universal`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalSearch.from_probe_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the probe satisfies this specification for every bound and code number, the fixed composition using its iteration computes the original partial numerical result on every query. Each returned value is justified by a bounded evaluation. Conversely any defined value occurs at some bound, and increasing search reaches it. An undefined numerical evaluation gives no returned result.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSearch.from_probe_universal`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalSource](BiTagUniversalSource.md)
