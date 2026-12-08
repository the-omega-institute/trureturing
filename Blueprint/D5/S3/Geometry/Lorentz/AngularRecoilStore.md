# Joint angular and energy recoil of a rotor

## Abstract

An axial charge transfer changes the quadratic rotor energy supplied by a store.

**Theorem 1.1 (Matching final rotor and store labels).**

Lean statement: `D5/S3/Geometry/Lorentz/AngularRecoilStore.matching_recoil_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/AngularRecoilStore.matching_recoil_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each path, subtract the emitted charge from the incoming rotor charge. Add the incoming rotor energy and subtract the outgoing rotor energy from the store. Equality of the two final pairs is equivalent to two equations. The difference of the initial rotor charges equals the difference of the emitted charges. The increase of the second initial store label over the first equals that charge difference times the sum of the initial rotor charges.

For equal initial store labels and outgoing charges one and minus one, the matching inputs have rotor charges one and minus one. Different initial store labels can also put the two inputs in the same total-energy eigenspace. The experiment applies this criterion when tracing over both registers. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1958

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/AngularRecoilStore.matching_recoil_iff`
