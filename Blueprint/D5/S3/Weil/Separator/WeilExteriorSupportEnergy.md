# Exterior support and gamma energy

## Abstract

Support length controls the actual archimedean jump energy, including disconnected supports.

**Theorem 1.1 (A support-volume lower bound).**

$$\forall f \in \operatorname{WeilTestFunction}\left(\right), S \in \operatorname{Set}\left(\operatorname{Real}\left(\right)\right), r \in \operatorname{NNReal}\left(\right),\; \left(\operatorname{MeasurableSet}\left(S\right) \land \left(\left(\forall x \in \operatorname{Real}\left(\right),\; \left(\neg x \in S\right) \Rightarrow f\left(x\right) = 0\right) \land \left(0 < r \land \operatorname{volume}\left(S\right) \le \operatorname{ofReal}\left(2 \cdot (r: \operatorname{Real}\left(\right))\right)\right)\right)\right) \Rightarrow \operatorname{lintegral}\left(\operatorname{restrict}\left(\operatorname{volume}\left(\right), \operatorname{complement}\left(\operatorname{Ioo}\left(-(r: \operatorname{Real}\left(\right)), (r: \operatorname{Real}\left(\right))\right)\right)\right), (y: \operatorname{Real}\left(\right) \mapsto \operatorname{ofReal}\left(\operatorname{archimedeanJumpDensity}\left(\operatorname{abs}\left(y\right)\right)\right))\right) \cdot \operatorname{ofReal}\left(\operatorname{l2Mass}\left(f\right)\right) \le \operatorname{ofReal}\left(\operatorname{archimedeanJumpEnergy}\left(f\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/WeilExteriorSupportEnergy.support_volume_jump_energy_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f be a Weil test function vanishing outside a measurable set S of length at most 2r, where r is positive. The squared mass of f times the full radial gamma tail outside the interval (-r,r) is at most the native archimedean jump energy. The statement uses nonnegative extended integrals; the native mass and jump energy are finite ordinary integrals.

In the symmetric double integral, retain both S times its complement and its complement times S. They contribute equally and together cancel the factor one half that relates the double integral to the positive-shift energy. At each source point, compare S with the interval of radius r centered there. The missing inner region has at least the measure of the extra outer region. An antitone radial kernel is larger on the former, which gives the common tail floor.

This exterior exchange extends the singular power-kernel argument in Di Nezza, Palatucci and Valdinoci, Hitchhiker's guide to the fractional Sobolev spaces, Lemma 6.1 (arXiv:1104.4345), to arbitrary antitone extended kernels. No infinite kernel integral is subtracted. The gamma kernel is assigned infinity at the origin; its product with the zero diagonal increment is zero. The result assumes no statement about zeta zeros. It supplies an energy estimate, while a complete Weil positivity bound also requires the prime and pole terms.

## References

- Truth anchor: `D5/S3/Weil/Separator/WeilExteriorSupportEnergy.support_volume_jump_energy_lower`
- Dependency: [D5/S3/Weil/Separator/WeilSmallSupportCoercive](WeilSmallSupportCoercive.md)
- Dependency: [D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy](../TestFunctions/ExteriorDirichletEnergy.md)
