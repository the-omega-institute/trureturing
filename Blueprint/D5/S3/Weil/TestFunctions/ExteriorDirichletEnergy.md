# Exterior potential and nonlocal energy

## Abstract

A support-volume constraint gives a uniform lower bound for a radial nonlocal Dirichlet energy.

**Theorem 1.1 (The centered interval removes the most radial mass).**

$$\forall k \in \operatorname{NNReal}\left(\right) \to \operatorname{ENNReal}\left(\right), S \in \operatorname{Set}\left(\operatorname{Real}\left(\right)\right), x \in \operatorname{Real}\left(\right), r \in \operatorname{NNReal}\left(\right),\; \left(\operatorname{Antitone}\left(k\right) \land \left(\operatorname{MeasurableSet}\left(S\right) \land \operatorname{volume}\left(S\right) \le \operatorname{ofReal}\left(2 \cdot (r: \operatorname{Real}\left(\right))\right)\right)\right) \Rightarrow \operatorname{tail}\left(k, r\right) \le \operatorname{lintegral}\left(\operatorname{restrict}\left(\operatorname{volume}\left(\right), \operatorname{complement}\left(S\right)\right), (y: \operatorname{Real}\left(\right) \mapsto \operatorname{radial}\left(k, x, y\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.radial_complement_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an antitone nonnegative extended kernel, a measurable set of length at most 2r has at least the exterior potential of the interval of radius r centered at any fixed observation point. Compare the interval missing from the support with the support lying outside the interval. The former has at least the measure and at least the kernel value of the latter. Add the common exterior region; no divergent integral is subtracted. This is the arbitrary-kernel version of the power-kernel exchange in Di Nezza, Palatucci and Valdinoci, Lemma 6.1, arXiv:1104.4345.

**Theorem 1.2 (Both cross sectors contribute).**

$$\forall k \in \operatorname{NNReal}\left(\right) \to \operatorname{ENNReal}\left(\right), f \in \operatorname{Real}\left(\right) \to \operatorname{Complex}\left(\right), S \in \operatorname{Set}\left(\operatorname{Real}\left(\right)\right),\; \left(\operatorname{Measurable}\left(k\right) \land \left(\operatorname{Measurable}\left(f\right) \land \left(\operatorname{MeasurableSet}\left(S\right) \land \left(\forall x \in \operatorname{Real}\left(\right),\; \left(\neg x \in S\right) \Rightarrow f\left(x\right) = 0\right)\right)\right)\right) \Rightarrow 2 \cdot \operatorname{lintegral}\left(\operatorname{restrict}\left(\operatorname{volume}\left(\right), S\right), (x: \operatorname{Real}\left(\right) \mapsto \operatorname{ofReal}\left(\operatorname{normSq}\left(f\left(x\right)\right)\right) \cdot \operatorname{lintegral}\left(\operatorname{restrict}\left(\operatorname{volume}\left(\right), \operatorname{complement}\left(S\right)\right), (y: \operatorname{Real}\left(\right) \mapsto \operatorname{radial}\left(k, x, y\right))\right))\right) \le \operatorname{energy}\left(k, f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.twice_exterior_le_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a measurable complex source vanishing off S, the full symmetric pair energy dominates twice its squared mass weighted by the actual exterior potential. The S times its complement and complement times S contributions are equal by Tonelli and symmetry. The remaining interactions are nonnegative.

**Theorem 1.3 (A uniform energy floor from support length).**

$$\forall k \in \operatorname{NNReal}\left(\right) \to \operatorname{ENNReal}\left(\right), f \in \operatorname{Real}\left(\right) \to \operatorname{Complex}\left(\right), S \in \operatorname{Set}\left(\operatorname{Real}\left(\right)\right), r \in \operatorname{NNReal}\left(\right),\; \left(\operatorname{Antitone}\left(k\right) \land \left(\operatorname{Measurable}\left(f\right) \land \left(\operatorname{MeasurableSet}\left(S\right) \land \left(\left(\forall x \in \operatorname{Real}\left(\right),\; \left(\neg x \in S\right) \Rightarrow f\left(x\right) = 0\right) \land \operatorname{volume}\left(S\right) \le \operatorname{ofReal}\left(2 \cdot (r: \operatorname{Real}\left(\right))\right)\right)\right)\right)\right) \Rightarrow 2 \cdot \operatorname{tail}\left(k, r\right) \cdot \operatorname{mass}\left(f\right) \le \operatorname{energy}\left(k, f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.radial_energy_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exterior comparison gives the same radial tail floor at each source point. Integrating it in the two-sector bound yields twice the full tail times the squared mass as a lower bound for the full pair energy. All quantities are extended nonnegative integrals, so no square-integrability or finite-energy assumption is hidden. The radius may be zero; zero support measure then forces zero extended mass. A native gamma application uses a positive radius and separately identifies the finite positive-shift energy.

## References

- Truth anchor: `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.radial_complement_lower`
- Truth anchor: `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.radial_energy_lower`
- Truth anchor: `D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.twice_exterior_le_energy`
