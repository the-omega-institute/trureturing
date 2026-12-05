# The 42-point bound for abstract binary sections

## Abstract

The 42-point bound for abstract binary sections.

**Theorem 1.1 (At least 42 nonfocal points).**

$$\forall \left(V : \operatorname{Type}\right), [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(\operatorname{ZMod}\left(2\right), V\right)] [\operatorname{Fintype}\left(V\right)] \operatorname{finrank}\left(\operatorname{ZMod}\left(2\right), V\right) = 6 \Rightarrow \forall \left(K : \operatorname{Section}\left(V\right)\right), 42 \le\operatorname{card}\left(\operatorname{nonfocal}\left(K\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/Bound42.abstract_section_bound42` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Acknowledgement.* Codex and Filipp Zakharov (2026). *The 41-bound for alpha-points is not sharp: every binary hyperplane section has at least 42 non-focal points*. URL: <https://isitsolved.com/journal/2611.00173/the-41-bound-for-alpha-points-is-not-sharp-every-binary>.

*Commentary.*

Every abstract six-dimensional binary section has at least 42 nonfocal points. A hypothetical equality at 41 forces a beta-flat with nine nonfocal points. The quadratic-refinement and quotient-direction arguments force the trace trade to be empty. In this case each of the 32 exterior points misses at least two radical pairs, so there are at least 64 incidences. At most four wholly nonfocal pairs can each account for at most eight incidences, giving at most 32.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/Bound42.abstract_section_bound42`
- Dependency: [D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FlatShadows](FlatShadows.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SpanningFoci](SpanningFoci.md)
