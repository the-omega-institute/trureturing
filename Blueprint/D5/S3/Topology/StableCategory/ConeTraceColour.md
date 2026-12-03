# Relative colouring across two cones

## Abstract

Relative colouring across two cones

**Theorem 1.1 (Peeling a colour into its receiving cone).**

Lean statement: `D5/S3/Topology/StableCategory/ConeTraceColour.categorical_colour_of_cone_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ConeTraceColour.categorical_colour_of_cone_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Keep faces in the receiving cone fixed. Raise each remaining face to the departing cone's apex and then restrict it to the shared vertices together with that apex. The resulting order fence permits each colour to use its own receiving cone and fixes its prescribed simplex trace. In the Library application to two squares sharing a ridge, the cycle containing the entering facet determines which two-cycle pair to cut off. The resulting three-facet interface has few enough prescribed vertices for the two receiving cones to accommodate every seed.

**Theorem 1.2 (A missing monochromatic trace obstructs a fixed peel).**

Lean statement: `D5/S3/Topology/StableCategory/ConeTraceColour.no_fixed_receiving_map_of_missing_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ConeTraceColour.no_fixed_receiving_map_of_missing_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

All singleton faces of the missing trace are fixed. Monotonicity forces the endpoint of the trace to contain their union. The Library exhibits this obstruction in a triangulated PL four-ball with a single dual block of rank six.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/ConeTraceColour.categorical_colour_of_cone_trace`
- Truth anchor: `D5/S3/Topology/StableCategory/ConeTraceColour.no_fixed_receiving_map_of_missing_trace`
- Dependency: [D5/S3/Topology/StableCategory/RootedColourCover](RootedColourCover.md)
