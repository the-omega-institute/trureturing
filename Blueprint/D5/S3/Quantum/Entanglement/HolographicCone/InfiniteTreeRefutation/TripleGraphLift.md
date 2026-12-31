# TripleGraphLift

## Abstract

The exact finite weighted graph realization of three-leaf splitting.

Given a unique distinguished boundary vertex of positive singleton entropy w, retain all old weights, erase only its boundary label, and attach three new boundary vertices to it with edge weight w. The first color block retains the other boundary colors, and the three final colors label the three new leaves; the third leaf is the new unique distinguished vertex.

Every feasible new cut restricts to an old cut and the prescribed subset of the three leaves. If k new leaves lie in the boundary coalition, conditioning on whether the old distinguished vertex is in the cut gives exactly min(S(A) + k w, S(A union {p}) + (3 minus k) w). Both conditional minima are attained by extending old minimizing cuts. The proof compares every feasible cut with these two witnesses, without enumerating graph sizes.

Purity and subadditivity bound the difference between the two old entropies by w. For k equal to zero or three, the minimum is the corresponding old entropy; for k equal to one or two, it is the majority old entropy plus w. Identifying all three new colors recovers every old entropy coordinate. The last singleton has entropy w, and its unique vertex has exactly one positive incident edge, also of weight w.

## References

- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Coarsening](Coarsening.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/ColorProfiles](ColorProfiles.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CutTheory](../TreeRefutation/CutTheory.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/GraphModel](../TreeRefutation/GraphModel.md)
