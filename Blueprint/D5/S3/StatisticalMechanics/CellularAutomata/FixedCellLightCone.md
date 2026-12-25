# Finite propagation after a private rewrite

## Abstract

A difference in the first private rewrite reaches neighboring sites only after it enters a public frame.

**Theorem 1.1 (The first tick preserves public agreement and later disagreement follows mixer edges).**

$$\forall I \in \operatorname{Type},\; \forall r \in Perm\left(\operatorname{Control}\right),\; \forall M \in \left(I \to \operatorname{Frame}\right) \to \left(I \to \operatorname{Frame}\right),\; \forall R \in I \to \left(I \to \operatorname{Prop}\right),\; Local\left(M, R\right) \Rightarrow \left(\forall w \in World\left(I\right),\; \forall d \in I \to \operatorname{Control},\; \forall e \in I \to \operatorname{Control},\; \forall c \in I \to \operatorname{Control},\; \left(\forall i \in I,\; Frames\left(Step\left(r, M, d, w\right), i\right) = Frames\left(Step\left(r, M, e, w\right), i\right)\right) \land \left(\forall L \in List\left(I \to \operatorname{Control}\right),\; \forall i \in I,\; Outside\left(i, Cone\left(R, Length\left(L\right), Changed\left(d, e\right)\right)\right) \Rightarrow CellAt\left(Run\left(r, M, L, Step\left(r, M, c, Step\left(r, M, d, w\right)\right)\right), i\right) = CellAt\left(Run\left(r, M, L, Step\left(r, M, c, Step\left(r, M, e, w\right)\right)\right), i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellLightCone.initial_rewrite_light_cone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a site type I, a Frame is a three-bit word, a Control is a six-bit word, and World(I) assigns a cell to each site. A cell holds a past frame, a current frame, and a control. Read R(i,j) as saying that site i may read the current frame of j. Local(M,R) means that at every site i, equality of two frame arrays on all such j forces equality of their mixer outputs at i.

Step is the synchronous world update with phase r and mixer M. Frames(w,i) is the pair of public frames at site i. The two runs start at w and use rewrites d and e on their first tick, respectively. At that tick the public frames agree everywhere because both the field and the force use old state. The next rewrite c is shared. At that tick the full cells agree away from Changed(d,e), the set of sites where d and e differ.

Run applies the remaining shared rewrite list L in order. Cone(R,k,S) expands S k times, each time retaining the current set and adjoining every site that can read a member of the preceding set. Outside(i,S) means i is absent from S, and CellAt(w,i) reads all three slots. For each further update, agreement at a site and on its read neighborhood gives the same local state, field, and rewrite there.

For the separate eight-site cube trace, the mixer reads the three neighbors obtained by toggling one coordinate. From the uniform vacuum, a single pulse 22 at site zero gives public activation masks 00, 00, 01, 17, 7F, FF in hexadecimal at ticks zero through five. The antipodal site seven first has a nonzero current frame at tick five, with value three in this trace.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellLightCone.initial_rewrite_light_cone`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction](FixedCellReconstruction.md)
