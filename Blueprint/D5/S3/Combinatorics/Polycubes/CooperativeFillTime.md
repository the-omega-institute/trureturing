# Sharp Cooperative Fill Time in Wall-Free Manhattan Grids

## Abstract

The fine target fill time can improve on its nearest-source block estimate by a sharp amount.

**Theorem 1.1 (Universal wall-free fill-time bounds).**

$$\begin{aligned}(\forall n, \operatorname{FullAfter}\left(n\right) \Rightarrow wD - \operatorname{min}\left(k, D\right)\operatorname{floor}\left(\frac{w}{2}\right) \le n) \land\\(\forall n, \operatorname{FullAfter}\left(n\right) \Rightarrow wD - \operatorname{min}\left(d, D\right)\operatorname{floor}\left(\frac{w}{2}\right) \le n) \land \operatorname{FullAfter}\left(wD\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.actual_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension d, take a wall-free finite rectangular grid of blocks of positive integer width w, with target coarse coordinate zero. Initially the lit sites are exactly the union of a nonempty set S of source blocks contained in the box. The nearest source-block Manhattan distance is D. Each fine step preserves lit sites and lights their face neighbors that lie in the box. Let FullAfter(n) mean that the target block is full at step n.

A move of one coordinate toward a source gives a shortest Manhattan path inside the rectangle. Thus fine dilation is exactly metric reachability. Clamping each target coordinate to the source interval computes the distance to that source block. A source at distance D is within fine distance wD from every target voxel.

At the middle target coordinate floor(w/2) in each axis, a source of coarse distance L saves at most floor(w/2) in each nonzero displacement component. It has at most min(d,L) nonzero components. The resulting lower bound wL-min(d,L) floor(w/2) is nondecreasing in L, so even the more distant sources obey the threshold at L=D. On an axis with positive room on at most one side, choose the outward endpoint of the target, giving zero saving on that axis. Let k count axes with positive room on both sides. The bound holds with d replaced by k.

**Theorem 1.2 (Exact fill time for independently reflected source blocks).**

$$\operatorname{FullAfterReflected}\left(n\right) \Leftrightarrow wA - k\operatorname{floor}\left(\frac{w}{2}\right) \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.reflected_fill_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a nonnegative integer magnitude a along each axis. Include all source-block displacements with these magnitudes and independent signs. Both margins of the target must fit their respective magnitude. Let A be the sum of the magnitudes, and k the number of their nonzero entries.

At fine coordinate t on an active axis, choose the source sign that saves max(t,w-1-t) against the coarse estimate. The signs can be chosen independently, and the smallest saving across all target coordinates is floor(w/2) per active axis. A middle voxel supplies the matching lower bound.

**Theorem 1.3 (Attainment of the universal fill-time bound).**

$$\begin{aligned}\exists S, \operatorname{ContainedSources}\left(S\right) \land \operatorname{Closest}\left(S, D\right) \land\\(\forall n, \operatorname{FullAfter}\left(S, n\right) \Leftrightarrow wD - \operatorname{min}\left(d, D\right)\operatorname{floor}\left(\frac{w}{2}\right) \le n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.actual_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive dimension d and width w, let k be min(d,D). For D>0 use k active axes. Assign D-k+1 to the first and one to each other active axis, with zero on the rest. For D=0 all magnitudes are zero. If both margins fit these magnitudes, independent reflections attain the universal lower threshold at every step count.

With d=2, both magnitudes one and w=2, the four corner sources of the three-by-three block grid fill the central target after two fine ticks while wD equals four. The admitted geometry is a wall-free rectangle, and the attaining construction requires the stated room.

**Theorem 1.4 (Coordinate saving identity).**

$$\operatorname{SourceDist}\left(s, t\right) + \operatorname{SumSaving}\left(s, t\right) = w\operatorname{CoarseDist}\left(s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.source_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For source displacement s and target fine coordinate t at width w, the distance to the source block adds to the sum of coordinate savings to equal w times its coarse Manhattan distance. Each coordinate saving is t on a positive displacement, w-1-t on a negative displacement, and zero for zero displacement. Each saving is bounded by the corresponding coarse-axis estimate, so the natural-number subtraction in the distance is exact.

**Theorem 1.5 (Fullness and source distance in the actual box).**

$$\operatorname{FullAfter}\left(S, n\right) \Leftrightarrow \operatorname{FillBy}\left(S, n, w\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.fullAfter_iff_fillBy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take positive block width w and a finite wall-free rectangle containing the target and every source displacement in S. Initially exactly the entire blocks in S are lit. The target is full after n closed face-neighbor ticks if and only if every target voxel has a source block whose distance from that voxel is at most n. The statement also allows an empty source set. Shortest coordinatewise paths stay in the box, and clamping to source intervals attains the coordinate distance.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.actual_bounds`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.actual_sharp`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.fullAfter_iff_fillBy`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.reflected_fill_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/CooperativeFillTime.source_sum`
