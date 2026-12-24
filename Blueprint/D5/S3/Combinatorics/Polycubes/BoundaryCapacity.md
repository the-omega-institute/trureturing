# Finite Boundary Capacity for Cooperative Fill Time

## Abstract

The refined cooperative fill-time bound has an exact finite-box attainment criterion at positive even widths.

**Theorem 1.1 (Bounded integral allocation with maximal active designated support).**

$$\begin{aligned}\operatorname{PositiveOn}\left(c, B\right) \land n \le \operatorname{Total}\left(c\right) \Rightarrow \exists a, \operatorname{BoundedBy}\left(a, c\right) \land \\\operatorname{Total}\left(a\right)=n \land \operatorname{SupportCount}\left(a, B\right)=\operatorname{min}\left(\operatorname{card}\left(B\right), n\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.allocate_with_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite index type, nonnegative capacities c, designated subset B with strictly positive capacity on every member, and demand n at most the total capacity, there are integral magnitudes a bounded by c with sum n and exactly min(card(B),n) active indices in B. If n is at most card(B), use n members of B with one unit each. Otherwise assign one to each member of B and allocate the residual demand via the ordered margin theorem. The odd-width sign criterion also uses this allocation with sign-selected capacities.

**Theorem 1.2 (Sufficient capacity for all widths and necessary capacity at even widths).**

$$\begin{aligned}(D \le C \Rightarrow \exists S, \operatorname{Admissible}\left(S, D\right) \land \forall n, \operatorname{FullAfter}\left(S, n\right) \Leftrightarrow T \le n) \land\\(\operatorname{Even}\left(w\right) \land (\exists S, \operatorname{Admissible}\left(S, D\right) \land \operatorname{FullAfter}\left(S, T\right)) \Rightarrow D \le C)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.capacity_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the wall-free rectangular model of CooperativeFillTime with positive width w and block distance D. Initial lit sites are exactly the union of a nonempty set of whole source blocks. Let L and R be the nonnegative target margins along each axis, and let k count axes with both margins positive. The capacity c of an axis is min(L,R) if both are positive, and max(L,R) otherwise. Let C be the sum of these capacities. The refined lower threshold T is wD-min(k,D) floor(w/2). All source sets in the statement fit inside the rectangle and have nearest coarse distance D.

If D is at most k, allocate one unit to D bilateral axes. If D exceeds k, allocate one unit to every bilateral axis, then distribute the remaining D-k units within the residual capacities. The integral distribution uses the ordered margin allocation theorem with two rows: one row has demand D-k, the other exhausts the unused residual column capacity. The source set uses all admissible sign choices of those fixed magnitudes. At every target voxel choose the sign saving at least floor(w/2) on every used bilateral axis. The refined lower bound gives the matching time.

For w=2m with m positive, choose the probe on each bilateral axis at middle coordinate m if the positive side's margin is smaller or equal, and m-1 otherwise. On the other axes choose the outward endpoint. When D exceeds k, attaining the threshold forces some source at distance exactly D and forces the maximal saving m on every bilateral axis. The chosen midpoint forces that source's displacement toward the smaller margin. Summing its coordinate magnitudes gives D at most C. For D at most k the same capacity inequality follows from each bilateral axis having positive capacity.

**Theorem 1.3 (Odd width can attain the bound beyond the capacity sum).**

$$\begin{aligned}\exists L, R, S, \operatorname{Admissible}\left(S, 3\right) \land C=2 \land k=2 \land\\(\forall n, \operatorname{FullAfter}\left(S, n\right) \Leftrightarrow 7 \le n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.odd_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For dimension two and width three, take margins L=(1,1), R=(2,2) and source displacements (2,-1) and (-1,2). The nearest source distance D is three, the capacity C is two, and there are two bilateral axes. At target coordinate (x,y), with each coordinate between zero and two, the two source-block distances are 7-x+y and 7+x-y. Their minimum is 7-|x-y|. Thus the first full target tick is seven, attaining 3D-min(2,D) despite D>C. The odd-width midpoint ties the two directions and does not force a smaller-margin sign.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.allocate_with_support`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.capacity_criterion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BoundaryCapacity.odd_counterexample`
- Dependency: [D5/S3/Combinatorics/Polycubes/CooperativeFillTime](CooperativeFillTime.md)
- Dependency: [D5/S3/Combinatorics/Transportation/OrderedMarginAllocation](../Transportation/OrderedMarginAllocation.md)
