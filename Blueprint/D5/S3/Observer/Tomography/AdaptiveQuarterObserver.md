# Identifying a rotation from four adaptive means

## Abstract

Four adaptive quadrature population means determine both coordinates of a relative rotation in an affine sinusoidal response model.

**Definition 1.1 (An adaptive four-mean record).**

Lean statement: `D5/S3/Observer/Tomography/AdaptiveQuarterObserver.Trace`

*Formalization.* `D5/S3/Observer/Tomography/AdaptiveQuarterObserver.Trace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For readings x, y, z, w and proposed rotation (c,s), Trace holds when there exist a common offset o and response components a, b in the ring K satisfying a²+b²>0 and c²+s²=1. The first three means are x=o+a, y=o+b, z=o+ac+bs. If |z−x|≤|z−y| the fourth is w=o+bc−as. Otherwise it is w=o+as−bc.

**Theorem 1.2 (The four means identify both rotation coordinates).**

$$\forall x \in K, y \in K, z \in K, w \in K, c \in K, s \in K, d \in K, t \in K,\; \left(\operatorname{Trace}\left(x, y, z, w, c, s\right) \land \operatorname{Trace}\left(x, y, z, w, d, t\right)\right) \Rightarrow \left(c = d \land s = t\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/AdaptiveQuarterObserver.trace_identifies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a linearly ordered commutative ring with strictly order-compatible ring operations. Suppose two proposed rotations (c,s) and (d,t) fit the same four means x,y,z,w. Each fit may choose its own offset o and components a,b, held fixed across that fit. Each requires a²+b²>0 and unit rotation coordinates. Both use x=o+a, y=o+b, z=o+ac+bs and the adaptive fourth mean o+bc−as if |z−x|≤|z−y|, or o+as−bc otherwise, with the corresponding coordinates substituted in each fit. Then c=d and s=t.

On the first branch put v=y+w−x−z and u=z+w−x−y. The observations give (v²+u²)c=v²−u² and (v²+u²)s=2vu. A nonzero common factor determines both coordinates by cancellation. If the factor vanishes, z=y and w=x. The branch condition forces x=y, and the unchanged nonzero response forces (c,s)=(1,0). On the other branch, interchanging the reference components and the rotation coordinates reduces to the first algebraic identities; the strict branch inequality excludes the zero factor.

The readings are population means for two paths measured by one stationary detector under calibrated quarter-turn controls. In a programmable gate implementation, after sampling an address one may keep the left label fixed and permute the right label (u,v,w) to (u,−w,v), which maps (J,K) to (−K,J). The inverse permutation implements the opposite turn. This requires access to the sampled address before the gate is selected. Within a single fiber the eight right rotors supply only the pure right phases 0 and π. The derivation and exact rational examples are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7294551316.

## References

- Truth anchor: `D5/S3/Observer/Tomography/AdaptiveQuarterObserver.Trace`
- Truth anchor: `D5/S3/Observer/Tomography/AdaptiveQuarterObserver.trace_identifies`
