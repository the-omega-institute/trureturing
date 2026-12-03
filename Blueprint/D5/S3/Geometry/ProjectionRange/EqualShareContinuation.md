# How far equal memory shares can separate

## Abstract

Two unit pointers give the same squared projection on a memory line. A common linear isometry U transports both pointers. The pulled-back final memory line makes an angle β in [0,π/2] with the original line, including zero when the two lines coincide. How far apart can the final shares be?

**Theorem 1.1 (Sharp separation under a change of memory line).**

$$D\leq M(\beta),\quad M(\beta)=2cs\quad (s\leq c),\quad M(\beta)=1\quad (c\leq s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/EqualShareContinuation.equal_share_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose orthonormal coordinates in real three-space with the first memory normal along e₀ and the pulled-back normal q=(c,s,0), where c=cos β and s=sin β are nonnegative. The two readings of a unit pointer x are x₀² and (c x₀+s x₁)², the squared norms of the two rank-one orthogonal projections. D is the absolute difference of the final shares of two pointers having the same first share.

The maximum M(β) is sin(2β) up to β=π/4 and is 1 from π/4 through π/2. In particular the initial reading determines the final one for every pointer exactly when the lines coincide.

For s≤c subtract (c²−s²)x₀² from each final share. This cancels in the difference. The resulting quadratic form has eigenvalues s²+cs and s²−cs on the two diagonals of the first coordinate plane and eigenvalue zero in the third direction. Since zero lies between the first two, their spread gives 2cs. The unit diagonals (1,±1,0)/√2 attain the spread with equal initial shares.

For s>c each share lies in [0,1]. Choose q as the first pointer and take the second to be (c,−c²/s,√(s²−c²)/s). It has unit length, has the same initial share c², and is perpendicular to q. The final readings are 1 and 0. At β=π/4 the diagonal pair achieves the same endpoints.

For a common linear isometry U between the two three-dimensional tangent spaces and a unit vector m spanning the final line, its pulled-back unit normal is the adjoint image U* m. The final orthogonal projection satisfies ‖Pₘ Ux‖²=|⟨m,Ux⟩|²=|⟨U* m,x⟩|². The theorem takes the resulting line tilt as input. The original route example and preservation question appear at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7329961579.

## References

- Truth anchor: `D5/S3/Geometry/ProjectionRange/EqualShareContinuation.equal_share_gap`
