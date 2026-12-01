# Distances between fourth tensors of quaternion frames

## Abstract

The four coordinate axes eⱼ = 1, i, j, k form an orthonormal frame in the real Hamilton quaternions. Left multiplication by a unit quaternion q transports the whole frame. Write T(q) for the sum of the four tensors (qeⱼ)⊗⁴, each with 256 real entries. For any two unit quaternions q and r, let s = conjugate(q)r have coordinates s₀, s₁, s₂, s₃. Write P for their sum of fourth powers and m for their largest absolute value. The one-view squared Frobenius distance is A = ‖T(q)−T(r)‖². Mount both inputs on the right by u = (1+2i+2j)/3 and add the second squared tensor distance to obtain B = A + ‖T(qu)−T(ru)‖². The corresponding squared chord distances are h = 2−2m to the nearest of the eight signed axes and k = 2−2|s₀| to the nearest of the two central signs.

**Theorem 1.1 (One view detects the eight signed axes and two views detect the central sign).**

$$\begin{aligned}A&=8(1-P),\quad A=0\iff s\in Q_8,\\&6h\leq A\leq 16h,\\&\frac{8}{9}(1-s_0^2)\leq B,\quad \frac{4}{9}k\leq B\leq 32k,\\B&=0\iff r=\pm q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame.quartic_frame_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality T(q)=T(r) holds exactly when s belongs to Q₈ = {±1, ±i, ±j, ±k}. The two-view distance also satisfies B ≥ (8/9)(1−s₀²), and B=0 exactly when r=q or r=−q.

For two fourth tensor powers, their inner product is the fourth power of the dot product of their generating vectors. In the two quaternion frames, these dot products comprise four signed permutations of the coordinates of s. Thus the tensor inner product is 4P. Each tensor has squared norm 4, giving A=8(1−P). On the unit sphere m lies between 1/2 and 1, and m⁴ ≤ P ≤ m² gives both chord estimates.

The relative spin in the mounted view is conjugate(u)su. Its real coordinate stays fixed. Its imaginary coordinates undergo a rotation whose largest absolute matrix entry is 8/9. For a unit direction, the sum of squared projections onto one original axis and one rotated axis is at most 1+8/9. Bound each imaginary fourth sum by its largest squared coordinate times its energy and apply this projection inequality. This gives the lower bound in terms of 1−s₀² even when the imaginary part vanishes. Applying the upper one-view estimate to each view gives the two-view upper bound.

For the positive unit normalizations of 745+144i and 756+65i the one-view Frobenius distance is 13680/32761. The squared distance A is its square. The source derivation is at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7324282167.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame.quartic_frame_law`
