# Distances between fourth tensors of quaternion frames

## Abstract

The four coordinate axes eⱼ = 1, i, j, k form an orthonormal frame in the real Hamilton quaternions. Left multiplication by a unit quaternion q transports the whole frame. Write T(q) for the sum of the four tensors (qeⱼ)⊗⁴, each with 256 real entries. For any two unit quaternions q and r, let s = conjugate(q)r have coordinates s₀, s₁, s₂, s₃. Write P for their sum of fourth powers and m for their largest absolute value. Set t=s₀². The one-view squared Frobenius distance is A = ‖T(q)−T(r)‖². Mount both inputs on the right by u = (1+2i+2j)/3 and add the second squared tensor distance to obtain B = A + ‖T(qu)−T(ru)‖². Write P′ for the sum of fourth powers of the coordinates of conjugate(u)su. The corresponding squared chord distances are h = 2−2m to the nearest of the eight signed axes and k = 2−2|s₀| to the nearest of the two central signs.

**Theorem 1.1 (One view detects the eight signed axes and two views detect the central sign).**

$$\begin{aligned}A&=8(1-P),\quad A=0\iff s\in Q_8,\\&6h\leq A\leq 16h,\\B&=8(2-P-P'),\\&\frac{8}{9}(1-t)(1+35t)\leq B\leq 16(1-t^2)-\frac{16}{3}(1-t)^2,\\&\frac{4}{9}k\leq B\leq 32k,\\B&=0\iff r=\pm q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame.quartic_frame_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality T(q)=T(r) holds exactly when s belongs to Q₈ = {±1, ±i, ±j, ±k}. The two-view distance also satisfies B ≥ (8/9)(1−t)(1+35t), and B=0 exactly when r=q or r=−q.

For two fourth tensor powers, their inner product is the fourth power of the dot product of their generating vectors. In the two quaternion frames, these dot products comprise four signed permutations of the coordinates of s. Thus the tensor inner product is 4P. Each tensor has squared norm 4, giving A=8(1−P). On the unit sphere m lies between 1/2 and 1, and m⁴ ≤ P ≤ m² gives both chord estimates.

The relative spin in the mounted view is conjugate(u)su. Its real coordinate stays fixed. Its imaginary coordinates undergo a rotation whose largest absolute matrix entry is 8/9. For a unit direction, the sum of squared projections onto one original axis and one rotated axis is at most 1+8/9. Bound each imaginary fourth sum by its largest squared coordinate times its energy and apply this projection inequality. The two-view expansion then gives B ≥ 8(2−2t²−(17/9)(1−t)²) = (8/9)(1−t)(1+35t), including the case of zero imaginary part. In each view three times the sum of the imaginary fourth powers is at least the square of their total energy, by Cauchy–Schwarz. The exact expression for B therefore gives B ≤ 16(1−t²)−(16/3)(1−t)² ≤ 16(1−t²). Applying the one-view chord estimate to each view yields B ≤ 32k.

For the positive unit normalizations of 745+144i and 756+65i the one-view Frobenius distance is 13680/32761. The squared distance A is its square. The source derivation is at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7324282167.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame.quartic_frame_law`
