# Surviving a common unknown rotation

## Abstract

A native address A is one of the eight Hurwitz units (1±i±j±k)/2. Each ordered pair (A,B) gives a fidelity F(v)=Re(Av B̄)² on an imaginary unit pointer v. Every reading uses the same three-dimensional mounting for the two pointers. The sixty-four addresses include zero, three coordinate intensities, and four unoriented cube-diagonal intensities with coefficient entries ±1/2.

**Theorem 1.1 (The sharp comparison for a traceless symmetric matrix).**

$$10 \le K$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_frobenius_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a traceless real symmetric 3×3 matrix H, let E be the sum of the squares of its nine entries. A real K satisfies E≤K m² for every H and every m bounding the absolute values of all its native quadratic readings exactly when K≥10.

The coordinate readings bound each diagonal entry by m. Two of the three diagonal entries have nonnegative product, including when one is zero. Their sum is the negative of the remaining entry, which bounds the sum of all three diagonal squares by 2m². The four diagonal probes supply four signed sums of the off-diagonal entries, each divided by two. Squaring and adding cancels all mixed terms and bounds the sum of the three off-diagonal squares by 4m². Each off-diagonal entry occurs twice in E.

The integer matrix with diagonal (1,−1,0) and only H₁₂=H₂₁=2 off the diagonal gives E=10. Its maximum native reading in absolute value is one and its eigenvalues are √5, −√5, and zero. The repeated-address reading is zero, while an axial address reads one.

**Theorem 1.2 (Exact separation for two unit pointers).**

$$m=\frac{\sqrt{1-p^{2}}}{\sqrt{5}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_common_mount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix unit u and v, let p=u·v, and apply a common proper rotation Q to both. For each mounting measure the largest absolute difference across its sixty-four fidelity readings. Its minimum over Q is attained and equals the displayed m. Parallel and antiparallel pointers have m=0.

The difference of the two projectors has squared Frobenius norm 2(1−p²). The first theorem gives the lower bound. For attainment when u≠±v, normalize u+v and u−v to an orthogonal pair. Map them to an explicit orthonormal pair in the coordinate plane whose symmetric cross term is the integer extremizing matrix divided by √5. Extending both pairs by their cross products gives an orientation-preserving change of frame. In that mounting the projector difference is m times the extremizing matrix. For coordinate pointers a quarter turn can reverse the signed axial difference from +1 to −1.

An unknown common rotation preserves the inner product of the pointers. The derivation with exact rational transport examples is recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7314295524.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_common_mount`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_frobenius_constant`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/TransportTableSigns](../../LinearAlgebra/Matrix/TransportTableSigns.md)
