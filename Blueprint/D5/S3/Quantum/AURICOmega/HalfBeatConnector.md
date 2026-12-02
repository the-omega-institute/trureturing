# Half-beat projective closure and radial reflection

## Abstract

Exact rational projective half-beat connectors and the global meridian reflection.

**Theorem 1.1 (The two connector routes have identical homogeneous endpoint).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.two_half_beat_closure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.two_half_beat_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The products (1+i)(1+j) and (1+j)(1+k) both equal the integer quaternion (1,1,1,1).

**Theorem 1.2 (Exact Gram data of the half-beat diamond).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.half_beat_gram_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.half_beat_gram_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two intermediate numerators have squared norm two and the endpoint has squared norm four. The raw dot data give four normalized squared overlaps one half, and normalized direct endpoint squared overlap one quarter.

**Theorem 1.3 (The homogeneous reflection swaps the two endpoint rays).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_anchors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_anchors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

It sends one to the endpoint, sends the endpoint to four times one, and sends the two half-beat numerators to twice themselves.

**Theorem 1.4 (The square of the reflection is four times the identity).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer quaternion the exact homogeneous reflection applied twice is scalar multiplication by four.

**Theorem 1.5 (Reflection scales every integer dot product by four).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The joint dot product of two reflected quaternions is four times their original dot product. The projective normalized comparison is consequently preserved on nonzero inputs.

**Theorem 1.6 (The homogeneous meridian involution).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write q=(a,b) with imaginary vector b, B=b·b. The map F(q)=(B,ab) satisfies F(F(q))=aBq on all integer inputs. When a and B are nonzero it induces an involution on rays.

**Theorem 1.7 (The direction-dependent squared-norm multiplier).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact squared dot of F(q) with itself is B times the squared dot of q with itself. The normalized meridian reflection consequently multiplies the rational projective norm-square class by the direction's squared norm.

**Theorem 1.8 (The complete radial equality criterion).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.radial_invariant_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.radial_invariant_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integer a,b,c,d, equality ab(c+d)²=cd(a+b)² holds exactly when ad=bc or bd=ac. The polynomial cross difference is (ad−bc)(bd−ac). With positive squared scalar and radial magnitudes, these are equality or reciprocity of the squared radial ratios.

**Theorem 1.9 (Exact cross-meridian squared Gram change).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_change`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_change` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write p=(a,b), q=(c,d), B=b·b, D=d·d and z=b·d. The reflected squared dot minus BD times the original squared dot equals (BD−a²c²)(BD−z²), with all quantities computed as integers. Positive B,D and nonzero states allow the normalized rational comparison.

**Theorem 1.10 (The actual reflection is a state-dependent Omega heap operation).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_heap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_heap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer input q=(a,b), take the pure imaginary part b. The existing integer ternary heap [b,q,1] has representative (b times conjugate(q)) times one, which equals the nonlinear map F(q)=(b·b,ab). Ordinary projective rays admit this interpretation when the two components are nonzero.

**Theorem 1.11 (When the meridian reflection preserves squared overlap).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write H=(b·b)(d·d), A=ac, Z=b·d, L=F(p)·F(q) and K=p·q. Then L²=HK² if and only if H=A² or H=Z², by the polynomial factorization and integer zero-product law. The nonzero direction factors allow the projective overlap comparison.

**Theorem 1.12 (An involution in the existing Omega projective ray relation).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_ray_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_ray_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the scalar and squared imaginary magnitude are nonzero the twice-applied realization differs from q by the nonzero integer scalar aB. The pinned RayEquiv relation therefore proves equality of the two rational rays.

**Theorem 1.13 (Exact equality of normalized projective fidelities).**

Lean statement: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_kappa_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_kappa_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero p,q with nonzero imaginary squared magnitudes, the normalized kappa of the reflected pair is rationally equivalent to that of the original pair if and only if (b·b)(d·d)=(ac)² or (b·b)(d·d)=(b·d)². The proof uses the existing kappa and IntRatio.value_cross_iff, the norm multiplier and cancellation of the nonzero norm denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.half_beat_gram_data`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_change`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_gram_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_heap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_kappa_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_ray_twice`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.meridian_reflect_twice`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.radial_invariant_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_anchors`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.reflect_twice`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HalfBeatConnector.two_half_beat_closure`
