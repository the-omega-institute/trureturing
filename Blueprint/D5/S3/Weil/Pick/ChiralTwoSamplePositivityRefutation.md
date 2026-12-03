# The affine correction must account for the port mass

## Abstract

Two positive samples do not certify a quadratically normalized chiral resolvent.

**Definition 1.1 (A self-adjoint chiral double).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.chiralDouble`

*Formalization.* `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.chiralDouble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar operator T=1 has chiral double D with rows (0,1) and (1,0). Its source port is U=(1,0); the source mass U adjoint U is one.

**Definition 1.2 (The actual matrix resolvent).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.weyl`

*Formalization.* `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.weyl` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Weyl function q(z) is the first diagonal entry of the ordinary inverse of D-zI, equivalently U adjoint (D-zI) inverse U. For every z with positive imaginary part, 1-z squared is nonzero and q(z)=z/(1-z squared). The two real spectral masses at minus one and one are each one-half.

**Definition 1.3 (Quadratic normalization).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.transfer`

*Formalization.* `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real correction b, let F_b(z)=(1+z squared)q(z)+bz. At b=9/10 this equals -z/10+2z/(1-z squared) in the upper half-plane. The raw port masses are positive, while the remaining linear drift is negative.

**Definition 1.4 (Complete Nevanlinna sampling).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.gram`

*Formalization.* `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.gram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a finite ordered family z_j, the full Gram has entry (F_b(z_j)-conjugate(F_b(z_k)))/(z_j-conjugate(z_k)). Positive imaginary parts make every denominator nonzero, including the diagonal entries. Repeated locations are allowed.

**Definition 1.5 (A proposed finite certificate).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.claim`

*Formalization.* `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The assertion quantifies over every positive real b. It proposes that positive semidefiniteness of the complete Gram at i and 2i implies positive semidefiniteness at every finite family in the open upper half-plane.

**Theorem 1.6 (Positive two-point data with a negative three-point direction).**

Lean statement: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take b=9/10. At i,2i,3i, the transfer values are (9i/10,3i/5,3i/10). The complete Gram has rows (9/10,1/2,3/10), (1/2,3/10,9/50), and (3/10,9/50,1/10). The two-point quadratic form is (9/10) times the squared modulus of x+(5/9)y, plus (1/45) times the squared modulus of y. It is positive definite. The three-point quadratic form at (1,-5,5) is -1/10, so the asserted implication is false even though every sampled diagonal is positive.

The obstruction is linear drift after quadratic normalization, with all poles real. It differs from the nonreal mirror-pole obstruction. For a theta lift, the relevant source operator is the full Hilbert adjoint composition in its original metrics; positivity of that composition alone does not supply the affine correction required by a normalized transfer. This finite operator countermodel assumes no Riemann hypothesis and asserts no arithmetic transfer identity or counterexample to it.

## References

- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.chiralDouble`
- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.claim`
- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.gram`
- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.result`
- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.transfer`
- Truth anchor: `D5/S3/Weil/Pick/ChiralTwoSamplePositivityRefutation.weyl`
