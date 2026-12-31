# Protected MatrixMap ququart SIO optimum forty-eight

## Abstract

QuquartProtectedStrictKraus

The universal upper direction and matching lower witness are attached to the actual protected finite MatrixMap channel interface. The Choi convention is exact, and the named witness satisfies identity partial trace and positive semidefinite Choi.

**Theorem 1.1 (Exact protected Choi convention).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_choi_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_choi_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected Kraus map has exactly the same unnormalized Choi matrix as the support-level construction.

**Theorem 1.2 (Protected channel equality is exactly Choi equality).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_eq_iff_choi`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_eq_iff_choi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Protected Choi injectivity transfers every exact factor replacement to equality of actual linear matrix maps.

**Theorem 1.3 (Universal actual protected strict Kraus bound forty-eight).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_sio_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_sio_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite strictly incoherent protected Kraus map admits at most forty-eight strict Kraus factors with exactly the same map.

**Theorem 1.4 (The actual sharp channel is trace preserving).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_tp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_tp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its exact normalized Choi has identity output trace and the protected Kraus trace-preservation theorem applies.

**Theorem 1.5 (The actual protected channel requires at least forty-eight strict factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any actual finite strictly incoherent Kraus representation of the named protected channel has at least forty-eight factors.

**Theorem 1.6 (The actual protected sharp channel has positive semidefinite Choi).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_choi_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_choi_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its Choi equals the actual normalized exact Gram matrix.

**Theorem 1.7 (The actual protected sharp channel has a forty-eight-factor strict representation).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_has48`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_has48` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit family of twenty-four permutation supports with two factors each gives the matching finite representation.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_choi_eq`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_eq_iff_choi`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_sio_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_choi_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_has48`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_tp`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower](QuquartStrictKrausLower.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper](QuquartStrictKrausUpper.md)
