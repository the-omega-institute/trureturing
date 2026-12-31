# Sharp qutrit IO and SIO optima in protected MatrixMap

## Abstract

QutritProtectedKraus

This adapter connects the actual qutrit Kraus support, transfer, universal upper and explicit sharp witnesses to the protected finite MatrixMap interface. The protected unnormalized output-first Choi convention agrees entry by entry with the native witness Choi definition. Hence the universal exact compression conclusions are equality of the actual protected linear channel maps. The named lower witnesses have identity marginal and positive semidefinite Choi matrices.

**Theorem 1.1 (Exact equality with protected unnormalized Choi).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_choi_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_choi_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected finite Kraus Choi theorem identifies the literal output-first vectorized Kraus sum with the actual Choi matrix of the protected linear map.

**Theorem 1.2 (Choi equality is precisely protected channel equality).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_eq_iff_choi`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_eq_iff_choi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected Choi injectivity theorem makes the finite Gram matrix equality equivalent to equality of the actual protected linear maps.

**Theorem 1.3 (Actual partial-trace condition implies protected trace preservation).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_tp_of_outputTrace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_tp_of_outputTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The output partial trace identity gives the transposed Kraus completeness identity; the actual protected trace-preserving theorem applies.

**Theorem 1.4 (Every protected qutrit IO map has at most twenty-seven IO factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_io_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_io_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The universal native Choi compression transfers to equality of the protected linear map for each arbitrary finite incoherent factor family.

**Theorem 1.5 (Every protected qutrit SIO map has at most twelve SIO factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_sio_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_sio_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The universal native strictly incoherent compression preserves the actual protected map.

**Theorem 1.6 (The named sharp IO channel is protected trace preserving).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_tp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_tp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal trace-normalized IO witness gives an actual protected trace-preserving channel.

**Theorem 1.7 (The named sharp SIO channel is protected trace preserving).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_tp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_tp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact twelve-factor strict witness gives an actual protected trace-preserving channel.

**Theorem 1.8 (The named protected IO map requires twenty-seven IO factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite actual incoherent representation of the same protected map has at least twenty-seven factors.

**Theorem 1.9 (The named protected SIO map requires twelve SIO factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite actual strictly incoherent representation of the same protected map has at least twelve factors.

**Theorem 1.10 (Actual protected IO Choi is PSD).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_choi_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_choi_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected Choi of the exact-rank IO channel is its literal positive-semidefinite Choi witness.

**Theorem 1.11 (Actual protected SIO Choi is PSD).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_choi_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_choi_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected Choi of the exact-rank SIO channel is its literal positive-semidefinite Choi witness.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_choi_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.ioChannel_tp`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_choi_eq`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_eq_iff_choi`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_io_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_sio_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.protected_tp_of_outputTrace`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_choi_psd`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus.sioChannel_tp`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper](QutritKrausUpper.md)
- Dependency: [D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower](QutritStrictKrausLower.md)
