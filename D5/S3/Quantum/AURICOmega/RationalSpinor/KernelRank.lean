/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/KernelRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The signed fidelity of rational unit quaternions has rational rank five, and the squared normalized dot product of rational rays of integer quaternions has rational rank ten. -/

module
prelude
public import OmegaMath.Ternion.Heap.KernelRank

/-! The rational ranks of the signed and of the projective fidelity on their full domains.

`KernelRank.FactorsThrough K m` says that there are rational functions `f` and `g` with
`K p q = ∑ f p k * g q k`, where `k` runs over the numbers below `m`, for all points `p` and `q`.
The least such `m` is the rank of `K`. The signed fidelity of two rational unit quaternions is
`(1 + ⟨p, q⟩) / 2`, and the projective fidelity of two nonzero integer quaternions is
`⟨a, b⟩² / (|a|² |b|²)`.

The theorems apply proofs from `Omega.KernelRank` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank

open Omega

/-- The signed fidelity of rational unit quaternions factors through `m` rational coordinates
exactly when `m` is at least five. -/
theorem signed_fidelity_rank_five (m : Omega.Nat) :
    Omega.Iff (Omega.KernelRank.FactorsThrough PythSpinor.kappa_spin m)
      (Omega.Nat.le Omega.KernelRank.five m) :=
  Omega.KernelRank.signed_factorsThrough_iff m

/-- The projective fidelity of nonzero integer quaternions factors through `m` rational coordinates
exactly when `m` is at least ten. -/
theorem projective_fidelity_rank_ten (m : Omega.Nat) :
    Omega.Iff (Omega.KernelRank.FactorsThrough Ternion.ProjTernion.kappa m)
      (Omega.Nat.le Omega.KernelRank.ten m) :=
  Omega.KernelRank.projective_factorsThrough_iff m

end D5.S3.Quantum.AURICOmega.RationalSpinor.KernelRank
