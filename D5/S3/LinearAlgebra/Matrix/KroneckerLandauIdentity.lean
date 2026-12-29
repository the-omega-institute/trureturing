/- GID: D5/S3/LinearAlgebra/Matrix/KroneckerLandauIdentity
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/KroneckerLandauIdentity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Landau's identity for the square of a two-setting operator built from four matrix involutions, over every commutative ring. -/

module
prelude
public import OmegaMath.Matrix.LandauIdentity

/-! Landau's identity for Kronecker products over a commutative ring.

The theorem applies a proof from `Omega.RangeMatrix` of OmegaMath. A matrix of size `n` is a
function of two natural numbers of which the entries below `n` are used, and its entries lie in a
commutative ring whose laws hold up to a congruence relation. The rows of a Kronecker product are
indexed by pairs `(i, k)` and its columns by pairs `(j, l)`. The ring need not be ordered, and the
matrices need not be self-adjoint.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.KroneckerLandauIdentity

open Omega.RangeMatrix (IsInvolution commutator identity landau pairProduct tensor)

/-- If `A₀` and `A₁` of size `n` and `B₀` and `B₁` of size `m` square to the identity, the square of
`A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)` is `4 (1 ⊗ 1) - [A₀, A₁] ⊗ [B₀, B₁]`, entry by entry. -/
theorem landau_identity {A : Type} {relation : A → A → Prop} (r : Omega.CommRingOps A relation)
    (law : r.Laws) (n m : Omega.Nat) (A₀ A₁ B₀ B₁ : Omega.Nat → Omega.Nat → A)
    (hA₀ : IsInvolution r n A₀) (hA₁ : IsInvolution r n A₁)
    (hB₀ : IsInvolution r m B₀) (hB₁ : IsInvolution r m B₁) (i k j l : Omega.Nat)
    (hi : Omega.Nat.lt i n) (hk : Omega.Nat.lt k m) (hj : Omega.Nat.lt j n)
    (hl : Omega.Nat.lt l m) :
    r.eqv (pairProduct r n m (landau r A₀ A₁ B₀ B₁) (landau r A₀ A₁ B₀ B₁) i k j l)
      (r.sub (r.mul (r.square r.two) (tensor r (identity r) (identity r) i k j l))
        (tensor r (commutator r n A₀ A₁) (commutator r m B₀ B₁) i k j l)) :=
  Omega.RangeMatrix.landau_identity r law n m A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ i k j l hi hk hj hl

end D5.S3.LinearAlgebra.Matrix.KroneckerLandauIdentity
