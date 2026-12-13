/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapListBase
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A square-root bound for the finite list of cap candidates. -/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Sqrt

/-! A square-root bound for the finite list of cap candidates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower

def CapDev (n x : ℤ) : Prop :=
  2*x^2 - 5*n^2 = -3 ∨ 2*x^2 - 5*n^2 = -2 ∨ 2*x^2 - 5*n^2 = 3

instance (n x : ℤ) : Decidable (CapDev n x) := by unfold CapDev; infer_instance

def capRoot (n : ℤ) : ℤ := Int.sqrt ((5*n^2+3)/2)

theorem eq_capRoot {n x : ℤ} (hn : 3 ≤ n) (hx : n < x) (hd : CapDev n x) :
    x = capRoot n := by
  let A : ℤ := (5*n^2+3)/2
  have hA : 0 ≤ A := by
    have := sq_nonneg n
    dsimp [A]
    omega
  have hAcast : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA
  change x = (Nat.sqrt A.toNat : ℤ)
  let r : ℤ := Nat.sqrt A.toNat
  change x = r
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hr₁ : r^2 ≤ A := by
    rw [← hAcast]
    dsimp [r]
    exact_mod_cast Nat.sqrt_le' A.toNat
  have hr₂ : A < (r+1)^2 := by
    nth_rw 1 [← hAcast]
    dsimp [r]
    exact_mod_cast Nat.lt_succ_sqrt' A.toNat
  have hx₁ : x^2 ≤ A := by dsimp [A]; rcases hd with h|h|h <;> omega
  have hx₂ : A ≤ x^2+3 := by dsimp [A]; rcases hd with h|h|h <;> omega
  by_contra e
  rcases lt_or_gt_of_ne e with h|h
  · have hP := mul_nonneg (show 0 ≤ r-x-1 by omega) (show 0 ≤ r+x by omega)
    nlinarith only [hP, hr₁, hx₂, hx, hn, h]
  · have hP := mul_nonneg (show 0 ≤ x-r-1 by omega) (show 0 ≤ x+r+1 by omega)
    nlinarith only [hP, hx₁, hr₂]

def capTable : List (ℤ × ℤ) :=
  [(5,2),(7,3),(31,13),(43,18),(74,31),(191,80),(265,111),(1177,493)]

def capCheck (v : ℕ) : Bool :=
  let n : ℤ := v
  let r := capRoot n
  decide (CapDev n r → (n,2*n-r) ∈ capTable)

def capBlock (b : ℕ) : Bool :=
  (List.range' (3+32*b) 32).all capCheck

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
