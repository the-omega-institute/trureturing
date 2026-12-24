/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapList
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerPell.pell_of_lower_sides; instance=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapList.smallCapEnumeration; premises=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapList.smallCapEnumeration
   digest: Exhaustive cap candidates for sides from 3 through 1424. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapListBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Exhaustive cap candidates for sides from 3 through 1424. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower

def capTable : List (ℤ × ℤ) :=
  [(5,2),(7,3),(31,13),(43,18),(74,31),(191,80),(265,111),(1177,493)]

def capCheck (table : List (ℤ × ℤ)) (v : ℕ) : Bool :=
  let n : ℤ := v
  let r := capRoot n
  decide (CapDev n r → (n,2*n-r) ∈ table)

def capBlock (table : List (ℤ × ℤ)) (b : ℕ) : Bool :=
  (List.range' (3+32*b) 32).all (capCheck table)

/-- A candidate table checked over a contiguous range of 32-side blocks. -/
structure CapEnumeration (blocks : ℕ) where
  table : List (ℤ × ℤ)
  checked : ∀ {b}, b < blocks → capBlock table b = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def smallCapEnumeration : CapEnumeration 45 where
  table := capTable
  checked := by
    intro b hb
    interval_cases b <;> decide +kernel

theorem CapEnumeration.mem_of_cap_dev {blocks : ℕ} (enumeration : CapEnumeration blocks)
    {n k : ℤ} (hn : 3 ≤ n) (hN : n < 3 + 32 * (blocks : ℤ)) (hk : k < n)
    (h : 3*n^2-8*n*k+2*k^2 = -3 ∨ 3*n^2-8*n*k+2*k^2 = -2 ∨
      3*n^2-8*n*k+2*k^2 = 3) : (n,k) ∈ enumeration.table := by
  have hd : CapDev n (2*n-k) := by
    unfold CapDev
    rw [show 2*(2*n-k)^2-5*n^2 = 3*n^2-8*n*k+2*k^2 by ring]
    exact h
  have hr := eq_capRoot hn (show n < 2*n-k by omega) hd
  let v := n.toNat
  let b := (v-3)/32
  have hV : (v : ℤ) = n := by dsimp [v]; omega
  have hB : b < blocks := by
    have hv : v < 3 + 32 * blocks := by exact_mod_cast (hV.symm ▸ hN)
    dsimp [b]
    omega
  have hM : v ∈ List.range' (3+32*b) 32 := by
    rw [List.mem_range']
    refine ⟨(v-3)%32, Nat.mod_lt _ (by decide), ?_⟩
    have hh := Nat.mod_add_div (v-3) 32
    have hv : 3 ≤ v := by dsimp [v]; omega
    change v = 3 + 32 * ((v-3)/32) + 1 * ((v-3)%32)
    omega
  have hC := List.all_eq_true.mp (enumeration.checked hB) v hM
  unfold capCheck at hC
  rw [hV] at hC
  have hT := of_decide_eq_true hC (hr ▸ hd)
  rwa [← hr, show 2*n-(2*n-k) = k by ring] at hT

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
