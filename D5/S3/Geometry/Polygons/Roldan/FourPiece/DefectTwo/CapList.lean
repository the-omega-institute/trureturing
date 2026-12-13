/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapList
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exhaustive cap candidates for sides from 3 through 1424. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapListBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Exhaustive cap candidates for sides from 3 through 1424. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem block_0 : capBlock 0  = true := by decide +kernel
private theorem block_1 : capBlock 1  = true := by decide +kernel
private theorem block_2 : capBlock 2  = true := by decide +kernel
private theorem block_3 : capBlock 3  = true := by decide +kernel
private theorem block_4 : capBlock 4  = true := by decide +kernel
private theorem block_5 : capBlock 5  = true := by decide +kernel
private theorem block_6 : capBlock 6  = true := by decide +kernel
private theorem block_7 : capBlock 7  = true := by decide +kernel
private theorem block_8 : capBlock 8  = true := by decide +kernel
private theorem block_9 : capBlock 9  = true := by decide +kernel
private theorem block_10 : capBlock 10  = true := by decide +kernel
private theorem block_11 : capBlock 11  = true := by decide +kernel
private theorem block_12 : capBlock 12  = true := by decide +kernel
private theorem block_13 : capBlock 13  = true := by decide +kernel
private theorem block_14 : capBlock 14  = true := by decide +kernel
private theorem block_15 : capBlock 15  = true := by decide +kernel
private theorem block_16 : capBlock 16  = true := by decide +kernel
private theorem block_17 : capBlock 17  = true := by decide +kernel
private theorem block_18 : capBlock 18  = true := by decide +kernel
private theorem block_19 : capBlock 19  = true := by decide +kernel
private theorem block_20 : capBlock 20  = true := by decide +kernel
private theorem block_21 : capBlock 21  = true := by decide +kernel
private theorem block_22 : capBlock 22  = true := by decide +kernel
private theorem block_23 : capBlock 23  = true := by decide +kernel
private theorem block_24 : capBlock 24  = true := by decide +kernel
private theorem block_25 : capBlock 25  = true := by decide +kernel
private theorem block_26 : capBlock 26  = true := by decide +kernel
private theorem block_27 : capBlock 27  = true := by decide +kernel
private theorem block_28 : capBlock 28  = true := by decide +kernel
private theorem block_29 : capBlock 29  = true := by decide +kernel
private theorem block_30 : capBlock 30  = true := by decide +kernel
private theorem block_31 : capBlock 31  = true := by decide +kernel
private theorem block_32 : capBlock 32  = true := by decide +kernel
private theorem block_33 : capBlock 33  = true := by decide +kernel
private theorem block_34 : capBlock 34  = true := by decide +kernel
private theorem block_35 : capBlock 35  = true := by decide +kernel
private theorem block_36 : capBlock 36  = true := by decide +kernel
private theorem block_37 : capBlock 37  = true := by decide +kernel
private theorem block_38 : capBlock 38  = true := by decide +kernel
private theorem block_39 : capBlock 39  = true := by decide +kernel
private theorem block_40 : capBlock 40  = true := by decide +kernel
private theorem block_41 : capBlock 41  = true := by decide +kernel
private theorem block_42 : capBlock 42  = true := by decide +kernel
private theorem block_43 : capBlock 43  = true := by decide +kernel
private theorem block_44 : capBlock 44  = true := by decide +kernel

private theorem checked_block {b : ℕ} (h : b < 45) : capBlock b = true := by
  interval_cases b
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44

theorem cap_candidates {n k : ℤ} (hn : 3 ≤ n) (hN : n ≤ 1424) (hk : k < n)
    (h : 3*n^2-8*n*k+2*k^2 = -3 ∨ 3*n^2-8*n*k+2*k^2 = -2 ∨
      3*n^2-8*n*k+2*k^2 = 3) : (n,k) ∈ capTable := by
  have hd : CapDev n (2*n-k) := by
    unfold CapDev
    rw [show 2*(2*n-k)^2-5*n^2 = 3*n^2-8*n*k+2*k^2 by ring]
    exact h
  have hr := eq_capRoot hn (show n < 2*n-k by omega) hd
  let v := n.toNat
  let b := (v-3)/32
  have hB : b < 45 := by dsimp [b, v]; omega
  have hM : v ∈ List.range' (3+32*b) 32 := by
    rw [List.mem_range']
    refine ⟨(v-3)%32, Nat.mod_lt _ (by decide), ?_⟩
    have hh := Nat.mod_add_div (v-3) 32
    have hv : 3 ≤ v := by dsimp [v]; omega
    change v = 3 + 32 * ((v-3)/32) + 1 * ((v-3)%32)
    omega
  have hC := List.all_eq_true.mp (checked_block hB) v hM
  unfold capCheck at hC
  have hV : (v : ℤ) = n := by dsimp [v]; omega
  rw [hV] at hC
  have hT := of_decide_eq_true hC (hr ▸ hd)
  rwa [← hr, show 2*n-(2*n-k) = k by ring] at hT

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
