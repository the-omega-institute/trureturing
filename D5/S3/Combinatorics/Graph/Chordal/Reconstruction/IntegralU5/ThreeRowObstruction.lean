/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/ThreeRowObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A parity obstruction obtained from three entries of the translated witness rows. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.HorizontalSaturation
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace IntegralU5

private theorem axisTwoFour_invariant {ε : Bool} {x y z : U5}
    (h : AxisTwoFourOrders ε x y z) :
    (x * (y * z)).a14 = sign ε * (x * (y * z)).a13 * (x * (y * z)).a24 := by
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  all_goals
    obtain ⟨a₁, b₁, c₁, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hx
    obtain ⟨a₂, b₂, c₂, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hy
    obtain ⟨a₃, b₃, c₃, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hz
    cases ε <;> simp [U5.mul_def, U5.product, rectangle, sign]

private theorem axisThree_invariant {x y z : U5} (hx : IsLetterOn 2 true x)
    (hy : IsLetterOn 2 true y) (hz : IsLetterOn 2 true z) :
    (x * (y * z)).a13 = 0 := by
  obtain ⟨a₁, b₁, c₁, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hx
  obtain ⟨a₂, b₂, c₂, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hy
  obtain ⟨a₃, b₃, c₃, rfl⟩ := (isLetterOn_iff_rectangle _ _ _).1 hz
  simp [U5.mul_def, U5.product, rectangle]

private theorem A_parity {Z : U5} (hZ : horizontal Z = 0) (h : HasWordLenLe 3 (A * Z)) :
    (Z.a14 : ZMod 2) = (1 + (Z.a13 : ZMod 2)) * (1 + (Z.a24 : ZMod 2)) := by
  obtain ⟨w, hw, letters, hp⟩ := h
  obtain ⟨x, y, z, rfl, horder⟩ := three_factors_A hZ hw letters hp
  simp only [List.prod_cons, List.prod_nil, mul_one] at hp
  have h34 : Z.a34 = 0 := congrFun hZ 2
  have he := axisTwoFour_invariant horder
  rw [hp] at he
  simp [A, sign, U5.mul_def, U5.product, h34] at he
  have hr := congrArg (fun v : ℤ => (v : ZMod 2)) he
  push_cast at hr
  simpa [add_comm] using hr

private theorem B_parity {Z : U5} (hZ : horizontal Z = 0) (h : HasWordLenLe 3 (B * Z)) :
    (Z.a14 : ZMod 2) = (1 + (Z.a13 : ZMod 2)) * (Z.a24 : ZMod 2) := by
  obtain ⟨w, hw, letters, hp⟩ := h
  obtain ⟨x, y, z, rfl, horder⟩ := three_factors_B hZ hw letters hp
  simp only [List.prod_cons, List.prod_nil, mul_one] at hp
  have h34 : Z.a34 = 0 := congrFun hZ 2
  have he := axisTwoFour_invariant horder
  rw [hp] at he
  simp [B, sign, U5.mul_def, U5.product, h34] at he
  have hr := congrArg (fun v : ℤ => (v : ZMod 2)) he
  push_cast at hr
  have htwo : (2 : ZMod 2) = 0 := rfl
  simpa [htwo] using hr

private theorem C_parity {Z : U5} (hZ : horizontal Z = 0) (h : HasWordLenLe 3 (C * Z)) :
    (Z.a13 : ZMod 2) = 0 := by
  obtain ⟨w, hw, letters, hp⟩ := h
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := three_factors_C hZ hw letters hp
  simp only [List.prod_cons, List.prod_nil, mul_one] at hp
  have he := axisThree_invariant hx hy hz
  rw [hp] at he
  simp [C, U5.mul_def, U5.product] at he
  simp [he]

theorem three_row_witness_no_length_three_fit :
    ¬ ∃ Z : U5, HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ HasWordLenLe 3 (C * Z) := by
  rintro ⟨Z, hA, hB, hC⟩
  have hZ := neutral_forced_by_horiz hA hB hC
  have ha := A_parity hZ hA
  have hb := B_parity hZ hB
  have hc := C_parity hZ hC
  rw [hc, add_zero, one_mul] at ha hb
  have he := add_right_cancel (ha.symm.trans (by simpa only [zero_add] using hb) :
    1 + (Z.a24 : ZMod 2) = 0 + (Z.a24 : ZMod 2))
  exact one_ne_zero he

end IntegralU5
