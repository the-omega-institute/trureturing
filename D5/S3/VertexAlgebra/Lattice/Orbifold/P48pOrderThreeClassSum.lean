/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48pOrderThreeClassSum
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/P48pOrderThreeClassSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The order-three class sum vanishes in the signed P48p projective frame action. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameProjectiveAction
import Mathlib.GroupTheory.OrderOfElement

/-! Reduce the signed class sum to the two coordinate axes by transitivity
on distinct directions. Reflection across the first axis pairs opposite
contributions to the off-diagonal coefficient. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pOrderThreeClassSum

open scoped Matrix
open P48pFrameProjectiveAction
open private normalize_smul projectiveStep_mul projectiveStep_one projectiveMatrix
  char_ne_two from D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameProjectiveAction

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) F23
private abbrev SignedMatrix := Matrix Direction Direction ℤ
local notation "axis" => (some (0 : F23) : Direction)

private theorem axes_to_pair (d e : Direction) (hne : d ≠ e) :
    ∃ a : SL23, (projectiveStep a axis).1 = d ∧ (projectiveStep a none).1 = e := by
  let x := normalizedRow d
  let y := normalizedRow e
  let δ := x 0 * y 1 - x 1 * y 0
  have hδ : δ ≠ 0 := by
    cases d <;> cases e <;> simp_all [δ, x, y, normalizedRow, sub_ne_zero, ne_comm]
  let a : SL23 := ⟨!![x 0, x 1; δ⁻¹ * y 0, δ⁻¹ * y 1], by
    rw [Matrix.det_fin_two_of]
    calc
      _ = δ⁻¹ * δ := by dsimp [δ]; ring
      _ = 1 := inv_mul_cancel₀ hδ⟩
  have hx : transformedRow a axis = x := by
    funext i
    fin_cases i <;> simp [transformedRow, normalizedRow, a, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
  have hy : transformedRow a none = δ⁻¹ • y := by
    funext i
    fin_cases i <;> simp [transformedRow, normalizedRow, a, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  refine ⟨a, ?_, ?_⟩
  · rw [projectiveStep, hx, show x = (1 : F23) • normalizedRow d by simp [x],
      normalize_smul d one_ne_zero]
  · rw [projectiveStep, hy, normalize_smul e (inv_ne_zero hδ)]

private theorem dest_injective (a : SL23) :
    Function.Injective (fun d => (projectiveStep a d).1) := by
  have hinv (d : Direction) :
      (projectiveStep a⁻¹ (projectiveStep a d).1).1 = d := by
    simpa only [mul_inv_cancel, projectiveStep_one, Prod.fst] using
      (congrArg Prod.fst (projectiveStep_mul a a⁻¹ d)).symm
  exact (show Function.LeftInverse (fun e => (projectiveStep a⁻¹ e).1)
    (fun d => (projectiveStep a d).1) from hinv).injective

private noncomputable def orderThreeSum : SignedMatrix :=
  ∑ g : SL23, if orderOf g = 3 then projectiveAction g else 0

private theorem orderThreeSum_commutes (a : SL23) :
    projectiveAction a * orderThreeSum = orderThreeSum * projectiveAction a := by
  classical
  simp only [orderThreeSum, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, ← map_mul]
  apply Fintype.sum_equiv (MulAut.conj a).toEquiv
  intro g
  change (if orderOf g = 3 then projectiveAction (a * g) else 0) =
    (if orderOf (MulAut.conj a g) = 3 then projectiveAction (MulAut.conj a g * a) else 0)
  rw [(MulAut.conj a).orderOf_eq]
  simp [MulAut.conj_apply, mul_assoc]

private theorem entry_transport (a : SL23) (d e : Direction)
    (h : orderThreeSum d e = 0) :
    orderThreeSum (projectiveStep a d).1 (projectiveStep a e).1 = 0 := by
  have he := congrFun (congrFun (orderThreeSum_commutes a) d) (projectiveStep a e).1
  simp only [Matrix.mul_apply] at he
  rw [Fintype.sum_eq_single (projectiveStep a d).1, Fintype.sum_eq_single e] at he
  · have hn : quadraticChar F23 (projectiveStep a d).2 ≠ 0 :=
      fun hz => projectiveStep_scale_ne a d (quadraticChar_eq_zero_iff.mp hz)
    change projectiveMatrix a d (projectiveStep a d).1 * _ = _ * _ at he
    rw [projectiveMatrix, ite_eq_left rfl, h, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  · intro j hj
    change _ * projectiveMatrix a j (projectiveStep a e).1 = 0
    rw [projectiveMatrix, ite_eq_right (fun heq => hj (dest_injective a heq)), mul_zero]
  · intro j hj
    change projectiveMatrix a d j * _ = 0
    rw [projectiveMatrix, ite_eq_right (Ne.symm hj), zero_mul]

private theorem axis_upperRight_zero (g : SL23) (h : (projectiveStep g axis).1 = axis) :
    g 0 1 = 0 := by
  simpa [h, transformedRow, normalizedRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul] using congrFun (projectiveStep_factor g axis) (1 : Fin 2)

private theorem no_cubic_upperRight_zero (g : SL23) (hg : orderOf g = 3) :
    g 0 1 ≠ 0 := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    intro hb
    change b = 0 at hb
    subst b
    obtain ⟨hcube, hne⟩ := orderOf_eq_prime_iff.mp hg
    have hmat : (!![a, 0; c, d] : Mat₂) ^ 3 = 1 := by
      exact congrArg (fun g : SL23 => g.val) hcube
    have ha : a ^ 3 = 1 := by
      simpa [pow_succ, Matrix.mul_fin_two, Matrix.one_fin_two] using congrFun (congrFun hmat 0) 0
    have hroot : ∀ a : F23, a ^ 3 = 1 → a = 1 := by decide +kernel
    have ha1 := hroot a ha
    subst a
    have hd1 : d = 1 := by simpa using hdet
    subst d
    have hc : (3 : F23) * c = 0 := by
      have he := congrFun (congrFun hmat 1) 0
      simp [pow_succ, Matrix.one_fin_two] at he
      linear_combination he
    have hc0 := (mul_eq_zero.mp hc).resolve_left (by decide : (3 : F23) ≠ 0)
    subst c
    apply hne
    apply Subtype.ext
    exact Matrix.one_fin_two.symm

private theorem axis_diagonal_zero : orderThreeSum axis axis = 0 := by
  classical
  rw [orderThreeSum, Matrix.sum_apply]
  simp only [Matrix.ite_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro g _
  by_cases hg : orderOf g = 3
  · rw [ite_eq_left hg]
    change (if _ = _ then _ else 0) = 0
    exact ite_eq_right (fun h => no_cubic_upperRight_zero g hg (axis_upperRight_zero g h))
  · simp [hg]

private def reflection : Mat₂ := Matrix.diagonal ![1, -1]

private theorem reflection_sq : reflection * reflection = 1 := by decide +kernel
private theorem reflection_det : reflection.det = -1 := by decide +kernel

private def reflectMatrix (g : SL23) : SL23 :=
  ⟨reflection * (g : Mat₂) * reflection, by
    rw [Matrix.det_mul, Matrix.det_mul, g.det_coe, reflection_det, mul_one]
    decide⟩

private theorem reflectMatrix_involutive : Function.Involutive reflectMatrix := by
  intro g
  apply Subtype.ext
  change reflection * (reflection * (g : Mat₂) * reflection) * reflection = g.val
  calc
    _ = (reflection * reflection) * (g : Mat₂) * (reflection * reflection) := by
      simp only [mul_assoc]
    _ = _ := by rw [reflection_sq, one_mul, mul_one]

private def reflect : SL23 ≃* SL23 where
  toFun := reflectMatrix
  invFun := reflectMatrix
  left_inv := reflectMatrix_involutive
  right_inv := reflectMatrix_involutive
  map_mul' g h := Subtype.ext (by
    change reflection * ((g : Mat₂) * (h : Mat₂)) * reflection =
      reflection * (g : Mat₂) * reflection * (reflection * (h : Mat₂) * reflection)
    symm
    calc
      _ = (reflection * (g : Mat₂)) * ((reflection * reflection) * ((h : Mat₂) * reflection)) := by
        simp only [mul_assoc]
      _ = _ := by rw [reflection_sq, one_mul]; simp only [mul_assoc])

private theorem axis_to_none (g : SL23) :
    projectiveAction g axis none =
      if g 0 0 = 0 then quadraticChar F23 (g 0 1) else 0 := by
  change projectiveMatrix g axis none = _
  have hrow : transformedRow g axis = ![g 0 0, g 0 1] := by
    funext i
    fin_cases i <;> simp [transformedRow, normalizedRow, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
  by_cases h : g 0 0 = 0 <;>
    simp [projectiveMatrix, projectiveStep, P48pFrameProjectiveAction.normalize, hrow, h]

private theorem quadraticChar_neg (b : F23) :
    quadraticChar F23 (-b) = -quadraticChar F23 b := by
  have hneg : quadraticChar F23 (-1) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two char_ne_two (neg_ne_zero.mpr one_ne_zero),
      ZMod.card]
    decide +kernel
  rw [← neg_one_mul b, map_mul, hneg, neg_one_mul]

private theorem axis_off_diagonal_zero : orderThreeSum axis none = 0 := by
  classical
  rw [orderThreeSum, Matrix.sum_apply]
  simp only [Matrix.ite_apply, Matrix.zero_apply]
  let f (g : SL23) := if orderOf g = 3 then projectiveAction g axis none else 0
  change (∑ g, f g) = 0
  have hreflect (g : SL23) : f (reflect g) = -f g := by
    have h00 : reflect g 0 0 = g 0 0 := by
      change (reflection * (g : Mat₂) * reflection) 0 0 = _
      simp [reflection, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h01 : reflect g 0 1 = -g 0 1 := by
      change (reflection * (g : Mat₂) * reflection) 0 1 = _
      simp [reflection, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [f, reflect.orderOf_eq, axis_to_none, h00, h01, quadraticChar_neg]
    split_ifs <;> simp
  have hsum := Fintype.sum_equiv reflect.toEquiv f (fun g => -f g) (fun g => by
    change f g = -f (reflect g)
    rw [hreflect, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum
  omega

private theorem projective_orderThreeSum_zero : orderThreeSum = 0 := by
  ext d e
  change orderThreeSum d e = 0
  by_cases h : d = e
  · subst e
    let e' : Direction := if d = none then axis else none
    have hne : d ≠ e' := by
      by_cases hd : d = none <;> simp [e', hd]
    obtain ⟨a, ha, _⟩ := axes_to_pair d e' hne
    simpa only [ha] using entry_transport a axis axis axis_diagonal_zero
  · obtain ⟨a, ha, hb⟩ := axes_to_pair d e h
    simpa only [ha, hb] using entry_transport a axis none axis_off_diagonal_zero

/-- The sum of the signed frame matrices over the elements of order three is zero. -/
theorem frame_orderThreeSum_zero :
    (∑ g : SL23, if orderOf g = 3 then frameAction g else 0) = 0 := by
  classical
  ext i j
  rw [Matrix.sum_apply, Matrix.zero_apply]
  by_cases hcopy : (frameChart i).2 = (frameChart j).2
  · simp only [Matrix.ite_apply, Matrix.zero_apply, frameAction_apply, hcopy, and_true]
    have h := congrFun (congrFun projective_orderThreeSum_zero (frameChart i).1) (frameChart j).1
    rw [orderThreeSum, Matrix.sum_apply, Matrix.zero_apply] at h
    simp only [Matrix.ite_apply, Matrix.zero_apply] at h
    calc
      _ = chartSign i * (∑ g : SL23, if orderOf g = 3 then
            projectiveAction g (frameChart i).1 (frameChart j).1 else 0) * chartSign j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro g _
          change _ = _ * (if _ then projectiveMatrix g _ _ else 0) * _
          simp only [projectiveMatrix]
          split_ifs <;> simp
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · simp [Matrix.ite_apply, frameAction_apply, hcopy]

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pOrderThreeClassSum
