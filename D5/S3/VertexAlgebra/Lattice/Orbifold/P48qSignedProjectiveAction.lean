import D5.S3.FiniteGroups.Cyclic.SL47OrderThreeConjugacy
import Mathlib.Data.Fintype.Option
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import OmegaBuild.Commands

/-!
# The signed projective line over the field of 47 elements

A nonzero row is a scalar times a normalized row of slope in `Option (ZMod 47)`.
The quadratic character records the scalar modulo nonzero squares. Right
multiplication gives the signed permutation matrices used for the P48q frame.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSignedProjectiveAction

open scoped Matrix
open ExtremalC48 (SL47)

abbrev F47 := ZMod 47
abbrev Row := Fin 2 → F47

/-- Slope `some k` corresponds to `(1,k)` and `none` to `(0,1)`. -/
abbrev Direction := Option F47

private instance prime47 : Fact (Nat.Prime 47) := ⟨by decide⟩

def normalizedRow : Direction → Row
  | none => ![0, 1]
  | some k => ![1, k]

/-- The normalization returns the direction and the coefficient of its normalized row. -/
def normalize (v : Row) : Direction × F47 :=
  if v 0 = 0 then (none, v 1) else (some (v 1 / v 0), v 0)

private theorem normalizedRow_ne_zero (d : Direction) : normalizedRow d ≠ 0 := by
  intro h
  cases d with
  | none => exact one_ne_zero (congrFun h (1 : Fin 2))
  | some k => exact one_ne_zero (congrFun h (0 : Fin 2))

private theorem normalize_scale_ne {v : Row} (hv : v ≠ 0) : (normalize v).2 ≠ 0 := by
  by_cases hx : v 0 = 0
  · simp only [normalize, ite_eq_left hx]
    intro hy
    apply hv
    funext i
    fin_cases i
    · exact hx
    · exact hy
  · simpa only [normalize, ite_eq_right hx] using hx

private theorem normalize_factor (v : Row) :
    v = (normalize v).2 • normalizedRow (normalize v).1 := by
  by_cases hx : v 0 = 0
  · funext i
    fin_cases i <;> simp [normalize, normalizedRow, hx, Pi.smul_apply, smul_eq_mul]
  · funext i
    fin_cases i
    · simp [normalize, normalizedRow, hx, Pi.smul_apply, smul_eq_mul]
    · have h : v 0 * (v 1 / v 0) = v 1 :=
        (mul_comm _ _).trans (div_mul_cancel₀ (v 1) hx)
      simpa [normalize, normalizedRow, hx, Pi.smul_apply, smul_eq_mul] using h.symm

private theorem normalize_smul (d : Direction) {c : F47} (hc : c ≠ 0) :
    normalize (c • normalizedRow d) = (d, c) := by
  cases d <;> simp [normalize, normalizedRow, Pi.smul_apply, smul_eq_mul, hc]

theorem existsUnique_normalizedRow {v : Row} (hv : v ≠ 0) :
    ∃! p : Direction × F47ˣ, v = (↑p.2 : F47) • normalizedRow p.1 := by
  refine ⟨((normalize v).1, Units.mk0 _ (normalize_scale_ne hv)), normalize_factor v, ?_⟩
  intro p hp
  have h := (congrArg normalize hp).trans (normalize_smul p.1 p.2.ne_zero)
  exact Prod.ext (congrArg Prod.fst h).symm (Units.ext (congrArg Prod.snd h).symm)

def transformedRow (g : SL47) (d : Direction) : Row :=
  normalizedRow d ᵥ* (g : Matrix (Fin 2) (Fin 2) F47)

/-- The destination and scale obtained by multiplying a row on the right by `g`. -/
def projectiveStep (g : SL47) (d : Direction) : Direction × F47 :=
  normalize (transformedRow g d)

theorem projectiveStep_factor (g : SL47) (d : Direction) :
    transformedRow g d = (projectiveStep g d).2 • normalizedRow (projectiveStep g d).1 :=
  normalize_factor _

theorem projectiveStep_scale_ne (g : SL47) (d : Direction) : (projectiveStep g d).2 ≠ 0 := by
  change (normalize (transformedRow g d)).2 ≠ 0
  apply normalize_scale_ne
  intro hz
  have h := congrArg (fun v : Row => v ᵥ* ((g⁻¹ : SL47) : Matrix (Fin 2) (Fin 2) F47)) hz
  apply normalizedRow_ne_zero d
  simpa only [transformedRow, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one,
    Matrix.zero_vecMul] using h

theorem projectiveStep_sign (g : SL47) (d : Direction) :
    quadraticChar F47 (projectiveStep g d).2 = 1 ∨
      quadraticChar F47 (projectiveStep g d).2 = -1 :=
  quadraticChar_dichotomy (projectiveStep_scale_ne g d)

private theorem projectiveStep_one (d : Direction) : projectiveStep 1 d = (d, 1) := by
  unfold projectiveStep transformedRow
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one,
    ← one_smul F47 (normalizedRow d), normalize_smul d one_ne_zero]

private theorem projectiveStep_mul (g h : SL47) (d : Direction) :
    projectiveStep (g * h) d =
      ((projectiveStep h (projectiveStep g d).1).1,
        (projectiveStep g d).2 * (projectiveStep h (projectiveStep g d).1).2) := by
  have hrow : transformedRow (g * h) d =
      ((projectiveStep g d).2 * (projectiveStep h (projectiveStep g d).1).2) •
        normalizedRow (projectiveStep h (projectiveStep g d).1).1 := by
    change normalizedRow d ᵥ* ((g * h : SL47) : Matrix (Fin 2) (Fin 2) F47) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul]
    change transformedRow g d ᵥ* (h : Matrix (Fin 2) (Fin 2) F47) = _
    rw [projectiveStep_factor g d, Matrix.smul_vecMul]
    change (projectiveStep g d).2 • transformedRow h (projectiveStep g d).1 = _
    rw [projectiveStep_factor h (projectiveStep g d).1, smul_smul]
  exact (congrArg normalize hrow).trans
    (normalize_smul _ (mul_ne_zero (projectiveStep_scale_ne g d) (projectiveStep_scale_ne h _)))

private def projectiveMatrix (g : SL47) : Matrix Direction Direction ℤ :=
  fun d e => if (projectiveStep g d).1 = e then quadraticChar F47 (projectiveStep g d).2 else 0

/-- Right multiplication acts on rows in the same order as multiplication in SL(2,47). -/
def projectiveAction : SL47 →* Matrix Direction Direction ℤ where
  toFun := projectiveMatrix
  map_one' := by
    apply Matrix.ext
    intro d e
    change projectiveMatrix 1 d e = _
    simp only [projectiveMatrix, projectiveStep_one, map_one, Matrix.one_apply]
  map_mul' g h := by
    apply Matrix.ext
    intro d e
    change projectiveMatrix (g * h) d e = (projectiveMatrix g * projectiveMatrix h) d e
    simp only [Matrix.mul_apply, projectiveMatrix, projectiveStep_mul, map_mul]
    rw [Fintype.sum_eq_single (projectiveStep g d).1]
    · simp only [ite_true, mul_ite, mul_zero]
    · intro j hj
      rw [ite_eq_right (Ne.symm hj), zero_mul]

theorem projectiveAction_apply (g : SL47) (d e : Direction) :
    projectiveAction g d e =
      if (projectiveStep g d).1 = e then quadraticChar F47 (projectiveStep g d).2 else 0 :=
  rfl

private theorem char_ne_two : ringChar F47 ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

theorem projectiveAction_injective : Function.Injective projectiveAction := by
  apply (injective_iff_map_eq_one projectiveAction).2
  intro g hg
  have hfix (d : Direction) : (projectiveStep g d).1 = d := by
    by_contra hn
    have hz := congrFun (congrFun hg d) (projectiveStep g d).1
    change projectiveMatrix g d (projectiveStep g d).1 = _ at hz
    rw [projectiveMatrix, ite_eq_left rfl, Matrix.one_apply, ite_eq_right (Ne.symm hn)] at hz
    exact projectiveStep_scale_ne g d (quadraticChar_eq_zero_iff.mp hz)
  have hrow (d : Direction) :
      transformedRow g d = (projectiveStep g d).2 • normalizedRow d := by
    calc
      transformedRow g d = (projectiveStep g d).2 • normalizedRow (projectiveStep g d).1 :=
        projectiveStep_factor g d
      _ = _ := congrArg (fun e => (projectiveStep g d).2 • normalizedRow e) (hfix d)
  have h01 : g 0 1 = 0 := by
    simpa [transformedRow, normalizedRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul] using congrFun (hrow (some 0)) (1 : Fin 2)
  have h10 : g 1 0 = 0 := by
    simpa [transformedRow, normalizedRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul] using congrFun (hrow none) (0 : Fin 2)
  have hdiag : g 0 0 = g 1 1 := by
    have h0 := congrFun (hrow (some 1)) (0 : Fin 2)
    have h1 := congrFun (hrow (some 1)) (1 : Fin 2)
    simp [transformedRow, normalizedRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, h01, h10] at h0 h1
    exact h0.trans h1.symm
  have hscale : g 0 0 = (projectiveStep g (some 0)).2 := by
    simpa [transformedRow, normalizedRow, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul] using congrFun (hrow (some 0)) (0 : Fin 2)
  have hchar : quadraticChar F47 (g 0 0) = 1 := by
    have h := congrFun (congrFun hg (some 0 : Direction)) (some 0 : Direction)
    change projectiveMatrix g (some 0) (some 0) = _ at h
    simpa only [projectiveMatrix, ite_eq_left (hfix (some 0)), Matrix.one_apply_eq, hscale]
      using h
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hsq : (g 0 0) ^ 2 = 1 := by
    simpa only [h01, zero_mul, sub_zero, ← hdiag, pow_two] using hdet
  have hneg : quadraticChar F47 (-1) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two char_ne_two (neg_ne_zero.mpr one_ne_zero), ZMod.card]
    decide +kernel
  have h00 : g 0 0 = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · rw [h, hneg] at hchar
      exact ((by decide : (-1 : ℤ) ≠ 1) hchar).elim
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, h00, h01, h10, ← hdiag]


/-- Euler's criterion gives a small arithmetic test for the sign of the step. -/
theorem projectiveStep_char (g : SL47) (d : Direction) :
    quadraticChar F47 (projectiveStep g d).2 =
      if (projectiveStep g d).2 ^ 23 = 1 then 1 else -1 := by
  rw [quadraticChar_eq_pow_of_char_ne_two char_ne_two (projectiveStep_scale_ne g d), ZMod.card]

/-- Inverting the row action reverses the step and gives the same sign. -/
theorem projectiveAction_inv_transpose (g : SL47) :
    projectiveAction g⁻¹ = (projectiveAction g)ᵀ := by
  have h (d : Direction) :
      ((projectiveStep g⁻¹ (projectiveStep g d).1).1,
       (projectiveStep g d).2 * (projectiveStep g⁻¹ (projectiveStep g d).1).2) = (d, 1) := by
    rw [← projectiveStep_mul, mul_inv_cancel, projectiveStep_one]
  have hrev (e : Direction) :
      (projectiveStep g (projectiveStep g⁻¹ e).1).1 = e := by
    have he := congrArg Prod.fst (projectiveStep_mul g⁻¹ g e)
    simpa only [inv_mul_cancel, projectiveStep_one] using he.symm
  apply Matrix.ext
  intro e d
  rw [Matrix.transpose_apply, projectiveAction_apply, projectiveAction_apply]
  by_cases hed : (projectiveStep g d).1 = e
  · subst e
    rw [ite_eq_left rfl, ite_eq_left (congrArg Prod.fst (h d))]
    have hc := congrArg (quadraticChar F47) (congrArg Prod.snd (h d))
    rw [map_mul, map_one] at hc
    rcases projectiveStep_sign g d with hp | hm
    · rw [hp] at hc ⊢
      simpa only [one_mul] using hc
    · rw [hm] at hc ⊢
      omega
  · rw [ite_eq_right hed, ite_eq_right]
    intro hbad
    apply hed
    simpa only [hbad] using hrev e

#print axioms projectiveAction_injective

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSignedProjectiveAction
