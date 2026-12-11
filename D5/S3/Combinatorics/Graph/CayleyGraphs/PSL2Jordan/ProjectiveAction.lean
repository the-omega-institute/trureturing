/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine coordinates and determinant square classes for projective triples. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring

/-! Affine coordinates and determinant square classes for projective triples. -/

set_option autoImplicit false
open scoped LinearAlgebra.Projectivization MatrixGroups
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42 (upper upperSL)

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

variable {F : Type*} [Field F]

abbrev X (F : Type*) [Field F] := Projectivization F (Fin 2 → F)

private def point : Option F → X F
  | none => Projectivization.mk F ![1, 0] (by
      intro h
      have h0 := congrFun h (0 : Fin 2)
      simp at h0)
  | some a => Projectivization.mk F ![a, 1] (by
      intro h
      have h1 := congrFun h (1 : Fin 2)
      simp at h1)

private theorem point_injective : Function.Injective (point (F := F)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have hc0 : c = 0 := by simpa using congrFun hc (1 : Fin 2)
    have h01 := congrFun hc (0 : Fin 2)
    simp [hc0] at h01
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have h01 := congrFun hc (1 : Fin 2)
    simp at h01
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    have hc1 : c = 1 := by simpa using congrFun hc (1 : Fin 2)
    simpa [hc1] using (congrFun hc (0 : Fin 2)).symm

private theorem point_surjective : Function.Surjective (point (F := F)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases h1 : v 1 = 0
    · refine ⟨none, ((Projectivization.mk_eq_mk_iff' F _ _ hv _).2 ⟨v 0, ?_⟩).symm⟩
      funext i
      fin_cases i <;> simp [h1]
    · refine ⟨some (v 0 / v 1),
        ((Projectivization.mk_eq_mk_iff' F _ _ hv _).2 ⟨v 1, ?_⟩).symm⟩
      funext i
      fin_cases i
      · change v 1 * (v 0 / v 1) = v 0
        rw [div_eq_mul_inv, mul_comm (v 1), mul_assoc, inv_mul_cancel₀ h1, mul_one]
      · simp

noncomputable def coordinateEquiv : Option F ≃ X F :=
  Equiv.ofBijective point ⟨point_injective, point_surjective⟩

@[simp] theorem coordinateEquiv_apply (a : Option F) :
    coordinateEquiv a = point a := rfl

private theorem coordinateEquiv_some (a : F) :
    coordinateEquiv (some a) = Projectivization.mk F ![a, 1] (by
      intro h
      have h1 := congrFun h (1 : Fin 2)
      simp at h1) := rfl

private theorem coordinateEquiv_none :
    coordinateEquiv (none : Option F) = Projectivization.mk F ![1, 0] (by
      intro h
      have h0 := congrFun h (0 : Fin 2)
      simp at h0) := rfl

private theorem upperSL_smul_vec (t a b : F) :
    upperSL F t • (![a, b] : Fin 2 → F) = ![a + t * b, b] := by
  funext i
  fin_cases i <;>
    simp [upperSL, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.single_mulVec_eq]

theorem upper_smul_some (t a : F) :
    upper F t • coordinateEquiv (some a) = coordinateEquiv (some (a + t)) := by
  simp only [coordinateEquiv_apply, point, upper, QuotientGroup.mk'_apply,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk]
  congr 1
  simpa using upperSL_smul_vec t a 1

theorem upper_smul_none (t : F) :
    upper F t • coordinateEquiv (none : Option F) = coordinateEquiv none := by
  simp only [coordinateEquiv_apply, point, upper, QuotientGroup.mk'_apply,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk]
  congr 1
  simpa using upperSL_smul_vec t 1 0

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

set_option autoImplicit false
open scoped Matrix MatrixGroups

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

variable {F : Type*} [Field F]

/-- The determinant of the matrix with columns `v` and `w`. -/
private def detPair (v w : Fin 2 → F) : F := v 0 * w 1 - v 1 * w 0

private theorem detPair_eq_det (v w : Fin 2 → F) :
    detPair v w = (Matrix.of ![![v 0, w 0], ![v 1, w 1]]).det := by
  simp [detPair, Matrix.det_fin_two, mul_comm (v 1)]

private def detProduct (u v w : Fin 2 → F) : F :=
  detPair u v * detPair v w * detPair w u

private theorem detProduct_rescale (u v w : Fin 2 → F) (a b c : F) :
    detProduct (a • u) (b • v) (c • w) =
      (a * b * c) ^ 2 * detProduct u v w := by
  simp only [detProduct, detPair, Pi.smul_apply, smul_eq_mul]
  ring

private theorem detPair_smul (g : SL(2, F)) (v w : Fin 2 → F) :
    detPair (g • v) (g • w) = detPair v w := by
  calc
    _ = (g : Matrix (Fin 2) (Fin 2) F).det * detPair v w := by
      simp only [detPair, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    _ = _ := by rw [Matrix.SpecialLinearGroup.det_coe, one_mul]

variable [Fintype F] [DecidableEq F]

private theorem quadraticChar_detProduct_rescale (u v w : Fin 2 → F) (a b c : Fˣ) :
    quadraticChar F (detProduct (a • u) (b • v) (c • w)) =
      quadraticChar F (detProduct u v w) := by
  simp only [Units.smul_def]
  rw [detProduct_rescale, map_mul, quadraticChar_sq_one', one_mul]
  exact mul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) c.ne_zero

noncomputable def tripleSign (p q r : X F) : ℤ :=
  quadraticChar F (detProduct p.rep q.rep r.rep)

/-- The same sign is obtained from any three nonzero representatives. -/
private theorem tripleSign_mk (u v w : Fin 2 → F) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    tripleSign (Projectivization.mk F u hu) (Projectivization.mk F v hv)
      (Projectivization.mk F w hw) = quadraticChar F (detProduct u v w) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
  rw [tripleSign, ← ha, ← hb, ← hc, quadraticChar_detProduct_rescale]

private theorem tripleSign_sl (g : SL(2, F)) (p q r : X F) :
    tripleSign (g • p) (g • q) (g • r) = tripleSign p q r := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  induction r using Projectivization.ind with | h w hw =>
  simp only [Projectivization.smul_mk, tripleSign_mk, detProduct, detPair_smul]

theorem tripleSign_psl (g : PSL(2, F)) (p q r : X F) :
    tripleSign (g • p) (g • q) (g • r) = tripleSign p q r := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2, F))) g
  simpa only [QuotientGroup.mk'_apply, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    using tripleSign_sl a p q r

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

set_option autoImplicit false
open scoped Matrix MatrixGroups

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

variable {F : Type*} [Field F]

/-- The chart representatives of infinity and the affine points. -/
private def chartVector : Option F → (Fin 2 → F)
  | none => ![1, 0]
  | some a => ![a, 1]

private theorem chartVector_ne_zero (a : Option F) : chartVector a ≠ 0 := by
  intro h
  cases a with
  | none => simpa [chartVector] using congrFun h (0 : Fin 2)
  | some a => simpa [chartVector] using congrFun h (1 : Fin 2)

private theorem coordinateEquiv_eq_mk_chartVector (a : Option F) :
    coordinateEquiv a = Projectivization.mk F (chartVector a) (chartVector_ne_zero a) := by
  cases a <;> rfl

/-- The Option determinant kernel in the infinity/affine chart. -/
def chartDet : Option F → Option F → F
  | some a, some b => a - b
  | none, some _ => 1
  | some _, none => -1
  | none, none => 0

private theorem detPair_chartVector (a b : Option F) :
    detPair (chartVector a) (chartVector b) = chartDet a b := by
  cases a <;> cases b <;> simp [chartVector, detPair, chartDet]

private theorem coordinateEquiv_none_ne_some (a : F) :
    coordinateEquiv (none : Option F) ≠ coordinateEquiv (some a) := by
  intro h
  cases (coordinateEquiv (F := F)).injective h

private theorem chart_triple_pairwise_distinct {a : F} (ha : a ≠ 0) :
    coordinateEquiv (none : Option F) ≠ coordinateEquiv (some (0 : F)) ∧
    coordinateEquiv (none : Option F) ≠ coordinateEquiv (some a) ∧
    coordinateEquiv (some (0 : F)) ≠ coordinateEquiv (some a) := by
  refine ⟨coordinateEquiv_none_ne_some 0, coordinateEquiv_none_ne_some a, ?_⟩
  intro h
  exact ha (Option.some.inj ((coordinateEquiv (F := F)).injective h)).symm

private theorem sl_normalize_triple {p q r : X F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ (g : SL(2, F)) (a : F), a ≠ 0 ∧
      g • p = coordinateEquiv none ∧ g • q = coordinateEquiv (some 0) ∧
      g • r = coordinateEquiv (some a) := by
  obtain ⟨g, hp, hq⟩ :=
    (MulAction.is_two_pretransitive_iff (G := SL(2, F)) (α := X F)).mp
      inferInstance hpq (coordinateEquiv_none_ne_some (0 : F))
  obtain ⟨x, hx⟩ := (coordinateEquiv (F := F)).surjective (g • r)
  cases x with
  | none =>
      exact (hpr (smul_left_cancel g (hp.trans hx))).elim
  | some a =>
      refine ⟨g, a, ?_, hp, hq, hx.symm⟩
      rintro rfl
      exact hqr (smul_left_cancel g (hq.trans hx))

/-- The determinant-one representative of multiplication by a square. -/
def squareScalingSL (r : F) (hr : r ≠ 0) : SL(2, F) :=
  ⟨!![r, 0; 0, r⁻¹], by simp [Matrix.det_fin_two, hr]⟩

private theorem squareScalingSL_smul_vector (r : F) (hr : r ≠ 0) (a b : F) :
    squareScalingSL r hr • (![a, b] : Fin 2 → F) = ![r * a, r⁻¹ * b] := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  change (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) F) *ᵥ ![a, b] =
    ![r * a, r⁻¹ * b]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def squareScaling (r : F) (hr : r ≠ 0) : PSL(2, F) :=
  (squareScalingSL r hr : PSL(2, F))

private theorem squareScaling_smul_none (r : F) (hr : r ≠ 0) :
    squareScaling r hr • coordinateEquiv (none : Option F) = coordinateEquiv none := by
  rw [coordinateEquiv_none, squareScaling, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨r, ?_⟩
  rw [squareScalingSL_smul_vector]
  funext i
  fin_cases i <;> simp

private theorem squareScaling_smul_some (r : F) (hr : r ≠ 0) (a : F) :
    squareScaling r hr • coordinateEquiv (some a) = coordinateEquiv (some (r ^ 2 * a)) := by
  rw [coordinateEquiv_some, coordinateEquiv_some, squareScaling,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨r⁻¹, ?_⟩
  rw [squareScalingSL_smul_vector]
  funext i
  fin_cases i
  · simp [pow_two, ← mul_assoc, hr]
  · simp

variable [Fintype F] [DecidableEq F]

theorem tripleSign_chart (a b c : Option F) :
    tripleSign (coordinateEquiv a) (coordinateEquiv b) (coordinateEquiv c) =
      quadraticChar F (chartDet a b * chartDet b c * chartDet c a) := by
  simp only [coordinateEquiv_eq_mk_chartVector, tripleSign_mk, detProduct, detPair_chartVector]

private theorem tripleSign_normalized (a : F) :
    tripleSign (coordinateEquiv (none : Option F)) (coordinateEquiv (some 0))
        (coordinateEquiv (some a)) = quadraticChar F a := by
  rw [tripleSign_chart]
  simp [chartDet]

private theorem quadraticChar_eq_iff_isSquare_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    quadraticChar F a = quadraticChar F b ↔ IsSquare (b / a) := by
  rw [← quadraticChar_one_iff_isSquare (div_ne_zero hb ha)]
  have hmul : quadraticChar F (b / a) * quadraticChar F a = quadraticChar F b := by
    rw [← map_mul, div_mul_cancel₀ _ ha]
  constructor
  · intro h
    apply mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp ha)
    rw [hmul, one_mul, h]
  · intro h
    simpa only [h, one_mul] using hmul

/-- The determinant sign classifies the orbits of ordered distinct triples. -/
theorem tripleSign_eq_iff_exists_psl {p q r p' q' r' : X F}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpq' : p' ≠ q') (hpr' : p' ≠ r') (hqr' : q' ≠ r') :
    tripleSign p q r = tripleSign p' q' r' ↔
      ∃ g : PSL(2, F), g • p = p' ∧ g • q = q' ∧ g • r = r' := by
  constructor
  · intro h
    obtain ⟨g, a, ha, hp, hq, hr⟩ := sl_normalize_triple hpq hpr hqr
    obtain ⟨g', b, hb, hp', hq', hr'⟩ := sl_normalize_triple hpq' hpr' hqr'
    have hab : quadraticChar F a = quadraticChar F b := calc
      _ = tripleSign (g • p) (g • q) (g • r) := by rw [hp, hq, hr, tripleSign_normalized]
      _ = tripleSign p q r := tripleSign_sl g p q r
      _ = tripleSign p' q' r' := h
      _ = tripleSign (g' • p') (g' • q') (g' • r') := (tripleSign_sl g' p' q' r').symm
      _ = _ := by rw [hp', hq', hr', tripleSign_normalized]
    obtain ⟨s, hs⟩ := (quadraticChar_eq_iff_isSquare_div ha hb).mp hab
    have hs0 : s ≠ 0 := by
      intro h0
      exact div_ne_zero hb ha (by simpa only [h0, zero_mul] using hs)
    have hscale : s ^ 2 * a = b := by
      rw [pow_two, ← hs, div_mul_cancel₀ _ ha]
    let d := squareScaling s hs0
    refine ⟨(g' : PSL(2, F))⁻¹ * d * (g : PSL(2, F)), ?_, ?_, ?_⟩
    · simpa only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
        hp, inv_smul_eq_iff, hp', d] using squareScaling_smul_none s hs0
    · simp only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
        hq, inv_smul_eq_iff, hq', d, squareScaling_smul_some, mul_zero]
    · simp only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
        hr, inv_smul_eq_iff, hr', d, squareScaling_smul_some, hscale]
  · rintro ⟨g, hp, hq, hr⟩
    rw [← hp, ← hq, ← hr, tripleSign_psl]

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

set_option pp.funBinderTypes true
