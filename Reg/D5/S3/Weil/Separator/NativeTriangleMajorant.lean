import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.NativeTriangleMajorant

/-! The observed family is the native weight of the same smooth source. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Weil.Separator.NativeTriangleMajorant

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions _root_.D5.S3.Weil.PrimePoleTerms
open _root_.D5.S3.Weil.Separator.InertTriangleTailObstruction
open _root_.D5.S3.Weil.Separator.NativeTriangleMajorant
open Finset

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => WeilTestFunction) (fun _ => ℕ → ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ f => nativePrimeWeight f) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (N p r : ℕ)
    (hN : 1 ≤ N) (hp : p.Prime)
    (hwp : 0 < w p) (hwpsq : w (p ^ 2) = 0),
    let A := ∑ n ∈ Icc (N + 1) (r - 1), w n * (n : ℝ)⁻¹
    let D := ∑ n ∈ Icc (N + 1) (r - 1), w n
    D - p * A < 0 → 0 < D - p * A + w r * (1 - (p : ℝ) / r) →
    let θ := -(D - p * A) / (w r * (1 - (p : ℝ) / r))
    let μ := (p : ℝ) * (A + θ * w r / r)
    let κ := min θ (1 - θ)
    ∃ (f : WeilTestFunction) (m : ℝ), 0 < m ∧
      (∀ x : ℝ, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      (∀ n : ℕ, 2 ≤ n → R.readout () () f n = if n = p ^ 2 then m / p else 0) ∧
      (∀ n : ℕ, 2 ≤ n → squareRepair f n =
        (if n = p ^ 2 then m / p else 0) + (if n = p then m / p else 0)) ∧
      (primeTerm (convolutionSquare f)).re = 2 * Real.log p * (m / p) ∧
      0 < μ ∧ 0 < κ ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        ((∀ n : ℕ, N < n → 0 < w n → squareRepair f n ≤ triangleMixture a z n) ↔
          m / p ≤ triangleMixture a z p)) ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        μ * triangleMixture a z p + w r * κ *
          (∑ i, if (p : ℝ) < z i then a i * |(z i)⁻¹ - (r : ℝ)⁻¹| else 0) ≤
          ∑ i, a i * tailCost w N (z i)) ∧
      (∀ (k : ℕ) (a z : Fin k → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 < z i) →
        m / p ≤ triangleMixture a z p →
        (∑ i, a i * tailCost w N (z i)) = μ * (m / p) →
        triangleMixture a z p = m / p ∧
          ∀ i, 0 < a i → (p : ℝ) < z i → z i = r) ∧
      ∃ a : ℝ, 0 < a ∧ a * max ((p : ℝ)⁻¹ - (r : ℝ)⁻¹) 0 = m / p ∧
        a * tailCost w N r = μ * (m / p)

private def zeroSource : WeilTestFunction where
  toFun _ := 0
  contDiff' := contDiff_const
  hasCompactSupport' := HasCompactSupport.zero
  even' _ := rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let w : ℕ → ℝ := fun n => if n = 2 then 2 else if n = 3 then 1 else if n = 5 then 10 else 0
  have hw : ∀ n, 0 ≤ w n := by intro n; dsimp [w]; split_ifs <;> norm_num
  have H := h w hw 1 3 5 (by norm_num) (by decide)
    (by norm_num [w]) (by norm_num [w])
  obtain ⟨f, m, _hm, _hf, hs, _⟩ := H
    (by norm_num [w, Finset.sum_Icc_succ_top])
    (by norm_num [w, Finset.sum_Icc_succ_top])
  have he := hs 10 (by norm_num)
  norm_num [rejected, realize] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨f, m, hm, _hf, hw, _⟩ := native_square_repair_triangle_tail_obstruction
    3 2 0 (by decide) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(), zeroSource, f, ?_⟩
  intro he
  have he' := congrFun he 9
  have hz : nativePrimeWeight zeroSource 9 = 0 := by
    unfold nativePrimeWeight
    rw [convolutionSquare_apply]
    change (∫ _ : ℝ, (0 : ℂ) * starRingEnd ℂ 0).re / Real.sqrt 9 = 0
    simp
  have hv := hw 9 (by norm_num)
  norm_num [actual, realize, hz] at he' hv
  linarith

def family : Registration arena (type_of% @native_majorant_cost_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_majorant_cost_stability, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_majorant_cost_stability) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Separator.NativeTriangleMajorant.native_majorant_cost_stability.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.NativeTriangleMajorant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => nativePrimeWeight f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.NativeTriangleMajorant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit
end Reg.D5.S3.Weil.Separator.NativeTriangleMajorant
