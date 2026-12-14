import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.LegendreCenteredMultiplication
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the normalized recurrence and occupied determinant. -/

noncomputable section

open LeanInformationAudit
open scoped BigOperators
open _root_.D5.S3.Analytic.LegendreCenteredMultiplication
open _root_.D5.S3.Analytic.PolynomialL2Derivative (legendreC weight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.LegendreCenteredMultiplication

private theorem mode_zero (v : ℝ) : mode 0 1 0 v = 1 := by
  norm_num [mode, weight, legendreC, Polynomial.shiftedLegendre, Finset.sum_range_succ]

private theorem mode_one (v : ℝ) : mode 0 1 1 v = (↑(Real.sqrt 3) : ℂ) * (2 * (v : ℂ)) := by
  norm_num [mode, weight, legendreC, Polynomial.shiftedLegendre, Finset.sum_range_succ]
  ring

private theorem mode_one_ne : mode 0 1 1 0 ≠ mode 0 1 1 1 := by
  rw [mode_one, mode_one]
  have hs : (↑(Real.sqrt 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, ne_comm] using
    mul_ne_zero hs (by norm_num : (2 : ℂ) ≠ 0)

namespace Recurrence

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p v => mode p.1 p.2.1 p.2.2 v) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (c h : ℝ), 0 < h → ∀ (j : ℕ) (v : ℝ),
    ((v - c : ℝ) : ℂ) * R.readout () ⟨c, ⟨h, j⟩⟩ v =
      (↑(h * coupling (j + 1)) : ℂ) * mode c h (j + 1) v +
        (↑(h * coupling j) : ℂ) * mode c h (j - 1) v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro H
  have h₁ := centered_mul_mode 0 1 (by norm_num) 1 1
  have h₂ := H 0 1 (by norm_num) 1 1
  have hz : mode 0 1 1 1 = 0 := by
    rw [← h₂] at h₁
    simpa [rejected, realize] using h₁
  exact mode_one_ne (by simpa [mode_one] using hz.symm)

def family : Registration arena (type_of% @centered_mul_mode) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_mul_mode, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨⟨0, ⟨1, 1⟩⟩, (0 : ℝ), (1 : ℝ), mode_one_ne⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@centered_mul_mode) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.LegendreCenteredMultiplication.Recurrence.unit
  realizationName := `Reg.D5.S3.Analytic.LegendreCenteredMultiplication.Recurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => mode p.1 p.2.1 p.2.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.LegendreCenteredMultiplication
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recurrence

namespace Occupied

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, ℕ) (fun p => Fin (p.2.2 + 1) → ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p v => (occupiedMatrix p.1 p.2.1 v).det) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (c h : ℝ), 0 < h → ∀ (k : ℕ) (v : Fin (k + 1) → ℝ),
    (∑ i, ((v i - c : ℝ) : ℂ)) * R.readout () ⟨c, ⟨h, k⟩⟩ v =
      (↑(h * coupling (k + 1)) : ℂ) *
        ((occupiedMatrix c h v).updateCol (Fin.last k) (fun i => mode c h (k + 1) (v i))).det

private theorem rejected_law : ¬ arena.Law rejected := by
  intro H
  have h₁ := centered_sum_mul_det 0 1 (by norm_num) 0 (fun _ => 1)
  have h₂ := H 0 1 (by norm_num) 0 (fun _ => 1)
  rw [← h₂] at h₁
  simp [rejected, realize, Matrix.det_fin_one, occupiedMatrix, mode_zero] at h₁

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, ⟨1, 1⟩⟩, ![0, 0], ![0, 1], ?_⟩
  change (occupiedMatrix 0 1 ![0, 0]).det ≠ (occupiedMatrix 0 1 ![0, 1]).det
  simp [Matrix.det_fin_two, occupiedMatrix, mode_zero]
  exact fun he => mode_one_ne (sub_eq_zero.mp he.symm).symm

def family : Registration arena (type_of% @centered_sum_mul_det) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_sum_mul_det, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@centered_sum_mul_det) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.LegendreCenteredMultiplication.Occupied.unit
  realizationName := `Reg.D5.S3.Analytic.LegendreCenteredMultiplication.Occupied.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => (occupiedMatrix p.1 p.2.1 v).det)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.LegendreCenteredMultiplication
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Occupied

end Reg.D5.S3.Analytic.LegendreCenteredMultiplication
