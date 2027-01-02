import D5.S3.Analysis.TwoOrthonormalSplittings
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Analysis.TwoOrthonormalSplittings

open _root_.D5.S3.Analysis.TwoOrthonormalSplittings
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => c) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

private abbrev splittingArena : Arena where
  signature := signature
  Law R := ∀ {φ₁ φ₂ : ℝ → ℝ} {c s : ℝ},
    R.readout () () c ≠ 0 → s ≠ 0 → Measurable φ₁ → Measurable φ₂ →
    ((∃ ψ₁ ψ₂ : ℝ → ℝ, ∀ x y, φ₁ x + φ₂ y = ψ₁ (c * x - s * y) + ψ₂ (s * x + c * y)) ↔
      ∃ k p q d : ℝ, ∀ x y, φ₁ x + φ₂ y = k * (x ^ 2 + y ^ 2) + p * x + q * y + d)

/-- For `c = 0` the cube `x ^ 3` is a sum over both bases. -/
private theorem splitting_rejected : ¬ splittingArena.Law one := by
  intro h
  obtain ⟨k, p, q, d, e⟩ := (h (φ₁ := fun x => x ^ 3) (φ₂ := fun _ => 0) (c := 0) (s := 1)
    (one_ne_zero (α := ℝ)) one_ne_zero (by fun_prop) (by fun_prop)).mp
    ⟨fun _ => 0, fun x => x ^ 3, fun x y => by simp⟩
  have e₀ := e 0 0
  have e₁ := e 1 0
  have e₂ := e (-1) 0
  have e₃ := e 2 0
  norm_num at e₀ e₁ e₂ e₃
  linarith

private abbrev rotationArena : Arena where
  signature := signature
  Law R := ∀ {f : ℝ → ℝ} {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
    R.readout () () c ≠ 0 → s ≠ 0 → (Measurable fun x => f |x|) →
    ((∀ x y, f |c * x - s * y| + f |s * x + c * y| = f |x| + f |y|) ↔
      ∃ k d : ℝ, ∀ t, 0 ≤ t → f t = k * t ^ 2 + d)

/-- A quarter turn leaves the sum of cubes `|x| ^ 3 + |y| ^ 3` unchanged. -/
private theorem rotation_rejected : ¬ rotationArena.Law one := by
  intro h
  obtain ⟨k, d, e⟩ := (h (f := fun x => x ^ 3) (c := 0) (s := 1) (by norm_num)
    (one_ne_zero (α := ℝ)) one_ne_zero (by fun_prop)).mp
    (fun x y => by simp [add_comm])
  have e₀ := e 0 le_rfl
  have e₁ := e 1 zero_le_one
  have e₂ := e 2 zero_le_two
  norm_num at e₀ e₁ e₂
  linarith

def splittingFamily : Registration splittingArena
    (type_of% @two_splittings_iff_sq_add_affine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_splittings_iff_sq_add_affine, one, splitting_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ splitting_rejected
  dependence := depends

def splittingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_splittings_iff_sq_add_affine) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.TwoOrthonormalSplittings.two_splittings_iff_sq_add_affine.__information_unit
  realizationName := `Reg.D5.S3.Analysis.TwoOrthonormalSplittings.splittingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨splittingArena⟩
  objectArena := .source ⟨splittingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source splittingArena ⟨splittingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.TwoOrthonormalSplittings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rotationFamily : Registration rotationArena
    (type_of% @abs_sum_rotation_invariant_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@abs_sum_rotation_invariant_iff, one, rotation_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rotation_rejected
  dependence := depends

def rotationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@abs_sum_rotation_invariant_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.TwoOrthonormalSplittings.abs_sum_rotation_invariant_iff.__information_unit
  realizationName := `Reg.D5.S3.Analysis.TwoOrthonormalSplittings.rotationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rotationArena⟩
  objectArena := .source ⟨rotationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotationArena ⟨rotationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.TwoOrthonormalSplittings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analysis.TwoOrthonormalSplittings
