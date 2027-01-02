import D5.S3.QuadraticForms.RationalTriangleExcess
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S3.QuadraticForms.RationalTriangleExcess

open _root_.D5.S3.QuadraticForms.RationalTriangleExcess
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

/-- The state is a candidate value of the triangle excess; the readout returns it. -/
private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

/-- The readout that replaces every candidate by the constant `-1`. -/
private def minusOne : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℚ) ≠ 1
  norm_num

private abbrev twoArena : Arena where
  signature := signature
  Law R := excessValues 3 = {t | ∃ r : ℚ, R.readout () () t = r ^ 2}

private theorem two_rejected : ¬ twoArena.Law minusOne := by
  intro h
  change excessValues 3 = {t | ∃ r : ℚ, (-1 : ℚ) = r ^ 2} at h
  have h0 : (0 : ℚ) ∈ excessValues 3 := excessValues_three ▸ ⟨0, by norm_num⟩
  rw [h] at h0
  obtain ⟨r, hr⟩ := h0
  linarith [sq_nonneg r]

def twoFamily : Registration twoArena (type_of% @excessValues_three) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@excessValues_three, minusOne, two_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ two_rejected
  dependence := depends

def twoRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@excessValues_three) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.RationalTriangleExcess.excessValues_three.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.RationalTriangleExcess.twoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨twoArena⟩
  objectArena := .source ⟨twoArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoArena ⟨twoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.RationalTriangleExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev middleArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 4 ≤ n → n ≤ 5 →
    excessValues n = {t | ∃ r s u : ℚ, R.readout () () t = r ^ 2 + s ^ 2 + u ^ 2}

private theorem middle_rejected : ¬ middleArena.Law minusOne := by
  intro h
  have h4 : excessValues 4 = {t | ∃ r s u : ℚ, (-1 : ℚ) = r ^ 2 + s ^ 2 + u ^ 2} :=
    h (n := 4) le_rfl (by norm_num)
  have h0 : (0 : ℚ) ∈ excessValues 4 :=
    excessValues_of_four_le_of_le_five (n := 4) le_rfl (by norm_num) ▸ ⟨0, 0, 0, by norm_num⟩
  rw [h4] at h0
  obtain ⟨r, s, u, hr⟩ := h0
  linarith [sq_nonneg r, sq_nonneg s, sq_nonneg u]

def middleFamily : Registration middleArena (type_of% @excessValues_of_four_le_of_le_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@excessValues_of_four_le_of_le_five, minusOne, middle_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ middle_rejected
  dependence := depends

def middleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@excessValues_of_four_le_of_le_five) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.RationalTriangleExcess.excessValues_of_four_le_of_le_five.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.RationalTriangleExcess.middleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨middleArena⟩
  objectArena := .source ⟨middleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source middleArena ⟨middleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.RationalTriangleExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev highArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 6 ≤ n → excessValues n = {t | 0 ≤ R.readout () () t}

private theorem high_rejected : ¬ highArena.Law minusOne := by
  intro h
  have h6 : excessValues 6 = {_t | (0 : ℚ) ≤ -1} := h (n := 6) le_rfl
  have h0 : (0 : ℚ) ∈ excessValues 6 :=
    excessValues_of_six_le (n := 6) le_rfl ▸ le_refl (0 : ℚ)
  rw [h6] at h0
  have h1 : (0 : ℚ) ≤ -1 := h0
  linarith

def highFamily : Registration highArena (type_of% @excessValues_of_six_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@excessValues_of_six_le, minusOne, high_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ high_rejected
  dependence := depends

def highRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@excessValues_of_six_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.RationalTriangleExcess.excessValues_of_six_le.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.RationalTriangleExcess.highFamily
  realizationSource := none
  generated := false
  arena := .source ⟨highArena⟩
  objectArena := .source ⟨highArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source highArena ⟨highFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.RationalTriangleExcess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.RationalTriangleExcess
