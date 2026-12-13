import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture

open _root_.D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : Exponent} {q : ℝ}, 0 < q → q ≤ 1 → p.AtLeast q →
    ∃ c : ℝ, 0 < c ∧ ∀ N n : ℕ, 1 ≤ n → n ≤ N ^ 2 →
      R.readout () () (c * (max 1 ((N ^ 2 - n + 1 : ℕ) / (N : ℝ))) ^
        (1 / q - p.reciprocal)) (kolmogorovNumber N n p q)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, _, hc⟩ := @h .infty 1 (by norm_num) le_rfl trivial
  exact hc 1 1 le_rfl (by norm_num)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

def sourceRegistration : Registration arena (type_of% @conjecture_one_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_one_five, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@conjecture_one_five) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture.conjecture_one_five.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev sharpArena : Arena where
  signature := signature
  Law R := ∀ {N n : ℕ}, 0 < N → 0 < n → n ≤ N ^ 2 →
    ∀ {q : ℝ}, 0 < q → q ≤ 1 → ∀ {p : Exponent}, p.AtLeast q →
      let m : ℕ := N ^ 2 - n + 1
      R.readout () () (dyadicFactor m m / coverConstant q p *
        (max 1 ((m : ℝ) / N)) ^ (1 / q - p.reciprocal)) (kolmogorovNumber N n p q)

private theorem sharp_rejected_law : ¬ sharpArena.Law rejected := by
  intro h
  exact @h 1 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num) le_rfl .infty trivial

def sharpSourceRegistration : Registration sharpArena (type_of% @prochno_strzelecki_lower_dyadic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prochno_strzelecki_lower_dyadic, rejected, sharp_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity sharpArena.Law actual rejected sharp_rejected_law
  dependence := dependence

def sharpRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@prochno_strzelecki_lower_dyadic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture.prochno_strzelecki_lower_dyadic.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture.sharpSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
