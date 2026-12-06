import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilRightCertificate
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

namespace Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate

namespace FiniteCap

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ i x => chebyshevPartial i x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {i : ℕ} {x : ℝ}, 2 ≤ i → i < 90 → 3 / 4 ≤ x → x ≤ 1 →
    (71 : ℝ) / 100 ≤ R.readout () i x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (i := 2) (x := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, (3 / 4 : ℝ), 1, ?_⟩
  norm_num [actual, realize, chebyshevPartial, Finset.sum_range_succ,
    Chebyshev.U_zero, Chebyshev.U_one]

def family : Registration arena (type_of% (@chebyshevPartial_ge_right_finite)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chebyshevPartial_ge_right_finite, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@chebyshevPartial_ge_right_finite) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate.FiniteCap.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate.FiniteCap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ i x => chebyshevPartial i x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilRightCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteCap

namespace Endpoint

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => (Q p.1 p.2).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {α x : ℝ} {n : ℕ}, 3 ≤ n → 1 < α → α ≤ 2 → 3 / 4 ≤ x → x ≤ 1 →
    (Q α n).eval (-1) ≤ R.readout () ⟨α, n⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (α := 2) (x := 1) (n := 3)
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
  change (Q 2 3).eval (-1) ≤ (Q 2 3).eval (-1) - 1 at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨(3 / 2 : ℝ), 3⟩, (3 / 4 : ℝ), 1, ?_⟩
  intro he
  change (Q (3 / 2) 3).eval (3 / 4) = (Q (3 / 2) 3).eval 1 at he
  have h₀ := cubic_difference (α := (3 / 2 : ℝ)) (by norm_num) (3 / 4)
  have h₁ := cubic_difference (α := (3 / 2 : ℝ)) (by norm_num) 1
  norm_num at h₀ h₁
  linarith

def family : Registration arena (type_of% (@endpoint_minimum_right)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_minimum_right, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpoint_minimum_right) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate.Endpoint.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate.Endpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (Q p.1 p.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilRightCertificate
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint

end Reg.D5.S3.Analytic.Polynomial.DencilRightCertificate
