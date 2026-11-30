import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Congruence.RationalTangentPanel
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Congruence.RationalTangentPanel

open _root_.D5.S3.Arith.Congruence.RationalTangentPanel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support


abbrev sig := SingleDependentReadout.signature ℕ (fun n => Fin n → ℕ) (fun _ => ℤ)

def actual : Realization sig :=
  realize sig (fun _ _ w => panelCount w) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) (r : ℕ) (_hr : 0<r)
    (_circle : ∀ i, (a i)^2+(b i)^2=(r:ℤ)^2)
    (_re : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).1=0)
    (_im : ∑ i, (w i:ℤ)*(harmonic (a i) (b i)).2=0),
    (2304:ℤ) ∣ V.readout () n w ∧
    (let weights : Fin 3 → ℕ := ![1054,625,625]
     let x : Fin 3 → ℤ := ![5,3,3]
     let y : Fin 3 → ℤ := ![0,4,-4]
     (∑ i, weights i)=2304 ∧ (∀ i, (x i)^2+(y i)^2=5^2) ∧
       (∑ i, (weights i:ℤ)*(harmonic (x i) (y i)).1)=0 ∧
       (∑ i, (weights i:ℤ)*(harmonic (x i) (y i)).2)=0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h (n := 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 (by decide)
    (by intro i; norm_num) (by simp) (by simp)).1
  change (2304 : ℤ) ∣ 1 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨1,(fun _ => 0),(fun _ => 1),?_⟩
  change panelCount (fun _ : Fin 1 => 0) ≠ panelCount (fun _ : Fin 1 => 1)
  norm_num [panelCount]

def evidence : Registration arena (type_of% @sharp_panel_size) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_panel_size, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def panelRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_panel_size) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.RationalTangentPanel.sharp_panel_size.audit
  realizationName := `Reg.D5.S3.Arith.Congruence.RationalTangentPanel.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ w => panelCount w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.RationalTangentPanel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms panelRegistration

end Reg.D5.S3.Arith.Congruence.RationalTangentPanel
