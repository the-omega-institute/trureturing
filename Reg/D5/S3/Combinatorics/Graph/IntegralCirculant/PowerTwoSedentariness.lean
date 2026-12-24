import D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The divisor of the antipodal connection class in the sedentariness criterion. -/

namespace Reg.D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness

open _root_.D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
open _root_.D5.S3.Quantum.Dynamics.CompleteGraphProducts (SedentaryAt amplitude)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 2 ^ k / 2) (fun e => nomatch e)

private def replaced : Realization signature :=
  realize signature (fun _ _ k => 2 ^ k / 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 2 ≤ k → ∀ (D : Finset ℕ)
    (hD : D ⊆ (2 ^ k).properDivisors) (u : ZMod (2 ^ k)),
    let G := gcdGraph (2 ^ k) D hD
    let agree := (R.readout () () k ∈ D ↔ 2 ^ k / 4 ∈ D)
    (SedentaryAt G u ↔ agree) ∧
    (agree → ∀ t : ℝ, (1 : ℝ) / 2 ≤ ‖amplitude G u t‖) ∧
    (¬ agree → amplitude G u (Real.pi / 2) = 0)

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro h
  let D : Finset ℕ := {1}
  have hd : D ⊆ (2 ^ 2).properDivisors := by decide
  have hz := (classify 2 (by decide) D hd 0).2.2 (by decide)
  have hf := (h 2 (by decide) D hd 0).2.1 (by exact Iff.rfl) (Real.pi / 2)
  rw [hz, norm_zero] at hf
  norm_num at hf

def antipodalFamily : Registration arena (type_of% classify) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨classify, replaced, replaced_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ replaced_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 2, 3, by norm_num [actual, realize]⟩

def antipodalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    classify (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``classify "__information_unit"
  realizationName := ``antipodalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨antipodalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => 2 ^ k / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
