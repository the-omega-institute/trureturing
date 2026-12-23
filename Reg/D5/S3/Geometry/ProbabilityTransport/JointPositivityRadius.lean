import D5.S3.Geometry.ProbabilityTransport.JointPositivityRadius
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The automatic positivity criterion detects a change in the comparison budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointPositivityRadius

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
open _root_.CostTransport.JointPositivityRadius

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (S : Finset ℝ) (h : ℝ → ℝ) {ρ : ℝ} (_hρ : 0 ≤ ρ),
    (∀ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 → (∑ x ∈ S, x*u x) = 0 →
      (∑ x ∈ S, |u x|) ≤ ρ → ∀ i ∈ S, 0 ≤ h i+u i) ↔
      ∀ i ∈ S, O.readout () () ρ*siteDepletion S i ≤ h i

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro law
  let S : Finset ℝ := {1,2,3}
  have h := law S (fun _ => 0) (ρ := 0) le_rfl
  have hFeasible : ∀ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 → (∑ x ∈ S, x*u x) = 0 →
      (∑ x ∈ S, |u x|) ≤ 0 → ∀ i ∈ S, 0 ≤ u i := by
    intro u _ _ hBudget i hi
    have h := Finset.single_le_sum (f := fun x => |u x|) (fun x _ => abs_nonneg (u x)) hi
    linarith only [le_abs_self (-(u i)), abs_neg (u i), h.trans hBudget]
  have hS : (2 : ℝ) ∈ S := by simp [S]
  have hCoef : siteDepletion S 2 = 1/2 := by
    unfold siteDepletion
    dsimp only
    have hRest : S.erase (2 : ℝ) = {1,3} := by ext w; simp [S]; grind
    simp [hRest]
    norm_num
  have hBad := h.mp (by simpa using hFeasible) 2 hS
  norm_num [rejected, realize, hCoef] at hBad

def family : Registration arena (type_of% @automatic_positivity_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@automatic_positivity_iff,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(),0,1,zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@automatic_positivity_iff) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointPositivityRadius.automatic_positivity_iff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointPositivityRadius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointPositivityRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointPositivityRadius
