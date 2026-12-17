import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
open scoped Matrix

noncomputable section
universe u

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, (ι → ℝ)

abbrev signature : Signature where
  Params := Params.{u}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x =>
    letI : Fintype p.1 := p.2.1
    p.2.2 ⬝ᵥ x) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law readout := ∀ {ι : Type u} [inst : Fintype ι] (a b : ι → ℝ) (s c : ℝ),
    (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ readout.readout () ⟨ι, inst, b⟩ x = s ∧
      a ⬝ᵥ x < c) ↔ signedAngleCriterion s c b a

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hcrit : signedAngleCriterion (ι := ULift.{u} Unit) 1 1 (fun _ => 1) (fun _ => 0) := by
    apply (exists_positive_iff _ _ _ _).1
    exact ⟨fun _ => 1, fun _ => zero_lt_one, by simp [dotProduct], by simp⟩
  obtain ⟨x, _, hx, _⟩ := (h (ι := ULift.{u} Unit) (fun _ => 0) (fun _ => 1) 1 1).2 hcrit
  exact zero_ne_one hx

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Unit, inferInstance, fun _ => 1⟩, fun _ => 0, fun _ => 1, ?_⟩
  simp [actual, realize, dotProduct]

def family : Registration arena.{u} (type_of% (@exists_positive_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_positive_iff.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_positive_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes.exists_positive_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI : Fintype p.1 := p.2.1
    p.2.2 ⬝ᵥ x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
                    "arg", "body", "arg", "fn", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
