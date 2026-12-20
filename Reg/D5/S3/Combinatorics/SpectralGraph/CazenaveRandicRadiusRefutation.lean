import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation
open D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := SimpleGraph (Fin (551879 + 2))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ∞
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ G => G.radius) (fun e => nomatch e)

/-- Replace the radius reading at the exact witness by the complete graph's radius. -/
def intervention : Realization signature :=
  realize signature (fun _ _ _ => (⊤ : SimpleGraph (Fin (551879 + 2))).radius)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := finTree.IsTree ∧ r.readout () () finTree = 4 ∧ adjEig finTree 0 = 9

theorem complete_radius : (⊤ : SimpleGraph (Fin (551879 + 2))).radius = 1 :=
  SimpleGraph.radius_top

theorem intervention_rejected : ¬ arena.Law intervention := by
  intro h
  have hr : (⊤ : SimpleGraph (Fin (551879 + 2))).radius = 4 := h.2.1
  rw [complete_radius] at hr
  norm_num at hr

theorem radius_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), finTree, ⊤, ?_⟩
  change finTree.radius ≠ (⊤ : SimpleGraph (Fin (551879 + 2))).radius
  rw [finTree_properties.2.1, complete_radius]
  norm_num

def source_registration : Registration arena (type_of% finTree_properties) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finTree_properties, intervention, intervention_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨intervention, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
        intervention_rejected⟩
    · intro e
      exact nomatch e
  dependence := radius_dependence

def finTree_properties_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      finTree_properties (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation.finTree_properties_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.radius) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation
