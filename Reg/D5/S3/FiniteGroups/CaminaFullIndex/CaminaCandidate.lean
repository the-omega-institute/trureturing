import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate
import Reg.Support.DependentFamily

set_option autoImplicit false

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Camina.Counterexample
noncomputable section

namespace Reg.D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate.sigma_apply

abbrev signature : Signature where
  Params := Unit
  State _ := Field64
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Field64
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => sigma x) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ x : Field64, r.readout () () x = x ^ 4

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := h 1
  change (0 : Field64) = 1 ^ 4 at h1
  exact zero_ne_one (h1.trans (one_pow _))

def family : Registration arena (type_of% sigma_apply) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sigma_apply, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change sigma 0 ≠ sigma 1
    exact fun h => zero_ne_one (sigma.injective h)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    sigma_apply (Realization signature) Unit Unit where
  unitName := `Camina.Counterexample.sigma_apply.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate.sigma_apply.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate.sigma_apply
