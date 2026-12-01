import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The dimension-dependent observation is the least winning horizon. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => burningTime n) (fun anchor => nomatch anchor)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, 2 ≤ n → n ≤ 6 → r.readout () () n = n

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : (0 : ℕ) = 2 := h 2 (by decide) (by decide)
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change burningTime 2 ≠ burningTime 3
  rw [burning_time_eq 2 (by decide) (by decide), burning_time_eq 3 (by decide) (by decide)]
  decide

noncomputable def evidence : Registration arena (type_of% burning_time_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨burning_time_eq, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    burning_time_eq (Realization signature) Unit Unit where
  unitName := .str ``burning_time_eq "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => burningTime n) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
