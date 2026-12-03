import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningFixedCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The dimension-dependent observation is the least winning horizon. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningFixedCapacity

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ k n => burningTime k n) (fun anchor => nomatch anchor)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n k : ℕ}, 2 ≤ k → 4 * k + 5 ≤ n → r.readout () k n = n - 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h (n := 13) (k := 2) (by decide) (by decide)
  change (0 : ℕ) = _ at bad
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 13, 14, ?_⟩
  change burningTime 2 13 ≠ burningTime 2 14
  rw [fixed_k_burning_time_eq (k := 2) (by decide) (by decide),
    fixed_k_burning_time_eq (k := 2) (by decide) (by decide)]
  decide

noncomputable def evidence : Registration arena (type_of% @fixed_k_burning_time_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_k_burning_time_eq, erased, erased_fails⟩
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
    (@fixed_k_burning_time_eq) (Realization signature) Unit Unit where
  unitName := .str ``fixed_k_burning_time_eq "__information_unit"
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
    (fun _ k n => burningTime k n) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningFixedCapacity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningFixedCapacity
