import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges

/-! Source-family registration for the inverse rotation on edge indices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges

open _root_.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := ℕ
  State m := Fin m
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ m := Fin m
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ e => prev e) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ e => e) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (e : Fin m), next (R.readout () m e) = e

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  exact (by decide : next (0 : Fin 2) ≠ 0) (h (m := 2) 0)

def source : Registration arena (type_of% (@next_prev)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@next_prev, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_law⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨2, 0, 1, by decide⟩

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@next_prev) (Realization signature) ℕ Unit where
  unitName := `D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.next_prev.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => prev e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges
