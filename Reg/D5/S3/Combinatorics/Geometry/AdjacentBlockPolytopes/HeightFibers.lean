import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers

/-! Source-family registration for stars and bars on actual bounded height fibers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers

open _root_.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := ℕ × ℕ
  State p := Fin (p.2 + 1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p s => heightWeight p.1 s.val) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a H : ℕ} (_ha : 0 < a) (s : Fin (H + 1)),
    Fintype.card {x : BoundedBlock a H // height x = s} = R.readout () (a, H) s

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  have hz := h (a := 1) (H := 0) (by decide) 0
  rw [card_heightFiber (by decide : 0 < 1)] at hz
  exact (by decide : heightWeight 1 0 ≠ 0) hz

def source : Registration arena (type_of% (@card_heightFiber)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_heightFiber, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_law⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨(2, 1), 0, 1, ?_⟩
    exact (by decide : heightWeight 2 0 ≠ heightWeight 2 1)

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@card_heightFiber) (Realization signature) (ℕ × ℕ) Unit where
  unitName := `D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.card_heightFiber.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => heightWeight p.1 s.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers
