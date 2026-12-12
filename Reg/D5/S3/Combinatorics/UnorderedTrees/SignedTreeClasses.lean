import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses

/-! Observe the unordered code of a signed presentation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def signature : Signature where
  Params := Σ h : ℕ, SignedTree h
  State p := SignedTree p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := TreeClass p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def arena : Arena where
  signature := signature
  Law R := ∀ h x y,
    toClass h x = R.readout () ⟨h, x⟩ y ↔ Relation.ReflTransGen (LocalStep h) x y

private def rejected : Realization signature :=
  realize signature (fun _ p _ => toClass p.1 p.2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let leaf : SignedTree 1 := ([], [])
  let alone : SignedTree 2 := ([], [])
  let withChild : SignedTree 2 := ([leaf], [])
  have same := (toClass_eq_iff_moves 2 alone withChild).mpr ((law 2 alone withChild).mp rfl)
  change Sym2.mk (0 : Multiset (TreeClass 1)) 0 =
    Sym2.mk ({toClass 1 leaf} : Multiset (TreeClass 1)) 0 at same
  simp at same

def familyRegistration : Registration arena (type_of% (@toClass_eq_iff_moves)) where
  actual := realize signature (fun _ p y => toClass p.1 y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨toClass_eq_iff_moves, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let leaf : SignedTree 1 := ([], [])
    let alone : SignedTree 2 := ([], [])
    let withChild : SignedTree 2 := ([leaf], [])
    refine ⟨⟨2, alone⟩, alone, withChild, ?_⟩
    intro same
    change Sym2.mk (0 : Multiset (TreeClass 1)) 0 =
      Sym2.mk ({toClass 1 leaf} : Multiset (TreeClass 1)) 0 at same
    simp at same

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@toClass_eq_iff_moves) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses.toClass_eq_iff_moves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y => toClass p.1 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
