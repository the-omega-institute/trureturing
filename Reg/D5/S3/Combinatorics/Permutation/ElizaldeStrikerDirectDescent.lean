import D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The source descent-position observation on linear extensions. -/

namespace Reg.D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent

open _root_.D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u
set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature : Signature where
  Params := Σ (P : Type u) (po : PartialOrder P) (n : ℕ), @Extension P po n
  State p := @Extension p.1 p.2.1 p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Fin (p.2.2.1 - 1))
  Anchor := Empty
  finiteAnchor := inferInstance

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {P : Type u} [po : PartialOrder P] {n : ℕ} (u v t : Extension P n),
    descentPositions v (directBijection u v t) = R.readout () ⟨P, po, n, u⟩ t ∧
    (n ≤ 1 → directBijection u v = Equiv.refl _)

private structure Two : Type u where
  index : Fin 2

private instance antichain : PartialOrder Two.{u} where
  le := Eq
  lt := fun _ _ => False
  le_refl := Eq.refl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
  lt_iff_le_not_ge := by
    intro a b
    exact ⟨False.elim, fun ⟨h, hne⟩ => hne h.symm⟩

private def ordered : Extension Two.{u} 2 where
  rank := ⟨Two.index, Two.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩
  monotone := fun _ _ h => le_of_eq (congrArg Two.index h)

private def reversed : Extension Two.{u} 2 where
  rank := ordered.rank.trans (Equiv.swap 0 1)
  monotone := fun _ _ h => le_of_eq (congrArg ((Equiv.swap 0 1) ∘ Two.index) h)

private theorem descent_ordered :
    descentPositions (ordered : Extension Two.{u} 2) ordered = ∅ := by
  decide

private theorem descent_reversed :
    descentPositions (ordered : Extension Two.{u} 2) reversed ≠ ∅ := by
  decide

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hb := (@h Two.{u} antichain 2 ordered ordered reversed).1
  exact descent_reversed ((direct_transport ordered ordered reversed).1.symm.trans hb)

private theorem dependence : ObservationalDependence signature.{u}
    (realize signature.{u}
      (fun _ p t => @descentPositions p.1 p.2.1 p.2.2.1 p.2.2.2 t) (fun e => nomatch e)) := by
  intro i
  refine ⟨⟨Two.{u}, antichain, 2, ordered⟩, ordered, reversed, ?_⟩
  exact fun h => descent_reversed.{u} (h.symm.trans descent_ordered.{u})

def family : Registration arena.{u} (type_of% @direct_transport.{u}) where
  actual := realize signature.{u}
    (fun _ p t => @descentPositions p.1 p.2.1 p.2.2.1 p.2.2.2 t) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@direct_transport.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@direct_transport.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent.unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature.{u}
      (fun _ p t => @descentPositions p.1 p.2.1 p.2.2.1 p.2.2.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent
