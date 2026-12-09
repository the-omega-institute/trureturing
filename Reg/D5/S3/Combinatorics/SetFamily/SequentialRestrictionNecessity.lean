import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
import Reg.Support.DependentFamily

/-! Observe both original predicates over the complete ambient/family telescope. -/

namespace Reg.D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
open _root_.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

abbrev signature : Signature where
  Params := Type u
  State V := Set (Set V)
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun i V H => if i then FiniteConnectedCoverProperty H
    else UniversalSequentialPreservation.{u, v} H) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun i _ _ => if i then True else False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (V : Type u) (H : Set (Set V)), R.readout false V H ↔ R.readout true V H

private theorem empty_cover (V : Type u) : FiniteConnectedCoverProperty (∅ : Set (Set V)) := by
  intro S hS hne
  obtain ⟨A, hA⟩ := hne
  exact (hS A hA).elim

private def triangleScope (i : ℕ) : Set (ULift.{u} (Fin 3)) :=
  {x | x.down.val ≠ (i + 1) % 3}

private def trianglePoint (i : ℕ) : ULift.{u} (Fin 3) :=
  ⟨⟨i % 3, Nat.mod_lt i (by decide)⟩⟩

private theorem triangle_cycle : WeakGammaCycle (Set.univ : Set (Set (ULift.{u} (Fin 3)))) := by
  refine ⟨3, by decide, triangleScope, trianglePoint, fun _ _ => Set.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    change i < 3 at hi
    change j < 3 at hj
    have he := congrArg (fun A : Set (ULift.{u} (Fin 3)) => trianglePoint i ∈ A) heq
    have he' := congrArg (fun A : Set (ULift.{u} (Fin 3)) => trianglePoint j ∈ A) heq
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      simp_all [triangleScope, trianglePoint]
  · intro i hi j hj heq
    have he := congrArg (fun x : ULift.{u} (Fin 3) => x.down.val) heq
    simpa only [trianglePoint, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      decide
  · intro j hj hj0 hj1
    have : j = 2 := by omega
    subst j
    decide
  · intro j hj hj1 hj2
    have : j = 0 := by omega
    subst j
    decide

private theorem full_not_cover :
    ¬ FiniteConnectedCoverProperty (Set.univ : Set (Set (ULift.{u} (Fin 3)))) := by
  intro h
  exact (no_weakGammaCycle_iff_finiteConnectedCover _).mpr h triangle_cycle

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact (h (ULift.{u} (Fin 3)) ∅).mpr True.intro

def intervention (i : Bool) : Realization signature.{u} :=
  realize signature (fun j V H => if j = i then False else actual.{u, v}.readout j V H)
    (fun e => nomatch e)

private theorem intervention_law (i : Bool) : ¬ arena.{u}.Law (intervention.{u, v} i) := by
  intro h
  have hc := empty_cover (ULift.{u} (Fin 3))
  have hu := (universalSequentialPreservation_iff_finiteConnectedCover.{u, v} _).mpr hc
  have hh := h (ULift.{u} (Fin 3)) ∅
  cases i
  · exact (show False ↔ FiniteConnectedCoverProperty (∅ : Set (Set (ULift.{u} (Fin 3))))
      from hh).mpr hc
  · exact (show UniversalSequentialPreservation.{u, v} (∅ : Set (Set (ULift.{u} (Fin 3)))) ↔ False
      from hh).mp hu

def source_registration : Registration arena.{u}
    (type_of% @universalSequentialPreservation_iff_finiteConnectedCover.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@universalSequentialPreservation_iff_finiteConnectedCover.{u, v},
    rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_law i⟩
      intro j hji
      funext V H
      simp [actual, intervention, realize, hji]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} (Fin 3), ∅, Set.univ, ?_⟩
    have hc := empty_cover (ULift.{u} (Fin 3))
    have hu := (universalSequentialPreservation_iff_finiteConnectedCover.{u, v} _).mpr hc
    have hn := full_not_cover.{u}
    have hun : ¬ UniversalSequentialPreservation.{u, v}
        (Set.univ : Set (Set (ULift.{u} (Fin 3)))) :=
      fun h => hn ((universalSequentialPreservation_iff_finiteConnectedCover _).mp h)
    cases i
    · exact fun he => hun (Eq.mp he hu)
    · exact fun he => hn (Eq.mp he hc)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@universalSequentialPreservation_iff_finiteConnectedCover.{u, v})
    (Realization signature.{u}) Bool Unit := {
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity.unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun i V H =>
    if i then FiniteConnectedCoverProperty H else UniversalSequentialPreservation.{u, v} H)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
