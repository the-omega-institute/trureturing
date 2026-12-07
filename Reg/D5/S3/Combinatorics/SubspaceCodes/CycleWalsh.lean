import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SubspaceCodes.CycleWalsh

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators Classical

namespace Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh

open _root_.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u v

abbrev signature : Signature where
  Params := Type u
  State E := Finset E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

private def zeroCard : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the cardinality at the source occurrence inside the shared score. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} {V : Type v} [DecidableEq E] [DecidableEq V] [Fintype V]
    (g : Finset E) (codes : Finset (Finset E)) (left right : E → V)
    (_hl : ∀ w, degree g left w = 3) (_hr : ∀ w, degree g right w = 3)
    (_hC : ∀ s ∈ codes, s ⊆ g ∧ (∀ w, Even (degree s left w)) ∧
      (∀ w, Even (degree s right w))),
    let n : ℤ := Fintype.card V
    let score := fun s : Finset E => n * 3 - 2 * (r.readout () E s : ℤ)
    (∑ s ∈ codes, |score s + n - 1|) =
      (∑ s ∈ codes, (score s + n - 1)) +
      2 * ∑ s ∈ codes, (if oneFactor (g \ s) left right then (1 : ℤ) else 0)

private theorem zeroCardRejected : ¬ arena.{u,v}.Law zeroCard := by
  intro h
  let g : Finset (ULift.{u} (Fin 3)) := Finset.univ
  let s : Finset (ULift.{u} (Fin 3)) := {⟨0⟩, ⟨1⟩}
  let ends : ULift.{u} (Fin 3) → ULift.{v} Unit := fun _ => ⟨()⟩
  have hg : ∀ w, degree g ends w = 3 := by
    intro w
    have hw : w = ⟨()⟩ := Subsingleton.elim _ _
    subst w
    decide +kernel
  have hs : ∀ t ∈ ({s} : Finset _), t ⊆ g ∧ (∀ w, Even (degree t ends w)) ∧
      (∀ w, Even (degree t ends w)) := by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst t
    have he : ∀ w, Even (degree s ends w) := by
      intro w
      have hw : w = ⟨()⟩ := Subsingleton.elim _ _
      subst w
      exact ⟨1, by decide +kernel⟩
    exact ⟨Finset.subset_univ _, he, he⟩
  have hm : oneFactor (g \ s) ends ends := by
    have hd : ∀ w, degree (g \ s) ends w = 1 := by
      intro w
      have hw : w = ⟨()⟩ := Subsingleton.elim _ _
      subst w
      decide +kernel
    exact ⟨hd, hd⟩
  have hz := h g {s} ends ends hg hg hs
  change (∑ t ∈ ({s} : Finset _), |(Fintype.card (ULift.{v} Unit) : ℤ) * 3 - 2 * 0 +
      Fintype.card (ULift.{v} Unit) - 1|) =
    (∑ t ∈ ({s} : Finset _), ((Fintype.card (ULift.{v} Unit) : ℤ) * 3 - 2 * 0 +
      Fintype.card (ULift.{v} Unit) - 1)) +
    2 * ∑ t ∈ ({s} : Finset _), (if oneFactor (g \ t) ends ends then (1 : ℤ) else 0) at hz
  simp [hm] at hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨ULift.{u} Unit, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Finset (ULift.{u} Unit)).card ≠ ({⟨()⟩} : Finset (ULift.{u} Unit)).card
  simp

def cardFamily : Registration arena.{u,v} (type_of% @cubicOneReadout.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubicOneReadout.{u,v}, zeroCard, zeroCardRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroCard, ?_, rfl, zeroCardRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def cardRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicOneReadout.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.cubicOneReadout.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh.cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "body", "arg", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
