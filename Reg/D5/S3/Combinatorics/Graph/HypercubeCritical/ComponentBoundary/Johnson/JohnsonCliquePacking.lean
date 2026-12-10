import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
import Reg.Support.DependentFamily

/-! Family cardinality determines when the clique classification yields the packing bound. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking

open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev familySignature.{u} : Signature where
  Params := Type u
  State V := Finset (Finset V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def familyActual.{u} : Realization familySignature.{u} :=
  realize familySignature.{u} (fun _ _ family => family.card) Empty.elim

private def familyRejected.{u} : Realization familySignature.{u} :=
  realize familySignature.{u} (fun _ _ _ => 2) Empty.elim

private abbrev familyArena.{u} : Arena where
  signature := familySignature.{u}
  Law R := ∀ {V : Type u} [DecidableEq V] (k : ℕ) (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = k + 1) →
    (∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card = k) →
    1 < R.readout () V F →
    (∃ I : Finset V, I.card = k ∧ ∀ t ∈ F, I ⊆ t) ∨
      (∃ U : Finset V, U.card = k + 2 ∧ ∀ t ∈ F, t ⊆ U)

private theorem family_rejected_law.{u} : ¬ familyArena.{u}.Law familyRejected.{u} := by
  intro law
  let V := ULift.{u} (Fin 0)
  have h : 1 < familyRejected.{u}.readout () V ∅ := by
    change 1 < 2
    decide
  obtain ⟨I, hc, _⟩ | ⟨I, hc, _⟩ := law 1 (∅ : Finset (Finset V)) (by simp) (by simp) h
  · have hb := Finset.card_le_univ I
    simp [V, hc] at hb
  · have hb := Finset.card_le_univ I
    simp [V, hc] at hb

def familyEvidence.{u} :
    Registration familyArena.{u} (type_of% (@johnson_clique_dichotomy.{u})) where
  actual := familyActual.{u}
  bridge := Iff.rfl
  variation := ⟨@johnson_clique_dichotomy.{u}, familyRejected.{u}, family_rejected_law.{u}⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨familyRejected.{u}, ?_, rfl, family_rejected_law.{u}⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨ULift.{u} Unit, ∅, {∅}, ?_⟩
    change (∅ : Finset (Finset (ULift.{u} Unit))).card ≠ ({∅} : Finset (Finset (ULift.{u} Unit))).card
    simp

def familyRegistration.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@johnson_clique_dichotomy.{u}) (Realization familySignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking.johnson_clique_dichotomy.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena.{u}⟩
  objectArena := .source ⟨familyArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source familyArena.{u} ⟨familyEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize familySignature.{u} (fun _ _ family => family.card) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev packingSignature : Signature where
  Params := Unit
  State _ := Finset (Finset (Fin 9))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def packingActual : Realization packingSignature :=
  realize packingSignature (fun _ _ family => family.card) Empty.elim

private def packingRejected : Realization packingSignature :=
  realize packingSignature (fun _ _ _ => 7) Empty.elim

private abbrev packingArena : Arena where
  signature := packingSignature
  Law R := ∀ F : Finset (Finset (Fin 9)),
    (∀ t ∈ F, t.card = 4) →
    (∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card = 3) →
    R.readout () () F ≤ 6

private theorem packing_rejected_law : ¬ packingArena.Law packingRejected := by
  intro law
  have h := law ∅ (by simp) (by simp)
  change 7 ≤ 6 at h
  exact (by decide : ¬ 7 ≤ 6) h

def packingEvidence :
    Registration packingArena (type_of% nine_label_tetrahedral_packing) where
  actual := packingActual
  bridge := Iff.rfl
  variation := ⟨nine_label_tetrahedral_packing, packingRejected, packing_rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨packingRejected, ?_, rfl, packing_rejected_law⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), ∅, {∅}, ?_⟩
    change (∅ : Finset (Finset (Fin 9))).card ≠ ({∅} : Finset (Finset (Fin 9))).card
    simp

def packingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    nine_label_tetrahedral_packing (Realization packingSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking.nine_label_tetrahedral_packing.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking.packingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨packingArena⟩
  objectArena := .source ⟨packingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source packingArena ⟨packingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize packingSignature (fun _ _ family => family.card) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
