import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

namespace Reg.D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence
open scoped Classical

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

noncomputable section

abbrev Parameters := Σ F : Type u, Σ _ : Field F, Σ _ : Fintype F, Σ _ : ℕ, Finset ℕ

abbrev signature : Signature where
  Params := Parameters.{u}
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨F, field, finite, N, S⟩ Z => by
    letI := field
    letI := finite
    exact Fintype.card {h : Fin (2 * N - 1) → F //
      ∀ k ∈ S, staircaseDet (coefficient h) k = 0 ↔ k ∈ Z}) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [Field F] [Fintype F] (N : ℕ) (S Z : Finset ℕ) (parity : Fin 2),
    1 ≤ N → Z ⊆ S → (∀ k ∈ S, 1 ≤ k ∧ k ≤ N ∧ k % 2 = parity.val) →
    R.readout () ⟨F, inferInstance, inferInstance, N, S⟩ Z =
      Fintype.card F ^ (2 * N - 1 - S.card) * (Fintype.card F - 1) ^ (S.card - Z.card)

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad := h (F := ULift.{u} (ZMod 3)) 1 ∅ ∅ 0 (by decide) (by simp) (by simp)
  simp [rejected, realize, ZMod.card] at hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let F := ULift.{u} (ZMod 3)
  let p : Parameters.{u} := ⟨F, inferInstance, inferInstance, 1, {1}⟩
  refine ⟨p, ∅, {1}, ?_⟩
  have hnonzero := joint_pattern_card (F := F) 1 {1} ∅ 1 (by decide) (by simp) (by decide)
  have hzero := joint_pattern_card (F := F) 1 {1} {1} 1 (by decide) (by simp) (by decide)
  have hcard : Fintype.card F = 3 := by simp [F, ZMod.card]
  have hnonzero' : actual.readout i p ∅ = 2 :=
    hnonzero.trans (by norm_num [hcard])
  have hzero' : actual.readout i p {1} = 1 :=
    hzero.trans (by norm_num [hcard])
  rw [hnonzero', hzero']
  exact (by decide : (2 : ℕ) ≠ 1)

def family : Registration arena.{u} (type_of% (@joint_pattern_card.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨joint_pattern_card, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@joint_pattern_card.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence.joint_pattern_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence
