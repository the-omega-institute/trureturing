import D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

/-! Observation of the number of stacks of consecutive layers of a given height. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks

open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open LeanInformationAudit
open Set

noncomputable section

universe u v

set_option linter.checkUnivs false

private abbrev stackSignature := signature TowerParams.{u, v} (fun _ => ℕ) (fun _ => ℕ)

private def stackActual : Realization stackSignature.{u, v} :=
  realize stackSignature (fun _ p L => (layerStacks p.2.2.1 p.2.2.2 L).ncard) (fun e => nomatch e)

private def stackErased : Realization stackSignature.{u, v} :=
  realize stackSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev stackArena : Arena where
  signature := stackSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [Finite I] [Finite A] (i₀ : I) (q : (I → A) → A),
    (∀ L : ℕ, 1 ≤ L → R.readout () ⟨A, I, i₀, q⟩ L =
      (persistentLetters i₀ q).ncard * (range q).ncard ^ (Nat.card I - 1) *
        Nat.card (Body A i₀) ^ L) ∧
    (Nonempty A → (persistentLetters i₀ q).Nonempty ∧ ∀ L : ℕ, 1 ≤ L →
      Nat.card (Body A i₀) ^ L ≤ (layerStacks i₀ q L).ncard ∧
        (layerStacks i₀ q L).ncard ≤ Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ∧
        ((layerStacks i₀ q L).ncard = Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ↔
          Function.Surjective q)) ∧
    Filter.Tendsto (fun L : ℕ => Real.log (layerStacks i₀ q L).ncard / L) Filter.atTop
      (nhds (Nat.card I * (Nat.card I - 1) * Real.log (Nat.card A)))

private theorem stackErased_rejected : ¬ stackArena.{u, v}.Law stackErased := by
  intro h
  let q : (PUnit.{v + 1} → PUnit.{u + 1}) → PUnit.{u + 1} := fun _ => PUnit.unit
  have h0 := (h PUnit.unit q).1 1 le_rfl
  have h1 := (ncard_layerStacks PUnit.unit q).1 1 le_rfl
  have h2 := (((ncard_layerStacks PUnit.unit q).2.1 ⟨PUnit.unit⟩).2 1 le_rfl).1
  rw [h1, ← h0, Nat.card_unique] at h2
  exact absurd h2 (by decide)

private theorem stackDependence : ObservationalDependence stackSignature.{u, v} stackActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, ⟨false⟩, andLetter⟩, 1, 3, fun h => ?_⟩
  change (layerStacks _ andLetter 1).ncard = (layerStacks _ andLetter 3).ncard at h
  have hb := ((ncard_layerStacks (⟨false⟩ : ULift.{v} Bool) andLetter.{u, v}).2.1 ⟨⟨true⟩⟩).2
  have h1 := (hb 1 le_rfl).2.1
  have h3 := (hb 3 (by decide)).1
  rw [h] at h1
  simp only [card_body, card_ulift_bool] at h1 h3
  norm_num at h1 h3
  omega

def stackSource : Registration stackArena.{u, v} (type_of% @ncard_layerStacks.{u, v}) where
  actual := stackActual
  bridge := Iff.rfl
  variation := ⟨@ncard_layerStacks, stackErased, stackErased_rejected⟩
  sensitivity := sensitivity stackArena.Law stackActual stackErased stackErased_rejected
  dependence := stackDependence

def stackAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_layerStacks.{u, v}) (Realization stackSignature.{u, v}) Unit Unit where
  unitName := .str ``ncard_layerStacks "audit"
  realizationName := ``stackSource
  realizationSource := none
  generated := false
  arena := .source ⟨stackArena⟩
  objectArena := .source ⟨stackArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stackArena ⟨stackSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stackSignature (fun _ p L => (layerStacks p.2.2.1 p.2.2.2 L).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
