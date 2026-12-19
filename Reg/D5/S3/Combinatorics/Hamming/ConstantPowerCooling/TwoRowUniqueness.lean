import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionExample
import Reg.Support.DependentFamily

/-! Observe the whole completion family in the two-row bound. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane Finset

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness

universe u

noncomputable section

abbrev Family (W : Type u) := Finset (Finset (Finset W))

abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := Family
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Family
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ F => F) (fun e => nomatch e)

private def alternatives (W : Type u) : Family W := by
  classical
  exact if h : Nonempty W then
    ({∅, {Classical.choice h}} : Finset (Finset W)).powerset else ∅

def rejected : Realization signature.{u} :=
  realize signature (fun _ W _ => alternatives W) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature
  Law M := ∀ {W : Type u} [DecidableEq W] (P : Finset W) (R S : Finset (Finset W)),
    P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    S ⊆ R → S.card = 4 → ∀ F : Family W,
    (∀ T ∈ F, CompletesTwo R S T) → (M.readout () W F).card ≤ 1

private theorem four (W : Type u) [Nonempty W] : (alternatives W).card = 4 := by
  classical
  unfold alternatives
  rw [dif_pos (inferInstance : Nonempty W),card_powerset]
  have ne : ∀ x : W, (∅ : Finset W) ≠ {x} := by simp
  simp [ne]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro law
  let W := ULift.{u} ℕ
  let e : ℕ ↪ W := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
  let m : Finset ℕ ↪ Finset W := ⟨Finset.map e, map_injective e⟩
  obtain ⟨np,nr,sub,size,pair⟩ := example_parameters
  obtain ⟨incl,ns,_,_⟩ := example_completion
  have bad : (alternatives W).card ≤ 1 := by
    refine law ((range 56).map e) (exampleDesign.map m) (exampleFour.map m)
      (by rw [card_map,np]) (by rw [card_map,nr]) ?_ ?_ ?_ ?_
      (by rw [card_map,ns]) ∅ (by simp)
    · intro A ha
      obtain ⟨a,h,rfl⟩ := mem_map.mp ha
      exact map_subset_map.mpr (sub a h)
    · intro A ha
      obtain ⟨a,h,rfl⟩ := mem_map.mp ha
      change (a.map e).card = 11
      rw [card_map,size a h]
    · intro A ha B hb ne
      obtain ⟨a,h,rfl⟩ := mem_map.mp ha
      obtain ⟨b,k,rfl⟩ := mem_map.mp hb
      change (a.map e ∩ b.map e).card = 2
      rw [← map_inter,card_map,pair a h b k (fun eq => ne (congrArg m eq))]
    · exact map_subset_map.mpr incl
  rw [four] at bad
  omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let W := ULift.{u} ℕ
  refine ⟨W, ∅, alternatives W, ?_⟩
  change (∅ : Family W) ≠ alternatives W
  intro h
  have n := four W
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@two_row_unique.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_row_unique, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_row_unique.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness
