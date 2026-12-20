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

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Concurrent

universe u

noncomputable section

private def alternatives (W : Type u) : Family W := by
  classical
  exact if h : ∃ x y : W, x ≠ y then
    ({∅, {h.choose}, {h.choose_spec.choose}} : Finset (Finset W)).powerset else ∅

def rejected : Realization signature.{u} :=
  realize signature (fun _ W _ => alternatives W) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature
  Law M := ∀ {W : Type u} [DecidableEq W] (P : Finset W) (R : Finset (Finset W)) (A B C : Finset W),
    P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    ∀ F : Family W,
    (∀ T ∈ F, ConcurrentSix R A B C T) → (M.readout () W F).card ≤ 7

private theorem eight (W : Type u) (h : ∃ x y : W, x ≠ y) : (alternatives W).card = 8 := by
  classical
  unfold alternatives
  rw [dif_pos h,card_powerset]
  have ne : ∀ x : W, (∅ : Finset W) ≠ {x} := by simp
  simp [ne,h.choose_spec.choose_spec]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro law
  let W := ULift.{u} ℕ
  let e : ℕ ↪ W := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
  let m : Finset ℕ ↪ Finset W := ⟨Finset.map e, map_injective e⟩
  obtain ⟨np,nr,sub,size,pair⟩ := example_parameters
  have bad : (alternatives W).card ≤ 7 := by
    refine law ((range 56).map e) (exampleDesign.map m) ∅ ∅ ∅
      (by rw [card_map,np]) (by rw [card_map,nr]) ?_ ?_ ?_ ∅ (by simp)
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
  rw [eight W ⟨ULift.up 0,ULift.up 1,by decide⟩] at bad
  omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let W := ULift.{u} ℕ
  refine ⟨W, ∅, alternatives W, ?_⟩
  change (∅ : Family W) ≠ alternatives W
  intro h
  have n := eight W ⟨ULift.up 0,ULift.up 1,by decide⟩
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@concurrent_bound.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@concurrent_bound, rejected, rejected_law⟩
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
    (@concurrent_bound.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Concurrent.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Concurrent.source_registration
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

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Concurrent

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Seventh

universe u

noncomputable section

private def six (W : Type u) : Family W := by
  classical
  exact if h : ∃ F : Family W, F.card = 6 then h.choose else ∅

def rejected : Realization signature.{u} :=
  realize signature (fun _ W _ => six W) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature
  Law M := ∀ {W : Type u} [DecidableEq W] (P : Finset W) (R : Finset (Finset W)) (A B C : Finset W),
    P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    ∀ F : Family W,
    (∀ T ∈ F, ConcurrentSix R A B C T) → (M.readout () W F).card = 6 →
      ∃ K ∉ F, ConcurrentSix R A B C K

private theorem six_card : (six (ULift.{u} ℕ)).card = 6 := by
  classical
  let W := ULift.{u} ℕ
  have h : ∃ F : Family W, F.card = 6 := by
    have n := Concurrent.eight W ⟨ULift.up 0,ULift.up 1,by decide⟩
    obtain ⟨F,_,k⟩ := exists_subset_card_eq (s := Concurrent.alternatives W)
      (n := 6) (by omega)
    exact ⟨F,k⟩
  unfold six
  rw [dif_pos h]
  exact h.choose_spec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro law
  let W := ULift.{u} ℕ
  let e : ℕ ↪ W := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
  let m : Finset ℕ ↪ Finset W := ⟨Finset.map e, map_injective e⟩
  obtain ⟨np,nr,sub,size,pair⟩ := example_parameters
  have bad : ∃ K ∉ (∅ : Family W), ConcurrentSix (exampleDesign.map m) ∅ ∅ ∅ K := by
    refine law ((range 56).map e) (exampleDesign.map m) ∅ ∅ ∅
      (by rw [card_map,np]) (by rw [card_map,nr]) ?_ ?_ ?_ ∅ (by simp) six_card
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
  obtain ⟨_,_,ne,_⟩ := bad
  exact ne rfl

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let W := ULift.{u} ℕ
  refine ⟨W, ∅, six W, ?_⟩
  change (∅ : Family W) ≠ six W
  intro h
  have n : (six W).card = 6 := six_card
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@six_force_seventh.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@six_force_seventh, rejected, rejected_law⟩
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
    (@six_force_seventh.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Seventh.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Seventh.source_registration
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
        "body","body","body","body","body","body","body","domain","fn","arg","arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness.Seventh
