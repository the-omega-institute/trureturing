import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionExample
import Reg.Support.DependentFamily

/-! Observe the row family in the seven-point closure theorem. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane Finset

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors

universe u

noncomputable section

abbrev Family (W : Type u) := Finset (Finset W)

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

private def six (W : Type u) : Family W := by
  classical
  exact if h : ∃ H : Family W, H.card = 6 then h.choose else ∅

def rejected : Realization signature.{u} :=
  realize signature (fun _ W _ => six W) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature
  Law M := ∀ {W : Type u} [DecidableEq W] (P : Finset W) (R : Finset (Finset W)),
    P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    ∀ D : Finset W, D ⊆ P → D.card = 7 → ∀ H : Family W, H ⊆ R →
    (∀ A ∈ H, (D ∩ A).card = 4) → (M.readout () W H).card = 6 →
    ∃ K, H ⊆ K ∧ K ⊆ R ∧ K.card = 7 ∧ exteriorBlock P D R K ∧
      exteriorColors D R K

private theorem six_card : (six (ULift.{u} ℕ)).card = 6 := by
  classical
  let e : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
  let m : Finset ℕ ↪ Finset (ULift.{u} ℕ) := ⟨Finset.map e, map_injective e⟩
  have h : ∃ H : Family (ULift.{u} ℕ), H.card = 6 := by
    obtain ⟨H,_,k⟩ := exists_subset_card_eq (s := exampleDesign.map m)
      (n := 6) (by rw [card_map,example_parameters.2.1]; decide)
    exact ⟨H,k⟩
  unfold six
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro law
  let W := ULift.{u} ℕ
  let e : ℕ ↪ W := ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
  let m : Finset ℕ ↪ Finset W := ⟨Finset.map e, map_injective e⟩
  obtain ⟨np,nr,sub,size,pair⟩ := example_parameters
  let R := exampleDesign.map m
  have params : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2 := by
    intro A ha B hb ne
    obtain ⟨a,h,rfl⟩ := mem_map.mp ha
    obtain ⟨b,k,rfl⟩ := mem_map.mp hb
    change (a.map e ∩ b.map e).card = 2
    rw [← map_inter,card_map,pair a h b k (fun eq => ne (congrArg m eq))]
  have sizes : ∀ A ∈ R, A.card = 11 := by
    intro A ha
    obtain ⟨a,h,rfl⟩ := mem_map.mp ha
    change (a.map e).card = 11
    rw [card_map,size a h]
  have below : ∀ A ∈ R, A ⊆ (range 56).map e := by
    intro A ha
    obtain ⟨a,h,rfl⟩ := mem_map.mp ha
    exact map_subset_map.mpr (sub a h)
  have n : R.card = 56 := by unfold R; rw [card_map,nr]
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨D,da,nd⟩ := exists_subset_card_eq (s := A) (n := 7) (by rw [sizes A ha]; decide)
  obtain ⟨K,_,kr,nk,hk⟩ := law ((range 56).map e) R (by rw [card_map,np]) n below sizes
    params D (da.trans (below A ha)) nd ∅ (empty_subset _) (by simp) six_card
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < K.card by rw [nk]; decide)
  have hit := hk.1.1 X hx
  by_cases ax : A = X
  · rw [← ax,inter_eq_left.mpr da,nd] at hit
    exact (by decide : (7 : ℕ) ≠ 4) hit
  have le := card_le_card (inter_subset_inter da (Subset.refl X))
  rw [hit,params A ha X (kr hx) ax] at le
  exact (by decide : ¬ (4 : ℕ) ≤ 2) le

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let W := ULift.{u} ℕ
  refine ⟨W, ∅, six W, ?_⟩
  change (∅ : Family W) ≠ six W
  intro h
  have n : (six W).card = 6 := six_card
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@exterior_factors.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exterior_factors, rejected, rejected_law⟩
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
    (@exterior_factors.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","body","domain","fn","arg","arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors
