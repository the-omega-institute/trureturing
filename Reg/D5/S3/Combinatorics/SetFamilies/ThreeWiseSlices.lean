import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices

namespace TriangleFamily

def top : Finset (Fin 5) := {2,3,4}

def family : Family 5 :=
  univ.filter fun A => A.card ≤ 1 ∨ (A ⊆ top ∧ A.card = 2)

theorem mem_family {A : Finset (Fin 5)} :
    A ∈ family ↔ A.card ≤ 1 ∨ (A ⊆ top ∧ A.card = 2) := by simp [family]

private theorem top_card : top.card = 3 := by decide

private theorem mem_top (x : Fin 5) : x ∈ top ↔ 2 ≤ x.val := by fin_cases x <;> decide

theorem covering_family : covering family := by
  intro x
  exact ⟨{x}, mem_family.mpr (Or.inl (by simp)), mem_singleton_self _⟩

theorem subsetClosed_family : SubsetClosed family := by
  intro A hA B hBA
  have hCard := card_le_card hBA
  rcases mem_family.mp hA with ha | ⟨ht,h2⟩
  · exact mem_family.mpr (Or.inl (hCard.trans ha))
  · by_cases hb : B.card ≤ 1
    · exact mem_family.mpr (Or.inl hb)
    · exact mem_family.mpr (Or.inr ⟨hBA.trans ht,by omega⟩)

theorem rightClosed_family : RightClosed family := by
  intro A hA x hx y hy hxy
  have hY : y ∉ A.erase x := fun h => hy (mem_erase.mp h).2
  have hSize : (insert y (A.erase x)).card = A.card := by
    rw [card_insert_of_notMem hY, card_erase_of_mem hx]
    have hp := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    omega
  apply mem_family.mpr
  rcases mem_family.mp hA with hOne | ⟨hSub,hTwo⟩
  · exact Or.inl (hSize ▸ hOne)
  · refine Or.inr ⟨insert_subset_iff.mpr ⟨?_, (erase_subset _ _).trans hSub⟩,hSize.trans hTwo⟩
    exact (mem_top y).mpr (((mem_top x).mp (hSub hx)).trans (Fin.le_iff_val_le_val.mp hxy.le))

private theorem card_union_three_le {A B C : Finset (Fin 5)} :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (card_union_le (A ∪ B) C).trans (Nat.add_le_add_right (card_union_le A B) _)

private theorem pair_from_top_union_le {A B C : Finset (Fin 5)}
    (hA : A ⊆ top) (hB : B ⊆ top) (hC : C.card ≤ 1) : (A ∪ B ∪ C).card ≤ 4 := by
  have hSub : (A ∪ B) ⊆ top := union_subset hA hB
  have hCard := card_le_card hSub
  rw [top_card] at hCard
  exact (card_union_le (A ∪ B) C).trans (by omega)

theorem cross_family : CrossOmit 1 (fun _ => family) := by
  intro A hA
  have hUnion : univ.biUnion A = A 0 ∪ A 1 ∪ A 2 := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all
    · rintro ((h0|h1)|h2)
      · exact ⟨0,h0⟩
      · exact ⟨1,h1⟩
      · exact ⟨2,h2⟩
  rw [hUnion]
  have hCard : (A 0 ∪ A 1 ∪ A 2).card ≤ 4 := by
    have hu := card_union_three_le (A := A 0) (B := A 1) (C := A 2)
    rcases mem_family.mp (hA 0) with ha | ⟨ha,ha'⟩ <;>
      rcases mem_family.mp (hA 1) with hb | ⟨hb,hb'⟩ <;>
      rcases mem_family.mp (hA 2) with hc | ⟨hc,hc'⟩
    · omega
    · omega
    · omega
    · simpa only [union_assoc, union_comm, union_left_comm] using pair_from_top_union_le hb hc ha
    · omega
    · simpa only [union_assoc, union_comm, union_left_comm] using pair_from_top_union_le ha hc hb
    · exact pair_from_top_union_le ha hb hc
    · have hsub : A 0 ∪ A 1 ∪ A 2 ⊆ top := union_subset (union_subset ha hb) hc
      have h := card_le_card hsub
      rw [top_card] at h
      omega
  omega

theorem no_four_point_hole : ¬ HasFourPointHole family := by
  rintro ⟨Z,hZ,hHole⟩
  have h : Z.card + top.card = (Z ∩ top).card + (Z ∪ top).card := by
    simpa only [Nat.add_comm] using (card_union_add_card_inter Z top).symm
  have hUpper := (Z ∪ top).card_le_univ
  simp only [Fintype.card_fin] at hUpper
  rw [hZ,top_card] at h
  obtain ⟨B,hB,hTwo⟩ := exists_subset_card_eq (s := Z ∩ top) (show 2 ≤ (Z ∩ top).card by omega)
  have hBZ := hB.trans inter_subset_left
  have hBT := hB.trans inter_subset_right
  have hOne := hHole B (mem_family.mpr (Or.inr ⟨hBT,hTwo⟩))
  rw [inter_eq_left.mpr hBZ, hTwo] at hOne
  omega

theorem family_card : family.card = 9 := by decide

theorem sharp_density_at_five :
    ∃ F : Family 5, covering F ∧ SubsetClosed F ∧ RightClosed F ∧
      CrossOmit 1 (fun _ => F) ∧ ¬ HasFourPointHole F ∧ 32 * F.card = 9 * 2^5 :=
  ⟨family,covering_family,subsetClosed_family,rightClosed_family,cross_family,
    no_four_point_hole,by norm_num [family_card]⟩

end TriangleFamily

open TriangleFamily

abbrev signature : DependentFamily.Signature where
  Params := ℕ
  State := Family
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ F => F.card) (fun e => nomatch e)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ n _ => (2:ℕ)^n) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 4 ≤ n → ∀ {F : Family n}, SubsetClosed F → RightClosed F → covering F → CrossOmit 1 (fun _ => F) →
    (HasFourPointHole F ∨ 32 * (show ℕ from R.readout () n F) ≤ 9 * 2^n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv := h (by decide : 4 ≤ 5) (F := family) subsetClosed_family rightClosed_family covering_family cross_family
  have hbad := hv.resolve_left no_four_point_hole
  change 32 * (2:ℕ)^5 ≤ 9 * 2^5 at hbad
  norm_num at hbad

def familyRegistration : DependentFamily.Registration arena (type_of% (@right_closed_density_or_hole)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@right_closed_density_or_hole,rejected,rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected,?_,rfl,rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(1 : ℕ),(∅ : Family 1),({∅} : Family 1),?_⟩
    change (∅ : Family 1).card ≠ ({∅} : Family 1).card
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@right_closed_density_or_hole) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.right_closed_density_or_hole.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence,objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices
