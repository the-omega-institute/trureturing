/- GID: D5/S3/Combinatorics/SetFamily/WangHouProductRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WangHouProductRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.claim; result=D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.result; claim=D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.claim
   digest: The classic missing-one-core-label multiset family refutes the proposed universal star-square bound. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SetFamily.WangHouProductRefutation

/-- A family of multisets whose members all have cardinality `k`, with multiplicity. -/
private def Uniform {n : ℕ} (k : ℕ) (A : Finset (Multiset (Fin n))) : Prop :=
  ∀ M ∈ A, M.card = k

/-- Cross-intersection uses the minimum of the two multiplicities at each label. -/
private def CrossIntersects {n : ℕ} (t : ℕ) (A B : Finset (Multiset (Fin n))) : Prop :=
  ∀ M ∈ A, ∀ N ∈ B, t ≤ (M ∩ N).card

/-- The proposed product bound in Wang and Hou, Problem 5.4. -/
def claim : Prop :=
  ∀ n k t : ℕ, 1 ≤ n → 1 ≤ t → t ≤ k →
    ∀ A B : Finset (Multiset (Fin n)),
      Uniform k A → Uniform k B → CrossIntersects t A B →
        A.card * B.card ≤ (Nat.choose (n + k - t - 1) (k - t)) ^ 2

/-- Fix the missing core label and add one copy of any other label. -/
private def missingFamily {n : ℕ} (C : Finset (Fin n)) (a : Fin n) :
    Finset (Multiset (Fin n)) :=
  (Finset.univ.erase a).image fun b => b ::ₘ (C.erase a).val

/-- Take the full core once and all multisets formed by missing exactly one core label. -/
private def coreFamily {n : ℕ} (C : Finset (Fin n)) : Finset (Multiset (Fin n)) :=
  insert C.val (C.biUnion (missingFamily C))

private theorem erase_subset_support {n : ℕ} (C : Finset (Fin n)) (a b : Fin n) :
    C.erase a ⊆ C ∩ (b ::ₘ (C.erase a).val).toFinset := by
  intro x hx
  exact Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ hx,
    Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem hx)⟩

private theorem coreFamily_uniform {n : ℕ} (C : Finset (Fin n)) :
    Uniform C.card (coreFamily C) := by
  intro M hM
  simp only [coreFamily, Finset.mem_insert, Finset.mem_biUnion, missingFamily,
    Finset.mem_image] at hM
  rcases hM with rfl | ⟨a, ha, b, _, rfl⟩
  · rfl
  · exact (Multiset.card_cons _ _).trans (Finset.card_erase_add_one ha)

private theorem coreFamily_support {n : ℕ} (C : Finset (Fin n)) :
    ∀ M ∈ coreFamily C, C.card - 1 ≤ (C ∩ M.toFinset).card := by
  intro M hM
  simp only [coreFamily, Finset.mem_insert, Finset.mem_biUnion, missingFamily,
    Finset.mem_image] at hM
  rcases hM with rfl | ⟨a, ha, b, _, rfl⟩
  · simp
  · rw [← Finset.card_erase_of_mem ha]
    exact Finset.card_le_card (erase_subset_support C a b)

private theorem coreFamily_cross {n t : ℕ} (C : Finset (Fin n)) (hC : C.card = t + 2) :
    CrossIntersects t (coreFamily C) (coreFamily C) := by
  intro M hM N hN
  let S := C ∩ M.toFinset
  let T := C ∩ N.toFinset
  have hS : C.card - 1 ≤ S.card := coreFamily_support C M hM
  have hT : C.card - 1 ≤ T.card := coreFamily_support C N hN
  have hUnion : (S ∪ T).card ≤ C.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hCards := Finset.card_union_add_card_inter S T
  have hInter : (S ∩ T).val ≤ M ∩ N := by
    apply Finset.val_le_iff_val_subset.mpr
    intro x hx
    obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp (show x ∈ S ∩ T from hx)
    exact Multiset.mem_inter.mpr
      ⟨Multiset.mem_toFinset.mp (Finset.mem_inter.mp hxS).2,
       Multiset.mem_toFinset.mp (Finset.mem_inter.mp hxT).2⟩
  have hSize : (S ∩ T).card ≤ (M ∩ N).card := Multiset.card_le_card hInter
  omega

private theorem missingFamily_absent {n : ℕ} {C : Finset (Fin n)} {a : Fin n}
    {M : Multiset (Fin n)} (hM : M ∈ missingFamily C a) : a ∉ M := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hM
  intro ha
  rcases Multiset.mem_cons.mp ha with hab | ha
  · exact (Finset.mem_erase.mp hb).1 hab.symm
  · exact Finset.notMem_erase a C ha

private theorem missingFamily_present {n : ℕ} {C : Finset (Fin n)} {a x : Fin n}
    {M : Multiset (Fin n)} (hM : M ∈ missingFamily C a) (hx : x ∈ C.erase a) :
    x ∈ M := by
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hM
  exact Multiset.mem_cons_of_mem hx

private theorem coreFamily_card {n : ℕ} (C : Finset (Fin n)) :
    (coreFamily C).card = 1 + C.card * (n - 1) := by
  have hFull : C.val ∉ C.biUnion (missingFamily C) := by
    intro h
    obtain ⟨a, ha, hMissing⟩ := Finset.mem_biUnion.mp h
    exact missingFamily_absent hMissing ha
  have hDisjoint : (C : Set (Fin n)).PairwiseDisjoint (missingFamily C) := by
    intro a ha b _ hab
    apply Finset.disjoint_left.mpr
    intro M hMA hMB
    exact missingFamily_absent hMA
      (missingFamily_present hMB (Finset.mem_erase.mpr ⟨hab, ha⟩))
  have hMissingCard (a : Fin n) : (missingFamily C a).card = n - 1 := by
    unfold missingFamily
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Multiset.cons_inj_left _).mp h),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rw [coreFamily, Finset.card_insert_of_notMem hFull, Finset.card_biUnion hDisjoint,
    Finset.sum_const_nat (fun a _ => hMissingCard a), Nat.add_comm]

/-- The enumeration is exactly the family with at least `C.card - 1` core labels. -/
private theorem mem_coreFamily_iff {n : ℕ} (C : Finset (Fin n)) (M : Multiset (Fin n)) :
    M ∈ coreFamily C ↔ M.card = C.card ∧ C.card - 1 ≤ (C ∩ M.toFinset).card := by
  constructor
  · intro h
    exact ⟨coreFamily_uniform C M h, coreFamily_support C M h⟩
  · rintro ⟨hCard, hSupport⟩
    let S := C ∩ M.toFinset
    have hSC : S ⊆ C := Finset.inter_subset_left
    have hSM : S.val ≤ M := by
      apply Finset.val_le_iff_val_subset.mpr
      intro x hx
      exact Multiset.mem_toFinset.mp (Finset.mem_inter.mp (show x ∈ S from hx)).2
    by_cases hEq : S = C
    · have hVal : S.val = M := Multiset.eq_of_le_of_card_le hSM (by
        change M.card ≤ S.card
        rw [hCard, hEq])
      rw [← hVal, hEq]
      exact Finset.mem_insert_self _ _
    · obtain ⟨a, haC, haS⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSC, hEq⟩)
      have hErase : S = C.erase a := by
        apply Finset.eq_of_subset_of_card_le
        · exact fun x hx => Finset.mem_erase.mpr ⟨fun e => haS (e ▸ hx), hSC hx⟩
        · simpa only [Finset.card_erase_of_mem haC] using hSupport
      obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hSM
      have hsum : S.card + R.card = C.card := by
        change S.val.card + R.card = C.card
        simpa only [hR, Multiset.card_add] using hCard
      have hSCard : S.card + 1 = C.card := hErase ▸ Finset.card_erase_add_one haC
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (show R.card = 1 by omega)
      have hForm : M = b ::ₘ (C.erase a).val := by
        rw [hR, hErase, add_comm, Multiset.singleton_add]
      have hb : b ≠ a := by
        rintro rfl
        apply haS
        exact Finset.mem_inter.mpr ⟨haC, Multiset.mem_toFinset.mpr
          (hForm.symm ▸ Multiset.mem_cons_self _ _)⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, haC,
        Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, hForm.symm⟩⟩)

private theorem twice_choose_two (n : ℕ) :
    2 * (n + 1).choose 2 = (n + 1) * n := by
  simpa [Nat.mul_comm 2] using (Nat.add_one_mul_choose_eq n 1).symm

/-- The product from the core family beats the proposed bound exactly below `2*t + 2`. -/
private theorem core_product_exceeds_iff {n t : ℕ} (hn : 2 ≤ n) :
    ((n + 1).choose 2) ^ 2 < (1 + (t + 2) * (n - 1)) ^ 2 ↔ n < 2 * t + 2 := by
  have hBalance :
      2 * (1 + (t + 2) * (n - 1)) + (n - 1) * n =
      2 * (n + 1).choose 2 + (n - 1) * (2 * t + 2) := by
    rw [twice_choose_two]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have hSquare (a b : ℕ) : a ^ 2 < b ^ 2 ↔ a < b := by
    simpa only [pow_two] using (Nat.mul_self_lt_mul_self_iff : a * a < b * b ↔ a < b)
  rw [hSquare]
  have hPos : 0 < n - 1 := by omega
  have hMul : (n - 1) * n < (n - 1) * (2 * t + 2) ↔ n < 2 * t + 2 :=
    Nat.mul_lt_mul_left hPos
  omega

/-- The same construction refutes the bound throughout the requested range, and also
whenever the core fits and `n < 2*t + 2`. -/
private theorem general_counterexample {n t : ℕ} (hFit : t + 2 ≤ n) (hRange : n < 2 * t + 2) :
    ∃ F : Finset (Multiset (Fin n)), Uniform (t + 2) F ∧ CrossIntersects t F F ∧
      F.card = 1 + (t + 2) * (n - 1) ∧
      (Nat.choose (n + (t + 2) - t - 1) ((t + 2) - t)) ^ 2 < F.card * F.card := by
  let C : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hFit)
  have hC : C.card = t + 2 := by simp [C]
  refine ⟨coreFamily C, hC ▸ coreFamily_uniform C, coreFamily_cross C hC,
    hC ▸ coreFamily_card C, ?_⟩
  rw [coreFamily_card, hC, show n + (t + 2) - t - 1 = n + 1 by omega,
    show t + 2 - t = 2 by omega, ← pow_two]
  exact (core_product_exceeds_iff (show 2 ≤ n by omega)).mpr hRange

/-- In `Fin 7`, the labels `0` through `4` represent `1` through `5` in the paper. -/
private def coreSeven : Finset (Fin 7) := {0, 1, 2, 3, 4}

/-- Use this same family for each side of the counterexample. -/
private def witness : Finset (Multiset (Fin 7)) := coreFamily coreSeven

private theorem witness_card : witness.card = 31 := by
  rw [witness, coreFamily_card, show coreSeven.card = 5 by decide]

private theorem witness_uniform : Uniform 5 witness := by
  have h : coreSeven.card = 5 := by decide
  simpa only [witness, h] using coreFamily_uniform coreSeven

private theorem witness_cross : CrossIntersects 3 witness witness :=
  coreFamily_cross coreSeven (by decide)

private theorem witness_star_card : Nat.choose (7 + 5 - 3 - 1) (5 - 3) = 28 := by decide

private theorem witness_exceeds_bound :
    (Nat.choose (7 + 5 - 3 - 1) (5 - 3)) ^ 2 < witness.card * witness.card := by
  rw [witness_card, witness_star_card]
  decide

theorem result : ¬ claim := by
  intro h
  obtain ⟨F, hUniform, hCross, _, hStrict⟩ :=
    general_counterexample (n := 7) (t := 3) (by decide) (by decide)
  exact Nat.not_le_of_gt hStrict
    (h 7 5 3 (by decide) (by decide) (by decide) F F hUniform hUniform hCross)

end D5.S3.Combinatorics.SetFamily.WangHouProductRefutation
