/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/SignedSelections
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/SignedSelections
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Reciprocal selection signs, maximum degrees and total multiplicities. -/

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Commute
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Finset

namespace ReciprocalSelection

/-- The number of selected-minus-unselected differences that are negative
for roots indexed in strictly increasing order. -/
def crossings {r : ℕ} (S : Finset (Fin r)) : ℕ :=
  ∑ i ∈ S, #(Sᶜ.filter (i < ·))

private theorem internalPairs {α : Type*} [LinearOrder α] (S : Finset α) :
    (∑ i ∈ S, #(S.filter (i < ·))) = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hpart : #(S.filter (a < ·)) + #(S.filter (· < a)) = #S := by
      rw [← card_filter_add_card_filter_not (s := S) (a < ·)]
      congr 1
      apply congrArg Finset.card
      apply filter_congr
      intro b hb
      exact ⟨fun h => not_lt_of_gt h, fun h =>
        lt_of_le_of_ne (le_of_not_gt h) (fun he => ha (he ▸ hb))⟩
    have hfilter (i : α) :
        #((insert a S).filter (i < ·)) =
          #(S.filter (i < ·)) + if i < a then 1 else 0 := by
      by_cases h : i < a <;> simp [filter_insert, h, ha]
    simp only [sum_insert ha, hfilter, lt_irrefl, ↓reduceIte, add_zero,
      sum_add_distrib, ih, card_insert_of_notMem ha]
    have hsum :
        (∑ i ∈ S, if i < a then 1 else 0) = #(S.filter (· < a)) := by
      rw [← sum_filter]
      simp
    rw [hsum, Nat.choose_succ_succ']
    simp only [Nat.choose_one_right, Nat.reduceAdd]
    omega

private theorem crossings_add_choose {r : ℕ} (S : Finset (Fin r)) :
    crossings S + S.card.choose 2 = ∑ i ∈ S, (r - 1 - i.val) := by
  classical
  rw [← internalPairs, crossings, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← card_union_of_disjoint]
  · rw [show Sᶜ.filter (i < ·) ∪ S.filter (i < ·) = Ioi i by
        ext j
        by_cases h : j ∈ S <;> simp [h]]
    exact Fin.card_Ioi i
  · exact disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) disjoint_compl_left)

private theorem crossings_mod_two_insert_pair {r : ℕ} (hr : r % 2 = 0)
    (S : Finset (Fin r)) (a : Fin r) (ha : a ∉ S) (hb : a.rev ∉ S)
    (hab : a ≠ a.rev) :
    crossings (insert a (insert a.rev S)) % 2 = crossings S % 2 := by
  have hA : a ∉ insert a.rev S := by simp [ha, hab]
  have h₀ := crossings_add_choose S
  have h₁ := crossings_add_choose (insert a (insert a.rev S))
  rw [sum_insert hA, sum_insert hb, card_insert_of_notMem hA, card_insert_of_notMem hb,
    show (S.card + 1 + 1).choose 2 = S.card.choose 2 + (2*S.card + 1) by
      calc
        (S.card + 1 + 1).choose 2 = (S.card + 1).choose 1 + (S.card + 1).choose 2 :=
          Nat.choose_succ_succ' _ 1
        _ = S.card.choose 2 + (2*S.card + 1) := by
          rw [show (S.card + 1).choose 2 = S.card.choose 1 + S.card.choose 2 from
            Nat.choose_succ_succ' _ 1]
          simp only [Nat.choose_one_right]
          omega] at h₁
  simp only [Fin.val_rev] at h₁
  have := a.isLt
  omega

end ReciprocalSelection

end

section

namespace ReciprocalSelection

def poleDegree (m h : ℕ) : ℕ := h * (2*m - h)

def maxDegree (m j : ℕ) : ℕ := m*m - if j % 2 = m % 2 then 0 else 1

/-- Exactly the near-selection sizes obtained by choosing full zero pairs. -/
private theorem size_iff {m j h : ℕ} (hj : j ≤ m) :
    (∃ f ≤ m-j, h = 2*m-j-2*f) ↔
      j ≤ h ∧ h ≤ 2*m-j ∧ h % 2 = j % 2 := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    omega
  · rintro ⟨hlo, hhi, hp⟩
    exact ⟨(2*m-j-h)/2, by omega, by omega⟩

private theorem distance_identity {m h : ℕ} (hh : h ≤ 2*m) :
    poleDegree m h + (h-m + (m-h)) * (h-m + (m-h)) = m*m := by
  unfold poleDegree
  rcases le_total h m with hle | hge
  · have hz : h - m = 0 := by omega
    rw [hz, zero_add]
    zify [hh, hle]
    ring
  · have hz : m - h = 0 := by omega
    rw [hz, add_zero]
    zify [hh, hge]
    ring

private theorem poleDegree_le_max {m j h : ℕ} (hhi : h ≤ 2*m-j)
    (hp : h % 2 = j % 2) : poleDegree m h ≤ maxDegree m j := by
  have hid := distance_identity (m := m) (h := h) (by omega)
  unfold maxDegree
  split
  · omega
  · rename_i hmis
    have hpos : 1 ≤ h-m + (m-h) := by omega
    have hs := Nat.mul_le_mul hpos hpos
    simp only [Nat.mul_one] at hs
    omega

private theorem maximizing_iff {m j h : ℕ} (hhi : h ≤ 2*m-j) (hp : h % 2 = j % 2) :
    poleDegree m h = maxDegree m j ↔
      if j % 2 = m % 2 then h = m else h = m-1 ∨ h = m+1 := by
  have hid := distance_identity (m := m) (h := h) (by omega)
  unfold maxDegree
  split
  · constructor
    · intro hdeg
      have hz : (h-m + (m-h)) * (h-m + (m-h)) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hz with hz | hz <;> omega
    · intro heq
      have hz : h-m + (m-h) = 0 := by omega
      rw [hz] at hid
      omega
  · rename_i hmis
    have hm : 1 ≤ m := by omega
    have hms := Nat.mul_le_mul hm hm
    simp only [Nat.mul_one] at hms
    constructor
    · intro hdeg
      have hs : (h-m + (m-h)) * (h-m + (m-h)) = 1 := by omega
      have hu : h-m + (m-h) = 1 := by
        by_contra hn
        have hb : 2 ≤ h-m + (m-h) := by
          by_contra ht
          have hz : h-m + (m-h) = 0 := by omega
          simp [hz] at hs
        have := Nat.mul_le_mul hb hb
        omega
      omega
    · intro hs
      have hu : h-m + (m-h) = 1 := by omega
      rw [hu] at hid
      omega

private theorem maximizing_sizes_attainable {m j : ℕ} (hj : j ≤ m) :
    if j % 2 = m % 2 then (∃ f ≤ m-j, m = 2*m-j-2*f)
    else (∃ f ≤ m-j, m-1 = 2*m-j-2*f) ∧
      (∃ f ≤ m-j, m+1 = 2*m-j-2*f) := by
  split
  · rw [size_iff hj]
    omega
  · rw [size_iff hj, size_iff hj]
    omega

end ReciprocalSelection

end

section

open Finset

namespace ReciprocalSelection

def lower {m : ℕ} : Fin m ↪ Fin (m+m) := Fin.castAddEmb m

def upper {m : ℕ} : Fin m ↪ Fin (m+m) := lower.trans Fin.revPerm.toEmbedding

@[simp] private theorem lower_val {m : ℕ} (i : Fin m) : (lower i).val = i.val := rfl

theorem upper_eq_rev {m : ℕ} (i : Fin m) : upper i = (lower i).rev := rfl

theorem lower_ne_upper {m : ℕ} (i j : Fin m) : lower i ≠ upper j := by
  intro he
  have := congrArg Fin.val he
  simp only [lower_val, upper_eq_rev, Fin.val_rev] at this
  have := i.isLt
  have := j.isLt
  omega

/-- The signed label specifies lower-only and upper-only pair indices.
The full zero pairs form the finset F. -/
def selection {m : ℕ} (A B F : Finset (Fin m)) : Finset (Fin (m+m)) :=
  ((A ∪ F).map lower) ∪ ((B ∪ F).map upper)

@[simp] private theorem lower_mem_selection {m : ℕ} {A B F : Finset (Fin m)} {i : Fin m} :
    lower i ∈ selection A B F ↔ i ∈ A ∨ i ∈ F := by
  simp [selection, mem_map,
    show ∀ j : Fin m, upper j ≠ lower i from fun j => (lower_ne_upper i j).symm]

@[simp] private theorem upper_mem_selection {m : ℕ} {A B F : Finset (Fin m)} {i : Fin m} :
    upper i ∈ selection A B F ↔ i ∈ B ∨ i ∈ F := by
  simp only [selection, mem_union, mem_map]
  simp [lower_ne_upper, EmbeddingLike.apply_eq_iff_eq]

private theorem endpoints_cover {m : ℕ} (i : Fin (m+m)) :
    (∃ j, lower j = i) ∨ (∃ j, upper j = i) := by
  by_cases hi : i.val < m
  · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · have hj : i.rev.val < m := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    exact Or.inr ⟨⟨i.rev.val, hj⟩, by
      rw [upper_eq_rev, show lower (⟨i.rev.val, hj⟩ : Fin m) = i.rev from Fin.ext rfl,
        Fin.rev_rev]⟩

/-- Every far subset has a signed label and compatible full zero pairs. -/
theorem decompose_selection {m : ℕ} (S : Finset (Fin (m+m))) :
    ∃ A B F : Finset (Fin m), Disjoint A B ∧ F ⊆ (A ∪ B)ᶜ ∧
      S = selection A B F := by
  let A := (univ : Finset (Fin m)).filter fun i => lower i ∈ S ∧ upper i ∉ S
  let B := (univ : Finset (Fin m)).filter fun i => upper i ∈ S ∧ lower i ∉ S
  let F := (univ : Finset (Fin m)).filter fun i => lower i ∈ S ∧ upper i ∈ S
  refine ⟨A, B, F, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i
    simp only [A, B, mem_filter, mem_univ, true_and]
    tauto
  · intro i
    simp only [F, A, B, mem_filter, mem_univ, true_and, mem_compl, mem_union]
    tauto
  · ext i
    rcases endpoints_cover i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [lower_mem_selection, upper_mem_selection, A, B, F, mem_filter,
        mem_univ, true_and] <;> tauto

private theorem full_iff {m : ℕ} {A B F : Finset (Fin m)}
    (hab : Disjoint A B) (i : Fin m) :
    lower i ∈ selection A B F ∧ upper i ∈ selection A B F ↔ i ∈ F := by
  simp only [lower_mem_selection, upper_mem_selection]
  constructor
  · rintro ⟨ha | hf, hb | hf⟩
    · exact False.elim (Finset.disjoint_left.mp hab ha hb)
    · exact hf
    · exact hf
    · exact hf
  · intro hf
    exact ⟨Or.inr hf, Or.inr hf⟩

theorem selection_unique {m : ℕ} {A B F A' B' F' : Finset (Fin m)}
    (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hf : F ⊆ (A ∪ B)ᶜ) (hf' : F' ⊆ (A' ∪ B')ᶜ)
    (he : selection A B F = selection A' B' F') : A = A' ∧ B = B' ∧ F = F' := by
  have hF : F = F' := by
    ext i
    rw [← full_iff hab, ← full_iff hab', he]
  subst F'
  have hlo (i : Fin m) : (i ∈ A ∨ i ∈ F) ↔ (i ∈ A' ∨ i ∈ F) := by
    rw [← lower_mem_selection (B := B), ← lower_mem_selection (B := B'), he]
  have hup (i : Fin m) : (i ∈ B ∨ i ∈ F) ↔ (i ∈ B' ∨ i ∈ F) := by
    rw [← upper_mem_selection (A := A), ← upper_mem_selection (A := A'), he]
  refine ⟨?_, ?_, rfl⟩
  · ext i
    by_cases h : i ∈ F
    · exact iff_of_false (fun ha => mem_compl.mp (hf h) (mem_union_left _ ha))
        (fun ha => mem_compl.mp (hf' h) (mem_union_left _ ha))
    · simpa [h] using hlo i
  · ext i
    by_cases h : i ∈ F
    · exact iff_of_false (fun hb => mem_compl.mp (hf h) (mem_union_right _ hb))
        (fun hb => mem_compl.mp (hf' h) (mem_union_right _ hb))
    · simpa [h] using hup i

private theorem selection_card {m : ℕ} {A B F : Finset (Fin m)} (hf : F ⊆ (A ∪ B)ᶜ) :
    (selection A B F).card = A.card + B.card + 2*F.card := by
  have hdis : Disjoint F (A ∪ B) := disjoint_of_subset_left hf disjoint_compl_left
  rw [selection, card_union_of_disjoint, card_map, card_map,
    card_union_of_disjoint (hdis.mono_right subset_union_left).symm,
    card_union_of_disjoint (hdis.mono_right subset_union_right).symm]
  · omega
  · rw [Finset.disjoint_left]
    intro i hil hir
    obtain ⟨j, _, rfl⟩ := mem_map.mp hil
    obtain ⟨k, _, hk⟩ := mem_map.mp hir
    exact lower_ne_upper j k hk.symm

private theorem near_sizes {m : ℕ} {A B : Finset (Fin m)} (hab : Disjoint A B) (h : ℕ) :
    (∃ F ⊆ (A ∪ B)ᶜ, h = 2*m - (selection A B F).card) ↔
      A.card+B.card ≤ h ∧ h ≤ 2*m-(A.card+B.card) ∧
        h % 2 = (A.card+B.card) % 2 := by
  have hj : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hab
  have hcard : ((A ∪ B)ᶜ).card = m - (A.card + B.card) := by rw [card_compl, Fintype.card_fin, hj]
  have hbound : A.card + B.card ≤ m := by
    simpa only [Fintype.card_fin, hj] using card_le_univ (A ∪ B)
  rw [← size_iff hbound]
  constructor
  · rintro ⟨F, hf, rfl⟩
    have hF := card_le_card hf
    rw [hcard] at hF
    exact ⟨F.card, hF, by rw [selection_card hf]; omega⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨F, hF, hfc⟩ := exists_subset_card_eq (s := (A ∪ B)ᶜ) (n := f)
      (by simpa only [hcard] using hf)
    exact ⟨F, hF, by rw [selection_card hF, hfc]; omega⟩

private theorem selection_insert {m : ℕ} (A B F : Finset (Fin m)) (i : Fin m) :
    selection A B (insert i F) = insert (lower i) (insert (upper i) (selection A B F)) := by
  ext a
  rcases endpoints_cover a with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [lower_mem_selection, mem_insert, EmbeddingLike.apply_eq_iff_eq,
      lower_ne_upper, false_or]
    tauto
  · simp only [upper_mem_selection, mem_insert, EmbeddingLike.apply_eq_iff_eq,
      show ∀ j k : Fin m, upper j ≠ lower k from fun j k => (lower_ne_upper k j).symm,
      false_or]
    tauto

private theorem selection_crossings_mod_two {m : ℕ} {A B F : Finset (Fin m)}
    (hf : F ⊆ (A ∪ B)ᶜ) :
    crossings (selection A B F) % 2 = crossings (selection A B ∅) % 2 := by
  induction F using Finset.induction_on with
  | empty => rfl
  | @insert i F hi ih =>
    have hfree := mem_compl.mp (hf (mem_insert_self i F))
    have ha : i ∉ A := fun h => hfree (mem_union_left _ h)
    have hb : i ∉ B := fun h => hfree (mem_union_right _ h)
    have hL : lower i ∉ selection A B F := by simp [ha, hi]
    have hU : upper i ∉ selection A B F := by simp [hb, hi]
    rw [selection_insert]
    exact (crossings_mod_two_insert_pair (by omega) _ (lower i) hL hU
      (lower_ne_upper i i)).trans (ih (fun _ h => hf (mem_insert_of_mem h)))

/-- Full pairs contribute one to the base product in any commutative monoid. -/
theorem selection_prod {m : ℕ} {M : Type*} [CommMonoid M]
    (q : Fin (m+m) → M) (hq : ∀ i, q (lower i) * q (upper i) = 1)
    {A B F : Finset (Fin m)} (hf : F ⊆ (A ∪ B)ᶜ) :
    (∏ i ∈ selection A B F, q i) = ∏ i ∈ selection A B ∅, q i := by
  induction F using Finset.induction_on with
  | empty => rfl
  | @insert i F hi ih =>
    have hfree := mem_compl.mp (hf (mem_insert_self i F))
    have ha : i ∉ A := fun h => hfree (mem_union_left _ h)
    have hb : i ∉ B := fun h => hfree (mem_union_right _ h)
    have hU : upper i ∉ selection A B F := by simp [hb, hi]
    have hL : lower i ∉ insert (upper i) (selection A B F) := by
      simp [lower_ne_upper, ha, hi]
    rw [selection_insert, prod_insert hL, prod_insert hU, ← mul_assoc, hq, one_mul]
    exact ih (fun _ h => hf (mem_insert_of_mem h))

end ReciprocalSelection

end

section

open Finset Polynomial

namespace ReciprocalSelection

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Inversion reverses the increasing enumeration of a finite negative
root set closed under inversion. -/
theorem reciprocal_at_reverse {r : ℕ} {q : Fin r → K}
    (hq : StrictMono q) (hneg : ∀ i, q i < 0)
    (hclosed : ∀ i, ∃ j, q j = (q i)⁻¹) (i : Fin r) :
    q i.rev = (q i)⁻¹ := by
  classical
  let f : Fin r → Fin r := fun j => (hclosed j.rev).choose
  have hf (j : Fin r) : q (f j) = (q j.rev)⁻¹ := (hclosed j.rev).choose_spec
  have hmono : StrictMono f := by
    intro a b hab
    apply (hq.lt_iff_lt).mp
    rw [hf, hf]
    exact (inv_lt_inv_of_neg (hneg _) (hneg _)).mpr (hq (Fin.rev_lt_rev.mpr hab))
  simpa only [hmono.apply_eq (x := i.rev), Fin.rev_rev] using hf i.rev

def crossProduct {r : ℕ} (q : Fin r → K) (S : Finset (Fin r)) : K :=
  ∏ i ∈ S, ∏ j ∈ Sᶜ, (q i - q j)

/-- Normalizes the sign of the selected-minus-unselected cross product. -/
private theorem crossProduct_signed_pos {r : ℕ} {q : Fin r → K} (hq : StrictMono q)
    (S : Finset (Fin r)) :
    0 < (-1 : K)^crossings S * crossProduct q S := by
  unfold crossings crossProduct
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_pos
  intro i hi
  rw [← prod_const]
  rw [prod_filter]
  rw [← prod_mul_distrib]
  apply prod_pos
  intro j hj
  by_cases h : i < j
  · rw [ite_eq_left h, neg_one_mul, neg_pos]
    exact sub_neg.mpr (hq h)
  · rw [ite_eq_right h, one_mul]
    have hne : j ≠ i := fun he => mem_compl.mp hj (he ▸ hi)
    exact sub_pos.mpr (hq (lt_of_le_of_ne (le_of_not_gt h) hne))

def farWeight {r : ℕ} (q : Fin r → K) (S : Finset (Fin r)) : K :=
  (2 : K)⁻¹ ^ r *
    (∏ i ∈ S, (1-q i)^(r-S.card)) *
    (∏ j ∈ Sᶜ, (1-q j)^S.card) / crossProduct q S

theorem farWeight_signed_pos {r : ℕ} {q : Fin r → K} (hq : StrictMono q)
    (hneg : ∀ i, q i < 0) (S : Finset (Fin r)) :
    0 < (-1 : K)^crossings S * farWeight q S := by
  have hd := crossProduct_signed_pos hq S
  have hnum : 0 < (2 : K)⁻¹ ^ r *
      (∏ i ∈ S, (1-q i)^(r-S.card)) * (∏ j ∈ Sᶜ, (1-q j)^S.card) := by
    have htwo : (0 : K) < 2 := zero_lt_two
    have hpos (i : Fin r) : 0 < 1-q i :=
      sub_pos.mpr ((hneg i).trans zero_lt_one)
    exact mul_pos (mul_pos (pow_pos (inv_pos.mpr htwo) _) (prod_pos fun i _ =>
      pow_pos (hpos i) _)) (prod_pos fun j _ => pow_pos (hpos j) _)
  unfold farWeight
  rw [← mul_div_assoc]
  -- Multiply the numerator and denominator by the same sign.
  let sg : K := (-1)^crossings S
  change 0 < sg * _ / crossProduct q S
  have hsg : sg * sg = 1 := by
    dsimp [sg]
    rw [← mul_pow]
    simp
  rw [show crossProduct q S = sg * (sg * crossProduct q S) by
    rw [← mul_assoc, hsg, one_mul]]
  rw [mul_div_mul_left _ _ (fun h => by simp [h] at hsg)]
  exact div_pos hnum hd

def factorialRatio (s h : ℕ) : K :=
  ∏ i : Fin h, ((i.val.factorial : K) / ((s+i.val).factorial : K))

private theorem factorialRatio_pos (s h : ℕ) : (0 : K) < factorialRatio s h := by
  apply prod_pos
  intro i _
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Sums the fixed-selection finite-part polynomials. Their top coefficients
lie in the ordered field, and the polynomials may live over a larger field. -/
theorem signedMode_exact_degree {L : Type*} [Field L] (ι : K →+* L)
    {m : ℕ} {A B : Finset (Fin m)} (hab : Disjoint A B)
    {q : Fin (m+m) → K} (hq : StrictMono q) (hneg : ∀ i, q i < 0)
    (P : Finset (Fin (m+m)) → L[X])
    (hbound : ∀ S, (P S).natDegree ≤ S.card * (2*m-S.card))
    (htop : ∀ S, (P S).coeff (S.card * (2*m-S.card)) =
      ι (farWeight q S * factorialRatio S.card (2*m-S.card))) :
    let d := maxDegree m (A.card+B.card)
    let I := ((A ∪ B)ᶜ).powerset
    let Q := ∑ F ∈ I, P (selection A B F)
    let W := ∑ F ∈ I with poleDegree m (2*m-(selection A B F).card) = d,
      farWeight q (selection A B F) *
        factorialRatio (selection A B F).card (2*m-(selection A B F).card)
    Q.coeff d = ι W ∧
      0 < (-1 : K)^crossings (selection A B ∅) * W ∧ Q.natDegree = d := by
  let d := maxDegree m (A.card+B.card)
  let I := ((A ∪ B)ᶜ).powerset
  let S := selection A B
  let h (F : Finset (Fin m)) := 2*m-(S F).card
  let Q := ∑ F ∈ I, P (S F)
  let w (F : Finset (Fin m)) := farWeight q (S F) * factorialRatio (S F).card (h F)
  let W := ∑ F ∈ I with poleDegree m (h F) = d, w F
  let sg : K := (-1)^crossings (S ∅)
  change Q.coeff d = ι W ∧ 0 < sg * W ∧ Q.natDegree = d
  have hj : A.card + B.card ≤ m := by
    simpa only [Fintype.card_fin, card_union_of_disjoint hab] using card_le_univ (A ∪ B)
  have heq (F : Finset (Fin m)) : poleDegree m (h F) = (S F).card * h F := by
    have hc : (S F).card ≤ 2*m := by
      simpa only [Fintype.card_fin, Nat.two_mul] using card_le_univ (S F)
    unfold poleDegree h
    rw [show 2*m-(2*m-(S F).card) = (S F).card by omega, mul_comm]
  have hd (F : Finset (Fin m)) (hf : F ∈ I) : poleDegree m (h F) ≤ d := by
    obtain ⟨_, hhi, he⟩ := (near_sizes hab (h F)).mp ⟨F, mem_powerset.mp hf, rfl⟩
    exact poleDegree_le_max hhi he
  have hdeg (F : Finset (Fin m)) : (P (S F)).natDegree ≤ poleDegree m (h F) := by
    rw [heq]
    exact hbound _
  have hcoeff : Q.coeff d = ι W := by
    unfold Q W
    rw [finsetSum_coeff, map_sum, sum_filter]
    apply sum_congr rfl
    intro F hF
    rcases (hd F hF).lt_or_eq with hlt | he
    · rw [coeff_eq_zero_of_natDegree_lt ((hdeg F).trans_lt hlt),
        ite_eq_right hlt.ne]
    · rw [ite_eq_left he]
      rw [← he, heq]
      exact htop _
  have hpos : 0 < sg * W := by
    unfold W
    rw [Finset.mul_sum]
    apply sum_pos
    · intro F hF
      have hf := mem_powerset.mp (mem_filter.mp hF).1
      have hs : sg = (-1 : K)^crossings (S F) := by
        dsimp [sg]
        rw [neg_one_pow_eq_pow_mod_two (crossings (S ∅)),
          neg_one_pow_eq_pow_mod_two (crossings (S F)), selection_crossings_mod_two hf]
      rw [hs]
      change 0 < (-1 : K)^crossings (S F) *
        (farWeight q (S F) * factorialRatio (S F).card (h F))
      rw [← mul_assoc]
      exact mul_pos (farWeight_signed_pos hq hneg _) (factorialRatio_pos _ _)
    · let k := if (A.card+B.card) % 2 = m % 2 then m else m-1
      have hk : ∃ f ≤ m-(A.card+B.card), k = 2*m-(A.card+B.card)-2*f := by
        have ha := maximizing_sizes_attainable hj
        by_cases he : (A.card+B.card) % 2 = m % 2
        · simp only [he, ite_true] at ha
          simpa only [k, he, ite_true] using ha
        · simp only [he, ite_false] at ha
          simpa only [k, he, ite_false] using ha.1
      have hs := (size_iff hj).mp hk
      obtain ⟨F, hf, hF⟩ := (near_sizes hab k).mpr hs
      have he : poleDegree m k = d := (maximizing_iff hs.2.1 hs.2.2).mpr (by
        dsimp [k]
        split
        · rfl
        · exact Or.inl rfl)
      exact ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hf, by simpa only [h, S, ← hF] using he⟩⟩
  refine ⟨hcoeff, hpos, natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_⟩
  · apply natDegree_sum_le_of_forall_le _
    intro F hF
    exact (hdeg F).trans (hd F hF)
  · rw [hcoeff]
    intro hz
    have hW : W ≠ 0 := by
      intro hzero
      simp [hzero] at hpos
    have hone := congrArg ι (mul_inv_cancel₀ hW)
    rw [map_mul, hz, zero_mul, map_one] at hone
    exact zero_ne_one hone

end ReciprocalSelection

end

section

open Finset

namespace ReciprocalSelection

/-- None contributes a zero coordinate. Some false and some true are the
lower-only and upper-only choices. -/
abbrev SignedLabel (m : ℕ) := Fin m → Option Bool

def lowerOnly {m : ℕ} (e : SignedLabel m) : Finset (Fin m) :=
  univ.filter fun i => e i = some false

def upperOnly {m : ℕ} (e : SignedLabel m) : Finset (Fin m) :=
  univ.filter fun i => e i = some true

def zeroCount {m : ℕ} (e : SignedLabel m) : ℕ :=
  (univ.filter fun i => e i = none).card

theorem disjoint_only {m : ℕ} (e : SignedLabel m) : Disjoint (lowerOnly e) (upperOnly e) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [lowerOnly, upperOnly, mem_filter, mem_univ, true_and] at hi hj
  rw [hi] at hj
  contradiction

private theorem zeroCount_add_support {m : ℕ} (e : SignedLabel m) :
    zeroCount e + ((lowerOnly e).card + (upperOnly e).card) = m := by
  have hu : univ.filter (fun i => e i ≠ none) = lowerOnly e ∪ upperOnly e := by
    ext i
    cases h : e i with
    | none => simp [lowerOnly, upperOnly, h]
    | some b => cases b <;> simp [lowerOnly, upperOnly, h]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => e i = none)
  rw [hu, card_union_of_disjoint (disjoint_only e), card_univ, Fintype.card_fin] at h
  exact h

private theorem sum_signs (m : ℕ) :
    ∑ e : SignedLabel m, (-1 : ℤ)^zeroCount e = 1 := by
  let w (a : Option Bool) : ℤ := if a = none then -1 else 1
  have hw (e : SignedLabel m) : (∏ i, w (e i)) = (-1 : ℤ)^zeroCount e := by
    unfold w zeroCount
    rw [← prod_filter, prod_const]
  simp_rw [← hw]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Option Bool) => w a)]
  have hsum : (∑ a : Option Bool, w a) = 1 := by decide
  simp only [hsum, prod_const_one]

private theorem multiplicity_formula {m : ℕ} (e : SignedLabel m) :
    maxDegree m ((lowerOnly e).card + (upperOnly e).card) + 1 =
      m*m + if zeroCount e % 2 = 0 then 1 else 0 := by
  have h := zeroCount_add_support e
  unfold maxDegree
  by_cases he : zeroCount e % 2 = 0
  · have hp : ((lowerOnly e).card+(upperOnly e).card) % 2 = m % 2 := by omega
    simp [he, hp]
  · have hp : ((lowerOnly e).card+(upperOnly e).card) % 2 ≠ m % 2 := by omega
    have hm : 1 ≤ m := by omega
    have hms := Nat.mul_le_mul hm hm
    simp only [hp, he, ite_false, add_zero]
    omega

theorem sum_multiplicities (m : ℕ) :
    (∑ e : SignedLabel m, (maxDegree m ((lowerOnly e).card + (upperOnly e).card) + 1)) =
      ((2*m*m+1)*3^m+1)/2 := by
  have hcard : Fintype.card (SignedLabel m) = 3^m := by
    rw [Fintype.card_pi_const, Fintype.card_option, Fintype.card_bool]
  let evenCount := ∑ e : SignedLabel m, if zeroCount e % 2 = 0 then 1 else 0
  have heven : 2*evenCount = 3^m+1 := by
    have hsingle (e : SignedLabel m) :
        2 * (if zeroCount e % 2 = 0 then (1 : ℤ) else 0) =
          1 + (-1 : ℤ)^zeroCount e := by
      rw [neg_one_pow_eq_pow_mod_two]
      by_cases hz : zeroCount e % 2 = 0
      · simp [hz]
      · have hz' : zeroCount e % 2 = 1 := by omega
        simp [hz']
    have hs := sum_congr (s₁ := (univ : Finset (SignedLabel m))) rfl (fun e _ => hsingle e)
    rw [← mul_sum, sum_add_distrib, sum_signs, sum_const, card_univ, hcard, nsmul_one] at hs
    exact_mod_cast hs
  simp only [multiplicity_formula, sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul]
  change 3^m * (m*m) + evenCount = _
  rw [show (2*m*m+1)*3^m+1 = 2*(3^m*(m*m)) + (3^m+1) by ring, ← heven]
  omega

variable {K : Type*} [Field K] {m : ℕ}

/-- The base indexed by the existing signed labels uses their representative selection. -/
noncomputable def signedNumericBase (x : K) (q : Fin (m + m) → K) (e : SignedLabel m) : K :=
  x * ∏ i ∈ selection (lowerOnly e) (upperOnly e) ∅, q i

end ReciprocalSelection

end
