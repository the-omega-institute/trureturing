/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.Coset.Card]
   utility: none
   digest: Many shifts with small overlaps force a nearby periodic half-set. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The periodic half-set in the large exceptional-shift case of Question 6.7. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset
open scoped BigOperators Pointwise

variable {n : ℕ} [NeZero n]

private theorem card_finset_le_subgroup (A : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (hA : ∀ a ∈ A, a ∈ H) : A.card ≤ Nat.card H := by
  classical
  rw [← Fintype.card_coe A, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun a : A => (⟨a.val, hA _ a.prop⟩ : H))
    (fun a b he => Subtype.ext (congrArg (fun z : H => (z : ZMod n)) he))

omit [NeZero n] in
private theorem card_le_edit_add (S T : Finset (ZMod n)) : S.card ≤ T.card + editCount S T := by
  have h := card_le_card_sdiff_add_card (s := S) (t := T)
  unfold editCount
  omega

omit [NeZero n] in
private theorem editCount_comm (S T : Finset (ZMod n)) : editCount S T = editCount T S := by
  simp [editCount, Nat.add_comm]

omit [NeZero n] in
/-- Changing generators alters the representation count by at most twice the edit count. -/
theorem representations_le_edit (S T : Finset (ZMod n)) (t : ZMod n) :
    (representations T t).card ≤ (representations S t).card + 2 * editCount S T := by
  let E := T \ S
  have hsub : representations T t ⊆ representations S t ∪ (E ∪ E.image (fun x => t - x)) := by
    intro x hx
    obtain ⟨hxT, hyT⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · by_cases hyS : t - x ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS, hyS⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨t - x, mem_sdiff.mpr ⟨hyT, hyS⟩, by abel⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hxT, hxS⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (representations S t) (E ∪ E.image (fun x => t - x))
  have h3 := card_union_le E (E.image (fun x => t - x))
  have h4 := card_image_le (s := E) (f := fun x => t - x)
  unfold editCount
  dsimp [E] at *
  omega

omit [NeZero n] in
private theorem overlap_invariant (T : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (hT : ∀ a ∈ H, translate T a = T) (t : ZMod n) :
    ∀ a ∈ H, translate (T ∩ translate T t) a = T ∩ translate T t := by
  intro a ha
  have hcomm : translate (translate T t) a = translate T t := by
    rw [translate_translate, add_comm t a, ← translate_translate, hT a ha]
  ext x
  simp only [mem_translate, mem_inter]
  have h1 : x - a ∈ T ↔ x ∈ T := by rw [← mem_translate, hT a ha]
  have h2 : x - a ∈ translate T t ↔ x ∈ translate T t := by rw [← mem_translate, hcomm]
  exact and_congr h1 (by simpa only [mem_translate] using h2)

private theorem translate_eq_compl_of_zero_overlap (T : Finset (ZMod n)) (t : ZMod n)
    (hhalf : 2 * T.card = n) (hzero : (T ∩ translate T t).card = 0) :
    translate T t = univ \ T := by
  apply eq_of_subset_of_card_le
  · intro x hx
    have hi : T ∩ translate T t = ∅ := card_eq_zero.mp hzero
    have hn : x ∉ T := fun h => by
      have hm := mem_inter.mpr ⟨h, hx⟩
      rw [hi] at hm
      exact notMem_empty _ hm
    exact mem_sdiff.mpr ⟨mem_univ _, hn⟩
  · rw [card_translate, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
    omega

/-- If more than 25r shifts have at most r representations, there is a
symmetric subgroup-periodic half-set at edit distance strictly below 12|H|/25.
Every one of the specified shifts translates it to its complement. -/
theorem exists_periodic_half_set (S T : Finset (ZMod n)) (r : ℕ)
    (hs : ∀ x ∈ S, -x ∈ S) (hdense : n ≤ 2 * S.card)
    (hlarge : 25 * r < T.card)
    (hsmall : ∀ t ∈ T, (representations S t).card ≤ r) :
    ∃ (H : AddSubgroup (ZMod n)) (S₀ : Finset (ZMod n)),
      25 * r < Nat.card H ∧
      (∀ a ∈ H, translate S₀ a = S₀) ∧
      (∀ x ∈ S₀, -x ∈ S₀) ∧
      25 * editCount S S₀ < 12 * Nat.card H ∧
      2 * S₀.card = n ∧
      ∀ t ∈ T, translate S₀ t = univ \ S₀ := by
  classical
  let A := T - T
  let H := AddSubgroup.closure (A : Set (ZMod n))
  let S₀ := majority S H
  let h := Nat.card H
  let : Fintype H := Fintype.ofFinite H
  have hpos : 0 < h := Nat.card_pos
  have hT : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hT
  have hA₀ : 0 ∈ A := by
    exact Finset.mem_sub.mpr ⟨t₀, ht₀, t₀, ht₀, sub_self _⟩
  have hAs : ∀ a ∈ A, -a ∈ A := by
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp ha
    exact Finset.mem_sub.mpr ⟨y, hy, x, hx, by abel⟩
  have hAc : T.card ≤ A.card := by
    have hsub : T.image (fun x => x - t₀) ⊆ A := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact Finset.mem_sub.mpr ⟨x, hx, t₀, ht₀, rfl⟩
    have he : (T.image (fun x => x - t₀)).card = T.card := by
      apply card_image_of_injective
      intro a b he
      exact sub_left_inj.mp he
    simpa [he] using card_le_card hsub
  have hAh : A.card ≤ h :=
    card_finset_le_subgroup A H (fun _ ha => AddSubgroup.subset_closure ha)
  have hAr : 25 * r < A.card := hlarge.trans_le hAc
  have hhr : 25 * r < h := hAr.trans_le hAh
  have hK : ∀ a ∈ A, shiftLoss S a ≤ 2 * r := by
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp ha
    have h := shiftLoss_sub_le S hs hdense x y
    have hx' := hsmall x hx
    have hy' := hsmall y hy
    omega
  have hLoss (b : H) : 25 * shiftLoss S (-(b : ZMod n)) < 6 * h := by
    obtain ⟨q, hq, hl⟩ := subgroup_shiftLoss_bound S A hA₀ hAs (2 * r) hK _
      (H.neg_mem b.prop)
    calc
      _ ≤ 25 * (2 * r * q) := Nat.mul_le_mul_left _ hl
      _ = 2 * (q * (25 * r)) := by ac_rfl
      _ ≤ 2 * (q * A.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAr.le)
      _ < 2 * (3 * h) := Nat.mul_lt_mul_of_pos_left hq (by decide)
      _ = 6 * h := by omega
  have havg : 25 * ∑ b : H, shiftLoss S (-(b : ZMod n)) < 6 * h * h := by
    rw [mul_sum]
    calc
      _ < ∑ _b : H, 6 * h := sum_lt_sum_of_nonempty univ_nonempty (fun b _ => hLoss b)
      _ = _ := by simp [← Nat.card_eq_fintype_card, h, Nat.mul_comm]
  have hedit : 25 * editCount S S₀ < 12 * h := by
    have he := majority_edit_bound S H
    change h * editCount S S₀ ≤ 2 * ∑ b : H, shiftLoss S (-(b : ZMod n)) at he
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    calc
      h * (25 * editCount S S₀) = 25 * (h * editCount S S₀) := by ac_rfl
      _ ≤ 25 * (2 * ∑ b : H, shiftLoss S (-(b : ZMod n))) := Nat.mul_le_mul_left _ he
      _ = 2 * (25 * ∑ b : H, shiftLoss S (-(b : ZMod n))) := by ac_rfl
      _ < 2 * (6 * h * h) := Nat.mul_lt_mul_of_pos_left havg (by decide)
      _ = h * (12 * h) := by ac_rfl
  obtain ⟨hperiod, hsym⟩ := majority_invariant S H hs
  have hupper : 2 * S.card ≤ n + r :=
    (card_representations_lower S t₀).trans (Nat.add_le_add_left (hsmall t₀ ht₀) _)
  have hin : S.card ≤ S₀.card + editCount S S₀ := card_le_edit_add _ _
  have hout : S₀.card ≤ S.card + editCount S S₀ := by
    simpa only [editCount_comm S₀ S] using card_le_edit_add S₀ S
  have hclose₁ : 2 * S₀.card < n + h := by omega
  have hclose₂ : n < 2 * S₀.card + h := by omega
  have hdvd : h ∣ 2 * S₀.card :=
    dvd_mul_of_dvd_right (card_dvd_of_invariant S₀ H hperiod) 2
  have hdvdn : h ∣ n := by
    have hh := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_eq_fintype_card (α := ZMod n), ZMod.card] at hh
    exact ⟨_, hh.trans (Nat.mul_comm _ _)⟩
  have hhalf : 2 * S₀.card = n := by
    rcases lt_trichotomy (2 * S₀.card) n with hl | he | hg
    · have hle := Nat.le_of_dvd (show 0 < n - 2 * S₀.card by omega) (Nat.dvd_sub hdvdn hdvd)
      omega
    · exact he
    · have hle := Nat.le_of_dvd (show 0 < 2 * S₀.card - n by omega) (Nat.dvd_sub hdvd hdvdn)
      omega
  refine ⟨H, S₀, hhr, hperiod, hsym, hedit, hhalf, ?_⟩
  intro t ht
  have ho := representations_le_edit S S₀ t
  rw [representations_eq_inter S₀ hsym] at ho
  have hsmall' := hsmall t ht
  have hlt : (S₀ ∩ translate S₀ t).card < h := by omega
  have hz : (S₀ ∩ translate S₀ t).card = 0 := by
    by_contra hn
    have hh := card_dvd_of_invariant (S₀ ∩ translate S₀ t) H (overlap_invariant S₀ H hperiod t)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hh)
  exact translate_eq_compl_of_zero_overlap S₀ t hhalf hz

/-- The full group of translations preserving a finite set. -/
def periodSubgroup (T : Finset (ZMod n)) : AddSubgroup (ZMod n) where
  carrier := {a | translate T a = T}
  zero_mem' := by
    change translate T 0 = T
    ext x
    simp [mem_translate]
  add_mem' := by
    intro a b ha hb
    change translate T a = T at ha
    change translate T b = T at hb
    change translate T (a + b) = T
    rw [← translate_translate, ha, hb]
  neg_mem' := by
    intro a ha
    change translate T a = T at ha
    change translate T (-a) = T
    calc
      translate T (-a) = translate (translate T a) (-a) := congrArg (translate · (-a)) ha.symm
      _ = T := by rw [translate_translate, add_neg_cancel]; simp [translate]

/-- All complementing shifts form one coset of the full period subgroup. -/
theorem complement_shifts_card (T : Finset (ZMod n)) (t₀ : ZMod n)
    (ht₀ : translate T t₀ = univ \ T) :
    Nat.card {t : ZMod n // translate T t = univ \ T} = Nat.card (periodSubgroup T) := by
  classical
  let P := periodSubgroup T
  have he (t : ZMod n) : translate T t = univ \ T ↔ t - t₀ ∈ P := by
    change translate T t = univ \ T ↔ translate T (t - t₀) = T
    constructor
    · intro h
      rw [sub_eq_add_neg, ← translate_translate, h, ← ht₀, translate_translate, add_neg_cancel]
      simp [translate]
    · intro h
      have hh := congrArg (translate · t₀) h
      rw [translate_translate, sub_add_cancel, ht₀] at hh
      exact hh
  apply Nat.card_congr
  exact {
    toFun := fun t => ⟨t.val - t₀, (he t.val).mp t.prop⟩
    invFun := fun a => ⟨a.val + t₀, (he _).mpr (by simp)⟩
    left_inv := by intro t; apply Subtype.ext; simp
    right_inv := by intro a; apply Subtype.ext; simp }

/-- Every shift outside the complementing coset has representation count
at least the period-subgroup size less twice the edit count. -/
theorem noncomplement_overlap_bound (S T : Finset (ZMod n))
    (hs : ∀ x ∈ T, -x ∈ T) (hhalf : 2 * T.card = n)
    (t : ZMod n) (ht : translate T t ≠ univ \ T) :
    Nat.card (periodSubgroup T) ≤ (representations S t).card + 2 * editCount S T := by
  let P := periodSubgroup T
  have hpos : 0 < (T ∩ translate T t).card := by
    by_contra! hn
    exact ht (translate_eq_compl_of_zero_overlap T t hhalf (Nat.eq_zero_of_le_zero hn))
  have hp : ∀ a ∈ P, translate T a = T := fun _ ha => ha
  have hdvd := card_dvd_of_invariant (T ∩ translate T t) P (overlap_invariant T P hp t)
  have h := Nat.le_of_dvd hpos hdvd
  rw [← representations_eq_inter T hs] at h
  exact h.trans (representations_le_edit S T t)

/-- The finite structural alternative supplies a full period subgroup, a
single coset of complementing shifts, and a strict lower bound on every other overlap. -/
theorem large_exceptional_set_structure (S T : Finset (ZMod n)) (r : ℕ)
    (hs : ∀ x ∈ S, -x ∈ S) (hdense : n ≤ 2 * S.card)
    (hlarge : 25 * r < T.card)
    (hsmall : ∀ t ∈ T, (representations S t).card ≤ r) :
    ∃ S₀ : Finset (ZMod n),
      let m := Nat.card (periodSubgroup S₀)
      25 * r < m ∧
      (∀ x ∈ S₀, -x ∈ S₀) ∧
      2 * S₀.card = n ∧
      25 * editCount S S₀ < 12 * m ∧
      (∀ t ∈ T, translate S₀ t = univ \ S₀) ∧
      Nat.card {t : ZMod n // translate S₀ t = univ \ S₀} = m ∧
      ∀ t : ZMod n, translate S₀ t ≠ univ \ S₀ →
        m < 25 * (representations S t).card := by
  obtain ⟨H, S₀, hh, hp, hsym, he, hhalf, ht⟩ :=
    exists_periodic_half_set S T r hs hdense hlarge hsmall
  have hHP : H ≤ periodSubgroup S₀ := hp
  have hm : Nat.card H ≤ Nat.card (periodSubgroup S₀) :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hHP) (AddSubgroup.inclusion_injective hHP)
  have hem : 25 * editCount S S₀ < 12 * Nat.card (periodSubgroup S₀) := by omega
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := card_pos.mp (by omega)
  refine ⟨S₀, hh.trans_le hm, hsym, hhalf, hem, ht, complement_shifts_card S₀ t₀ (ht t₀ ht₀), ?_⟩
  intro t hnon
  have h := noncomplement_overlap_bound S S₀ hsym hhalf t hnon
  omega

#print axioms large_exceptional_set_structure

#print axioms exists_periodic_half_set

end CirculantRainbow
