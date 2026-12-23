/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Piecewise, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.GroupTheory.Perm.Support, mathlib/module/Mathlib.Order.Interval.Finset.Fin, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Only adjacent swaps in the transfer interval contribute to the coefficient. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutations contributing to the Kravitz alternant coefficient

The two endpoint changes in issue #38890 increase an initial-segment sum
by one precisely at the cuts between the endpoints. The permutation
displacements are differences of these initial-segment excesses.
-/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

/-- Move one unit of size from row `r` to row `l`. -/
def transfer (lam : Fin n → ℤ) (l r : Fin n) (i : Fin n) : ℤ :=
  lam i + (if i = l then 1 else 0) - (if i = r then 1 else 0)

/-- The exponent required from the chromatic polynomial in the alternant term `σ`. -/
def displaced (lam : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  lam i + ((σ i : ℕ) : ℤ) - (i : ℕ)

private theorem sum_split_inter {α : Type*} [DecidableEq α]
    (f : α → ℤ) (s t : Finset α) :
    (∑ i ∈ s \ t, f i) + (∑ i ∈ s ∩ t, f i) = ∑ i ∈ s, f i := by
  have he : s \ (s ∩ t) = s \ t := by ext i; simp
  simpa only [he] using (sum_sdiff (f := f) (inter_subset_left : s ∩ t ⊆ s))

/-- Of all equally large subsets, a lower segment minimizes the sum of an increasing weight. -/
private theorem prefix_min {s t : Finset (Fin n)} (hcard : t.card = s.card)
    (f : Fin n → ℤ) (hf : Monotone f)
    (hcut : ∀ i ∈ s, ∀ j ∉ s, i < j) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ t, f i := by
  classical
  have hc : (s \ t).card = (t \ s).card := card_sdiff_eq_card_sdiff_iff.mpr hcard.symm
  have hs := sum_split_inter f s t
  have ht := sum_split_inter f t s
  rw [inter_comm t s] at ht
  have hrest : (∑ i ∈ s \ t, f i) ≤ ∑ i ∈ t \ s, f i := by
    by_cases he : (t \ s).Nonempty
    · let j := (t \ s).min' he
      have hj := mem_sdiff.mp (min'_mem (t \ s) he)
      calc
        (∑ i ∈ s \ t, f i) ≤ ∑ _i ∈ s \ t, f j :=
          sum_le_sum fun i hi => hf (hcut i (mem_sdiff.mp hi).1 j hj.2).le
        _ = ∑ _i ∈ t \ s, f j := by simp [hc]
        _ ≤ ∑ i ∈ t \ s, f i := sum_le_sum fun i hi => hf (min'_le _ _ hi)
    · rw [not_nonempty_iff_eq_empty] at he
      have hse : s \ t = ∅ := card_eq_zero.mp (by simpa [he] using hc)
      simp [he, hse]
  omega

private theorem sum_transfer (lam : Fin n → ℤ) (l r : Fin n) (s : Finset (Fin n)) :
    (∑ i ∈ s, transfer lam l r i) =
      (∑ i ∈ s, lam i) + (if l ∈ s then 1 else 0) - (if r ∈ s then 1 else 0) := by
  simp [transfer, sum_sub_distrib, sum_add_distrib, sum_ite_eq']

private theorem sum_value_comp (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (f : Fin n → ℤ) :
    (∑ i ∈ s, f (σ i)) = ∑ i ∈ s.map σ.toEmbedding, f i :=
  (sum_map s σ.toEmbedding f).symm

/-- Equality at a cut forces the permutation to preserve the prefix as a set. -/
private theorem preserve_prefix_of_zero (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (hcut : ∀ i ∈ s, ∀ j ∉ s, i < j)
    (hzero : (∑ i ∈ s, (((σ i).val : ℤ) - (i.val : ℤ))) = 0) :
    s.map σ.toEmbedding = s := by
  classical
  let t := s.map σ.toEmbedding
  let f (i : Fin n) := (i.val : ℤ) - (if i ∈ s then 0 else 1)
  have hf : Monotone f := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact le_rfl
    · change i.val < j.val at hij'
      dsimp only [f]
      split_ifs <;> omega
  have hmin := prefix_min (t := t) (card_map ..) f hf hcut
  have hs : (∑ i ∈ s, f i) = ∑ i ∈ s, (i.val : ℤ) := by
    apply sum_congr rfl
    intro i hi
    simp [f, hi]
  have ht : (∑ i ∈ t, f i) =
      (∑ i ∈ t, (i.val : ℤ)) - ((t.filter fun i => i ∉ s).card : ℤ) := by
    unfold f
    rw [sum_sub_distrib]
    congr 1
    have h (i : Fin n) : (if i ∈ s then (0 : ℤ) else 1) =
        if i ∉ s then 1 else 0 := by by_cases hi : i ∈ s <;> simp [hi]
    simp_rw [h]
    rw [← sum_filter, sum_const]
    simp
  rw [hs, ht] at hmin
  rw [sum_sub_distrib, sum_value_comp σ s (fun i => (i.val : ℤ))] at hzero
  change (∑ i ∈ t, (i.val : ℤ)) - (∑ i ∈ s, (i.val : ℤ)) = 0 at hzero
  have he : (t.filter fun i => i ∉ s) = ∅ := card_eq_zero.mp (by omega)
  have hsub : t ⊆ s := fun i hi => by
    by_contra hni
    have him : i ∈ t.filter fun j => j ∉ s := mem_filter.mpr ⟨hi, hni⟩
    simp [he] at him
  exact eq_of_subset_of_card_le hsub (card_map ..).symm.le

private theorem displacement_bounds {lam : Fin n → ℤ} {l r : Fin n} (hlr : l < r)
    (hμ : Antitone (transfer lam l r)) (σ τ : Equiv.Perm (Fin n))
    (h : ∀ i, displaced lam σ i = transfer lam l r (τ i)) :
    ∀ i : Fin n, (-(1 : ℤ) ≤ ((σ i : ℕ) : ℤ) - (i : ℕ) ∧
      ((σ i : ℕ) : ℤ) - (i : ℕ) ≤ 1) ∧
      ((i < l ∨ r < i) → σ i = i) := by
  let d : Fin n → ℤ := fun i => ((σ i : ℕ) : ℤ) - (i : ℕ)
  have hp (s : Finset (Fin n)) (hcut : ∀ i ∈ s, ∀ j ∉ s, i < j) :
      0 ≤ ∑ i ∈ s, d i ∧
        (∑ i ∈ s, d i) ≤ (if l ∈ s then 1 else 0) - (if r ∈ s then 1 else 0) := by
    constructor
    · unfold d
      rw [sum_sub_distrib, sum_value_comp σ s (fun i => (i.val : ℤ))]
      exact sub_nonneg.mpr (prefix_min (card_map ..) (fun i => (i.val : ℤ))
        (fun a b hab => Int.ofNat_le.mpr (show a.val ≤ b.val from hab)) hcut)
    · have hs : (∑ i ∈ s, -transfer lam l r i) ≤
          ∑ i ∈ s.map τ.toEmbedding, -transfer lam l r i :=
        prefix_min (card_map ..) (fun i => -transfer lam l r i)
          (fun _ _ hij => neg_le_neg (hμ hij)) hcut
      rw [← sum_value_comp τ s (fun i => -transfer lam l r i),
        sum_neg_distrib, sum_neg_distrib] at hs
      simp_rw [← h] at hs
      rw [sum_transfer] at hs
      have he : (∑ i ∈ s, displaced lam σ i) = (∑ i ∈ s, lam i) + ∑ i ∈ s, d i := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        dsimp [displaced, d]
        ring
      rw [he] at hs
      omega
  intro i
  have hcutOpen : ∀ a ∈ Iio i, ∀ b ∉ Iio i, a < b := by
    intro a ha b hb
    exact (mem_Iio.mp ha).trans_le (le_of_not_gt (fun hb' => hb (mem_Iio.mpr hb')))
  have hcutClosed : ∀ a ∈ Iic i, ∀ b ∉ Iic i, a < b := by
    intro a ha b hb
    exact (mem_Iic.mp ha).trans_lt (lt_of_not_ge (fun hb' => hb (mem_Iic.mpr hb')))
  have ho := hp (Iio i) hcutOpen
  have hc := hp (Iic i) hcutClosed
  simp only [mem_Iio, mem_Iic] at ho hc
  rw [← Iio_insert, sum_insert (by simp)] at hc
  constructor
  · have upper (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℤ) else 0) - (if q then 1 else 0) ≤ 1 := by
      split <;> split <;> decide
    have h1 := (ho.2).trans (upper (l < i) (r < i))
    have h2 := (hc.2).trans (upper (l ≤ i) (r ≤ i))
    change -1 ≤ d i ∧ d i ≤ 1
    omega
  · intro hout
    have hsum : (∑ j ∈ Iio i, d j) = 0 ∧
        (∑ j ∈ Iic i, d j) = 0 := by
      rw [← Iio_insert, sum_insert (by simp)]
      rcases hout with hil | hri
      · have hir := hil.trans hlr
        simp [not_lt.mpr hil.le, not_lt.mpr hir.le] at ho
        simp [not_le.mpr hil, not_le.mpr hir] at hc
        omega
      · have hli := hlr.trans hri
        simp [hli, hri] at ho
        simp [hli.le, hri.le] at hc
        omega
    have hclosed := preserve_prefix_of_zero σ (Iic i) hcutClosed hsum.2
    have hopen := preserve_prefix_of_zero σ (Iio i) hcutOpen hsum.1
    apply le_antisymm
    · apply mem_Iic.mp
      rw [← hclosed]
      exact mem_map.mpr ⟨i, mem_Iic.mpr le_rfl, rfl⟩
    · apply le_of_not_gt
      intro hi
      have hmem := mem_Iio.mpr hi
      rw [← hopen] at hmem
      obtain ⟨j, hj, he⟩ := mem_map.mp hmem
      have hji : j = i := σ.injective he
      subst j
      exact (lt_irrefl i) (mem_Iio.mp hj)

private theorem squares_transfer (lam : Fin n → ℤ) {l r : Fin n} (hlr : l < r) :
    (∑ i, transfer lam l r i ^ 2) =
      (∑ i, lam i ^ 2) + 2 * (lam l - lam r) + 2 := by
  have hp (i : Fin n) : transfer lam l r i ^ 2 =
      lam i ^ 2 + (if i = l then 2 * lam l + 1 else 0) +
        (if i = r then 1 - 2 * lam r else 0) := by
    by_cases hil : i = l
    · subst i
      simp [transfer, hlr.ne]
      ring
    · by_cases hir : i = r
      · subst i
        simp [transfer, hlr.ne']
        ring
      · simp [transfer, hil, hir]
  simp_rw [hp]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

private theorem support_inside {σ : Equiv.Perm (Fin n)} {l r : Fin n}
    (hfix : ∀ i, i < l ∨ r < i → σ i = i) {i : Fin n}
    (hi : i ∈ σ.support) : l ≤ i ∧ i ≤ r := by
  rw [Equiv.Perm.mem_support] at hi
  exact ⟨le_of_not_gt (fun h => hi (hfix i (Or.inl h))),
    le_of_not_gt (fun h => hi (hfix i (Or.inr h)))⟩

private theorem contributing_swap {lam : Fin n → ℤ} {l r : Fin n} (hlr : l < r)
    (hlam : Antitone lam) (hμ : Antitone (transfer lam l r))
    (hblock : (∀ i, l ≤ i → i ≤ r → lam i = lam l) ∨ r.val = l.val + 1)
    (σ τ : Equiv.Perm (Fin n))
    (h : ∀ i, displaced lam σ i = transfer lam l r (τ i)) :
    ∃ i j : Fin n, l ≤ i ∧ j ≤ r ∧ j.val = i.val + 1 ∧ σ = Equiv.swap i j := by
  let d : Fin n → ℤ := fun i => ((σ i : ℕ) : ℤ) - (i : ℕ)
  have hb := displacement_bounds hlr hμ σ τ h
  have hfix (i) := (hb i).2
  have hsquare : (∑ i, displaced lam σ i ^ 2) =
      (∑ i, lam i ^ 2) + 2 * (lam l - lam r) + 2 := by
    simp_rw [h]
    rw [Equiv.sum_comp τ (fun i => transfer lam l r i ^ 2), squares_transfer lam hlr]
  have hne : σ ≠ 1 := by
    intro he
    subst σ
    have h0 : ∀ i : Fin n, displaced lam 1 i = lam i := by simp [displaced]
    simp_rw [h0] at hsquare
    have hle := hlam hlr.le
    omega
  have hc : σ.support.card = 2 := by
    rcases hblock with hconst | hadj
    · have hsum : (∑ i, d i) = 0 := by
        dsimp [d]
        rw [sum_sub_distrib, Equiv.sum_comp σ (fun i => (i.val : ℤ)), sub_self]
      have hlinear : (∑ i, lam i * d i) = 0 := by
        calc
          (∑ i, lam i * d i) = ∑ i, lam l * d i := by
            apply sum_congr rfl
            intro i _
            by_cases hi : i ∈ σ.support
            · obtain ⟨hil, hir⟩ := support_inside hfix hi
              rw [hconst i hil hir]
            · have he : σ i = i := by simpa using hi
              simp [d, he]
          _ = 0 := by rw [← mul_sum, hsum, mul_zero]
      have hexpand (i : Fin n) : displaced lam σ i ^ 2 =
          lam i ^ 2 + 2 * (lam i * d i) + d i ^ 2 := by
        dsimp [displaced, d]
        ring
      simp_rw [hexpand] at hsquare
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hlinear,
        hconst r hlr.le le_rfl] at hsquare
      have htwo : (∑ i, d i ^ 2) = 2 := by omega
      have heach (i : Fin n) : d i ^ 2 = if i ∈ σ.support then 1 else 0 := by
        have hd := (hb i).1
        change -1 ≤ d i ∧ d i ≤ 1 at hd
        split_ifs with hi
        · have hnon : d i ≠ 0 := by
            intro hd0
            apply (Equiv.Perm.mem_support.mp hi)
            apply Fin.ext
            dsimp [d] at hd0
            omega
          have hd' : d i = -1 ∨ d i = 1 := by omega
          rcases hd' with hd' | hd' <;> norm_num [hd']
        · have he : σ i = i := by simpa using hi
          simp [d, he]
      simp_rw [heach] at htwo
      rw [sum_ite, sum_const_zero, add_zero, sum_const, filter_mem_eq_inter, univ_inter] at htwo
      exact_mod_cast (by simpa using htwo : (σ.support.card : ℤ) = 2)
    · have hsubset : σ.support ⊆ {l, r} := by
        intro i hi
        obtain ⟨hil, hir⟩ := support_inside hfix hi
        simp only [mem_insert, mem_singleton]
        by_contra hnin
        push Not at hnin
        have hl := lt_of_le_of_ne hil (Ne.symm hnin.1)
        have hr := lt_of_le_of_ne hir hnin.2
        change l.val < i.val at hl
        change i.val < r.val at hr
        omega
      have hle := card_le_card hsubset
      rw [card_pair hlr.ne] at hle
      exact le_antisymm hle (Equiv.Perm.two_le_card_support_of_ne_one hne)
  obtain ⟨i, j, hij, hs⟩ := Equiv.Perm.card_support_eq_two.mp hc
  have aux (a b : Fin n) (hab : a < b) (hs : σ = Equiv.swap a b) :
      l ≤ a ∧ b ≤ r ∧ b.val = a.val + 1 := by
    have ha : σ a = b := by simp [hs]
    have hb' : σ b = a := by simp [hs]
    have hal := (support_inside hfix (Equiv.Perm.mem_support.mpr
      (by rw [ha]; exact hab.ne'))).1
    have hbr := (support_inside hfix (Equiv.Perm.mem_support.mpr
      (by rw [hb']; exact hab.ne))).2
    refine ⟨hal, hbr, ?_⟩
    have had := (hb a).1.2
    rw [ha] at had
    change a.val < b.val at hab
    omega
  rcases lt_or_gt_of_ne hij with hij' | hji
  · obtain ⟨hi, hj, hadj⟩ := aux i j hij' hs
    exact ⟨i, j, hi, hj, hadj, hs⟩
  · have hs' : σ = Equiv.swap j i := hs.trans (Equiv.swap_comm i j)
    obtain ⟨hj, hi, hadj⟩ := aux j i hji hs'
    exact ⟨j, i, hj, hi, hadj, hs'⟩

private theorem swap_preserves_interval {l r a b : Fin n}
    (ha : l ≤ a ∧ a ≤ r) (hb : l ≤ b ∧ b ≤ r) (i : Fin n) :
    l ≤ Equiv.swap a b i ∧ Equiv.swap a b i ≤ r ↔ l ≤ i ∧ i ≤ r := by
  by_cases hia : i = a
  · subst i
    simpa using iff_of_true hb ha
  by_cases hib : i = b
  · subst i
    simpa using iff_of_true ha hb
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]

private theorem swap_contributes {lam : Fin n → ℤ} {l r : Fin n} (hlr : l < r)
    (hblock : (∀ i, l ≤ i → i ≤ r → lam i = lam l) ∨ r.val = l.val + 1)
    {i j : Fin n} (hli : l ≤ i) (hjr : j ≤ r) (hij : j.val = i.val + 1) :
    ∃ τ : Equiv.Perm (Fin n), ∀ k, displaced lam (Equiv.swap i j) k =
      transfer lam l r (τ k) := by
  have hij' : i < j := by change i.val < j.val; omega
  have hir := hij'.le.trans hjr
  have hlj := hli.trans hij'.le
  rcases hblock with hconstant | hadj
  · let u : Equiv.Perm (Fin n) := Equiv.swap i l
    let v : Equiv.Perm (Fin n) := Equiv.swap (u j) r
    let τ := u.trans v
    have hui : u i = l := Equiv.swap_apply_left i l
    have hluj : l ≠ u j := by
      rw [← hui]
      exact fun h => hij'.ne (u.injective h)
    have hτi : τ i = l := by
      change Equiv.swap (u j) r (u i) = l
      rw [hui, Equiv.swap_apply_of_ne_of_ne hluj hlr.ne]
    have hτj : τ j = r := Equiv.swap_apply_left (u j) r
    have hpres (k : Fin n) : l ≤ τ k ∧ τ k ≤ r ↔ l ≤ k ∧ k ≤ r := by
      have hu := swap_preserves_interval ⟨hli, hir⟩ ⟨le_rfl, hlr.le⟩
      exact (swap_preserves_interval ((hu j).2 ⟨hlj, hjr⟩) ⟨hlr.le, le_rfl⟩
        (u k)).trans (hu k)
    refine ⟨τ, fun k => ?_⟩
    by_cases hki : k = i
    · subst k
      rw [displaced, Equiv.swap_apply_left, hτi, transfer, hconstant i hli hir]
      simp only [ite_true, hlr.ne, ite_false]
      omega
    by_cases hkj : k = j
    · subst k
      rw [displaced, Equiv.swap_apply_right, hτj, transfer, hconstant j hlj hjr,
        hconstant r hlr.le le_rfl]
      simp only [hlr.ne', ite_false, ite_true]
      omega
    have hl : τ k ≠ l := fun he => hki (τ.injective (he.trans hτi.symm))
    have hr : τ k ≠ r := fun he => hkj (τ.injective (he.trans hτj.symm))
    rw [displaced, Equiv.swap_apply_of_ne_of_ne hki hkj, transfer]
    simp only [hl, hr, ite_false, add_zero, sub_zero, add_sub_cancel_right]
    by_cases hk : l ≤ k ∧ k ≤ r
    · obtain ⟨ha, hb⟩ := (hpres k).2 hk
      rw [hconstant k hk.1 hk.2, hconstant (τ k) ha hb]
    · have hu : u k = k := Equiv.swap_apply_of_ne_of_ne hki
        (fun h => hk (by rw [h]; exact ⟨le_rfl, hlr.le⟩))
      have huj := (swap_preserves_interval ⟨hli, hir⟩ ⟨le_rfl, hlr.le⟩ j).2 ⟨hlj, hjr⟩
      change lam k = lam (Equiv.swap (u j) r (u k))
      have hku : k ≠ u j := fun h => hk (by rwa [h])
      have hkr : k ≠ r := fun h => hk (by rw [h]; exact ⟨hlr.le, le_rfl⟩)
      rw [hu, Equiv.swap_apply_of_ne_of_ne hku hkr]
  · have hil : i = l := by
      apply Fin.ext
      change l.val ≤ i.val at hli
      change j.val ≤ r.val at hjr
      omega
    have hjr' : j = r := Fin.ext (by rw [hil] at hij; omega)
    subst i
    subst j
    refine ⟨1, fun k => ?_⟩
    change displaced lam (Equiv.swap l r) k = transfer lam l r k
    by_cases hkl : k = l
    · subst k
      simp only [displaced, Equiv.swap_apply_left, transfer, ite_true, hlr.ne,
        ite_false, sub_zero]
      omega
    by_cases hkr : k = r
    · subst k
      simp only [displaced, Equiv.swap_apply_right, transfer, hlr.ne', ite_false,
        add_zero, ite_true]
      omega
    simp [displaced, transfer, Equiv.swap_apply_of_ne_of_ne hkl hkr, hkl, hkr]

/-- For a repeated block, or for adjacent endpoints, the displaced vector permutes to
the transferred partition exactly for the adjacent transpositions in the interval. -/
theorem contributing_permutations {lam : Fin n → ℤ} {l r : Fin n} (hlr : l < r)
    (hlam : Antitone lam) (hshore : Antitone (transfer lam l r))
    (hblock : (∀ i, l ≤ i → i ≤ r → lam i = lam l) ∨ r.val = l.val + 1)
    (σ : Equiv.Perm (Fin n)) :
    (∃ τ : Equiv.Perm (Fin n), ∀ i, displaced lam σ i = transfer lam l r (τ i)) ↔
      ∃ i j : Fin n, l ≤ i ∧ j ≤ r ∧ j.val = i.val + 1 ∧ σ = Equiv.swap i j := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact contributing_swap hlr hlam hshore hblock σ τ hτ
  · rintro ⟨i, j, hi, hj, hadj, rfl⟩
    exact swap_contributes hlr hblock hi hj hadj

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
