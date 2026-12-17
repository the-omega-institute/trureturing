/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramPermutationCut
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cut exact-descent permutations at their maximum value. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Hom.Set

namespace SaganSundaram
open Finset
open scoped BigOperators

/-- Descent at the one-based position `k` in a permutation of length `n`. -/
def Descent {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ h : 0 < k ∧ k < n, p ⟨k, h.2⟩ < p ⟨k - 1, by omega⟩

/-- The prescribed set is defined on all natural positions, including for short permutations. -/
def Pattern (d m k : ℕ) : Prop := 0 < k ∧ k < d * m ∧ d ∣ k

theorem pattern_iff (d m k : ℕ) (hd : 0 < d) :
    Pattern d m k ↔ ∃ t, 0 < t ∧ t < m ∧ k = d * t := by
  constructor
  · rintro ⟨hk, hkm, t, rfl⟩
    exact ⟨t, Nat.pos_of_ne_zero (by rintro rfl; simp at hk),
      (Nat.mul_lt_mul_left hd).mp hkm, rfl⟩
  · rintro ⟨t, ht, htm, rfl⟩
    exact ⟨Nat.mul_pos hd ht, Nat.mul_lt_mul_of_pos_left htm hd, dvd_mul_right d t⟩

def Exact {n : ℕ} (d m : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ k, Descent p k ↔ Pattern d m k

abbrev Words (d m n : ℕ) := { p : Equiv.Perm (Fin n) // Exact d m p }

noncomputable instance (d m n : ℕ) : Fintype (Words d m n) := by
  classical exact Fintype.ofFinite _

noncomputable def A (d m : ℕ) : ℕ := Fintype.card (Words d m (d * m))

noncomputable def B (d m : ℕ) : ℕ := Fintype.card (Words d m (d * m - 1))

theorem A_zero (d : ℕ) : A d 0 = 1 := by
  have h : Nonempty (Words d 0 (d * 0)) :=
    ⟨⟨Equiv.refl _, fun k => by simp [Descent, Pattern]⟩⟩
  let : Subsingleton (Words d 0 (d * 0)) := by
    simp only [Nat.mul_zero]
    infer_instance
  exact Fintype.card_eq_one_iff.mpr ⟨h.some, fun _ => Subsingleton.elim _ _⟩

private theorem descent_iff {n k : ℕ} (p : Equiv.Perm (Fin n))
    (hk : 0 < k) (hkn : k < n) :
    Descent p k ↔ p ⟨k, hkn⟩ < p ⟨k - 1, by omega⟩ := by
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hk, hkn⟩, h⟩⟩

def maximum (n : ℕ) (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

private theorem lt_maximum {n : ℕ} {hn : 0 < n} {x : Fin n}
    (h : x ≠ maximum n hn) : x < maximum n hn := by
  have hx := x.isLt
  have hne : x.val ≠ n - 1 := fun hval => h (Fin.ext hval)
  change x.val < n - 1
  omega

/-- The maximum occurs at a positive multiple of the block size, including the final position. -/
private theorem maximum_position {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (p : Words d m (d * m)) :
    ∃ j ∈ Icc 1 m, (p.val.symm (maximum (d * m) (Nat.mul_pos hd hm))).val + 1 = d * j := by
  let n := d * m
  let hn : 0 < n := Nat.mul_pos hd hm
  let i := p.val.symm (maximum n hn)
  have hi : i.val + 1 ≤ n := i.isLt
  have he : p.val i = maximum n hn := p.val.apply_symm_apply _
  change ∃ j ∈ Icc 1 m, i.val + 1 = d * j
  rcases hi.eq_or_lt with hlast | hlt
  · exact ⟨m, mem_Icc.mpr ⟨hm, le_rfl⟩, hlast⟩
  · have hne : (⟨i.val + 1, hlt⟩ : Fin n) ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hdesc : Descent p.val (i.val + 1) := by
      refine (descent_iff p.val (by omega) hlt).2 ?_
      have hp : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel _ _)
      rw [hp, he]
      exact lt_maximum (fun h => hne (p.val.injective (h.trans he.symm)))
    obtain ⟨j, hj, hjm, heq⟩ := (pattern_iff d m _ hd).mp ((p.property _).mp hdesc)
    exact ⟨j, mem_Icc.mpr ⟨hj, hjm.le⟩, heq⟩

/-- The labels to the left of the maximum, chosen from the remaining labels. -/
abbrev LabelChoice (q l : ℕ) := {s : Finset (Fin q) // s.card = l}

noncomputable instance (q l : ℕ) : Fintype (LabelChoice q l) := by
  classical exact Fintype.ofFinite _

private theorem card_labelChoice (q l : ℕ) :
    Fintype.card (LabelChoice q l) = q.choose l := by
  let e : LabelChoice q l ≃ ↥((univ : Finset (Fin q)).powersetCard l) :=
    Equiv.subtypeEquivRight (fun s => by simp [mem_powersetCard])
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private def leftLabels {q l r : ℕ} (e : Fin l ⊕ Fin r ≃ Fin q) : LabelChoice q l :=
  ⟨univ.map ⟨fun i => e (Sum.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩, by simp⟩

private theorem mem_leftLabels {q l r : ℕ} (e : Fin l ⊕ Fin r ≃ Fin q) (x : Fin q) :
    x ∈ (leftLabels e).val ↔ ∃ i, e (Sum.inl i) = x := by
  simp only [leftLabels, mem_map, mem_univ, true_and]
  rfl

private theorem card_rightLabels {q l r : ℕ} (h : l + r = q) (s : LabelChoice q l) :
    s.valᶜ.card = r := by
  rw [card_compl, Fintype.card_fin, s.property, ← h, Nat.add_sub_cancel_left]

private def rightLabelsEquiv {q l : ℕ} (s : LabelChoice q l) :
    ↥(s.valᶜ) ≃ {x : Fin q // x ∉ s.val} :=
  Equiv.subtypeEquivRight (fun _ => mem_compl)

private noncomputable def relabelLeft {q l : ℕ} (s : LabelChoice q l) :
    Fin l ≃o s.val :=
  s.val.orderIsoOfFin s.property

private noncomputable def relabelRight {q l r : ℕ} (h : l + r = q) (s : LabelChoice q l) :
    Fin r ≃o ↥(s.valᶜ) :=
  s.valᶜ.orderIsoOfFin (card_rightLabels h s)

private noncomputable def joinLabels {q l r : ℕ} (h : l + r = q) (s : LabelChoice q l)
    (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) : Fin l ⊕ Fin r ≃ Fin q :=
  (Equiv.sumCongr (a.trans (relabelLeft s).toEquiv)
    (b.trans ((relabelRight h s).toEquiv.trans (rightLabelsEquiv s)))).trans
    (Equiv.sumCompl (fun x => x ∈ s.val))

private theorem joinLabels_left {q l r : ℕ} (h : l + r = q) (s : LabelChoice q l)
    (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) (i : Fin l) :
    joinLabels h s a b (Sum.inl i) = (relabelLeft s (a i)).val := rfl

private theorem joinLabels_right {q l r : ℕ} (h : l + r = q) (s : LabelChoice q l)
    (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) (i : Fin r) :
    joinLabels h s a b (Sum.inr i) = (relabelRight h s (b i)).val := rfl

private noncomputable def restrictLeft {q l r : ℕ} (e : Fin l ⊕ Fin r ≃ Fin q) :
    Fin l ≃ (leftLabels e).val :=
  Equiv.ofBijective
    (fun i => ⟨e (Sum.inl i), (mem_leftLabels e _).2 ⟨i, rfl⟩⟩) ⟨
    fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h)),
    fun x => by
      obtain ⟨i, hi⟩ := (mem_leftLabels e _).1 x.property
      exact ⟨i, Subtype.ext hi⟩⟩

private noncomputable def restrictRight {q l r : ℕ} (e : Fin l ⊕ Fin r ≃ Fin q) :
    Fin r ≃ ↥((leftLabels e).valᶜ) :=
  Equiv.ofBijective
    (fun i => ⟨e (Sum.inr i), mem_compl.mpr (by
      rw [mem_leftLabels]
      rintro ⟨j, hj⟩
      cases e.injective hj)⟩) ⟨
    fun _ _ h => Sum.inr.inj (e.injective (congrArg Subtype.val h)),
    fun x => by
      obtain ⟨i | i, hi⟩ := e.surjective x.val
      · exact False.elim (mem_compl.mp x.property ((mem_leftLabels e _).2 ⟨i, hi⟩))
      · exact ⟨i, Subtype.ext hi⟩⟩

private noncomputable def splitLabels {q l r : ℕ} (h : l + r = q)
    (e : Fin l ⊕ Fin r ≃ Fin q) :
    LabelChoice q l × Equiv.Perm (Fin l) × Equiv.Perm (Fin r) :=
  ⟨leftLabels e, (restrictLeft e).trans (relabelLeft (leftLabels e)).symm.toEquiv,
    (restrictRight e).trans (relabelRight h (leftLabels e)).symm.toEquiv⟩

/-- Standardization and increasing relabeling are inverse operations on both pieces. -/
private noncomputable def labelEquiv {q l r : ℕ} (h : l + r = q) :
    (Fin l ⊕ Fin r ≃ Fin q) ≃
      (LabelChoice q l × Equiv.Perm (Fin l) × Equiv.Perm (Fin r)) where
  toFun := splitLabels h
  invFun x := joinLabels h x.1 x.2.1 x.2.2
  left_inv e := by
    apply Equiv.ext
    rintro (i | i)
    · rw [joinLabels_left]
      change (relabelLeft (leftLabels e)
        ((relabelLeft (leftLabels e)).symm (restrictLeft e i))).val = _
      rw [OrderIso.apply_symm_apply]
      rfl
    · rw [joinLabels_right]
      change (relabelRight h (leftLabels e)
        ((relabelRight h (leftLabels e)).symm (restrictRight e i))).val = _
      rw [OrderIso.apply_symm_apply]
      rfl
  right_inv := by
    rintro ⟨s, a, b⟩
    let e := joinLabels h s a b
    have hs : leftLabels e = s := by
      apply Subtype.ext
      ext x
      rw [mem_leftLabels]
      constructor
      · rintro ⟨i, rfl⟩
        rw [show e (Sum.inl i) = _ from joinLabels_left h s a b i]
        exact (relabelLeft s (a i)).property
      · intro hx
        obtain ⟨i, hi⟩ := ((a.trans (relabelLeft s).toEquiv)).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    change splitLabels h e = _
    have hl (i : Fin l) : (restrictLeft e i).val = (relabelLeft s (a i)).val :=
      joinLabels_left h s a b i
    have hr (i : Fin r) : (restrictRight e i).val = (relabelRight h s (b i)).val :=
      joinLabels_right h s a b i
    refine Prod.ext hs (Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_))
    · change (relabelLeft (leftLabels e)).symm (restrictLeft e i) = a i
      apply (relabelLeft (leftLabels e)).injective
      rw [OrderIso.apply_symm_apply]
      apply Subtype.ext
      rw [hl, hs]
    · change (relabelRight h (leftLabels e)).symm (restrictRight e i) = b i
      apply (relabelRight h (leftLabels e)).injective
      rw [OrderIso.apply_symm_apply]
      apply Subtype.ext
      rw [hr, hs]

private def pivot {l r n : ℕ} (_h : l + r + 1 = n) : Fin n := ⟨l, by omega⟩

private def positionEquiv {l r n : ℕ} (h : l + r + 1 = n) :
    Option (Fin l ⊕ Fin r) ≃ Fin n :=
  (Equiv.optionCongr finSumFinEquiv).trans
    ((finSuccEquiv' ⟨l, by omega⟩).symm.trans (finCongr h))

private theorem positionEquiv_none {l r n : ℕ} (h : l + r + 1 = n) :
    positionEquiv h none = pivot h := rfl

private theorem positionEquiv_left {l r n : ℕ} (h : l + r + 1 = n) (i : Fin l) :
    positionEquiv h (some (Sum.inl i)) = ⟨i.val, by have := i.isLt; omega⟩ := by
  simp only [positionEquiv, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
    finSumFinEquiv_apply_left, finSuccEquiv'_symm_some]
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · exact i.isLt

private theorem positionEquiv_right {l r n : ℕ} (h : l + r + 1 = n) (i : Fin r) :
    positionEquiv h (some (Sum.inr i)) = ⟨l + 1 + i.val, by have := i.isLt; omega⟩ := by
  simp only [positionEquiv, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
    finSumFinEquiv_apply_right, finSuccEquiv'_symm_some]
  rw [Fin.succAbove_of_le_castSucc]
  · apply Fin.ext
    change l + i.val + 1 = l + 1 + i.val
    omega
  · change l ≤ l + i.val
    omega

private def valueEquiv {n : ℕ} (hn : 0 < n) : Option (Fin (n - 1)) ≃ Fin n :=
  finSuccEquivLast.symm.trans (finCongr (by omega))

private theorem valueEquiv_none {n : ℕ} (hn : 0 < n) :
    valueEquiv hn none = maximum n hn := rfl

private theorem valueEquiv_some {n : ℕ} (hn : 0 < n) (x : Fin (n - 1)) :
    valueEquiv hn (some x) = ⟨x.val, by have := x.isLt; omega⟩ := by
  rw [valueEquiv, Equiv.trans_apply, finSuccEquivLast_symm_some]
  rfl

private def fixNoneEquiv (α β : Type) :
    {e : Option α ≃ Option β // e none = none} ≃ (α ≃ β) where
  toFun e := e.val.removeNone
  invFun e := ⟨e.optionCongr, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    rintro (_ | x)
    · exact e.property.symm
    · change some (e.val.removeNone x) = e.val (some x)
      apply e.val.removeNone_some
      cases he : e.val (some x) with
      | none => exact False.elim (Option.some_ne_none x (e.val.injective (he.trans e.property.symm)))
      | some y => exact ⟨y, rfl⟩
  right_inv := Equiv.removeNone_optionCongr

private noncomputable def maximumFiberEquiv {l r n : ℕ} (h : l + r + 1 = n) :
    {p : Equiv.Perm (Fin n) // p (pivot h) = maximum n (by omega)} ≃
      (LabelChoice (n - 1) l × Equiv.Perm (Fin l) × Equiv.Perm (Fin r)) :=
  ((Equiv.subtypeEquiv ((positionEquiv h).symm.equivCongr (valueEquiv (by omega : 0 < n)).symm)
    (fun p => by
      change p (pivot h) = _ ↔ (valueEquiv (by omega : 0 < n)).symm (p (positionEquiv h none)) = none
      rw [positionEquiv_none, Equiv.symm_apply_eq, valueEquiv_none])).trans
    (fixNoneEquiv _ _)).trans (labelEquiv (by omega))

private noncomputable def insertMaximum {l r n : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin n) :=
  ((maximumFiberEquiv h).symm (s, a, b)).val

private theorem insertMaximum_apply {l r n : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r))
    (x : Option (Fin l ⊕ Fin r)) :
    insertMaximum h s a b (positionEquiv h x) =
      valueEquiv (by omega) ((joinLabels (by omega) s a b).optionCongr x) := by
  change valueEquiv (by omega) ((joinLabels (by omega) s a b).optionCongr
    ((positionEquiv h).symm (positionEquiv h x))) = _
  rw [Equiv.symm_apply_apply]

private theorem insertMaximum_pivot {l r n : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) :
    insertMaximum h s a b (pivot h) = maximum n (by omega) :=
  ((maximumFiberEquiv h).symm (s, a, b)).property

private theorem insertMaximum_left {l r n : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r))
    (i : Fin l) :
    (insertMaximum h s a b ⟨i.val, by have := i.isLt; omega⟩).val =
      (relabelLeft s (a i)).val.val := by
  rw [← positionEquiv_left h i, insertMaximum_apply]
  simp only [Equiv.optionCongr_apply, Option.map_some, valueEquiv_some, joinLabels_left]

private theorem insertMaximum_right {l r n : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r))
    (i : Fin r) :
    (insertMaximum h s a b ⟨l + 1 + i.val, by have := i.isLt; omega⟩).val =
      (relabelRight (by omega) s (b i)).val.val := by
  rw [← positionEquiv_right h i, insertMaximum_apply]
  simp only [Equiv.optionCongr_apply, Option.map_some, valueEquiv_some, joinLabels_right]

private theorem not_descent_of_le {n k : ℕ} (p : Equiv.Perm (Fin n)) (h : n ≤ k) :
    ¬ Descent p k := fun ⟨hk, _⟩ => (not_lt_of_ge h) hk.2

private theorem descent_left {l r n k : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r))
    (hk : k < l) :
    Descent (insertMaximum h s a b) k ↔ Descent a k := by
  by_cases hpos : 0 < k
  · rw [descent_iff _ hpos (by omega), descent_iff a hpos hk]
    let i : Fin l := ⟨k, hk⟩
    let j : Fin l := ⟨k - 1, by omega⟩
    change (insertMaximum h s a b ⟨i.val, _⟩).val <
      (insertMaximum h s a b ⟨j.val, _⟩).val ↔ a i < a j
    rw [insertMaximum_left h s a b i, insertMaximum_left h s a b j]
    exact (relabelLeft s).lt_iff_lt
  · simp [Descent, hpos]

private theorem descent_right {l r n k : ℕ} (h : l + r + 1 = n)
    (s : LabelChoice (n - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r))
    (hpos : 0 < k) :
    Descent (insertMaximum h s a b) (l + 1 + k) ↔ Descent b k := by
  by_cases hk : k < r
  · rw [descent_iff _ (by omega) (by omega), descent_iff b hpos hk]
    let i : Fin r := ⟨k, hk⟩
    let j : Fin r := ⟨k - 1, by omega⟩
    have hprev : (⟨l + 1 + k - 1, by omega⟩ : Fin n) =
        ⟨l + 1 + j.val, by dsimp [j]; omega⟩ := by
      apply Fin.ext
      change l + 1 + k - 1 = l + 1 + (k - 1)
      omega
    rw [hprev]
    change (insertMaximum h s a b ⟨l + 1 + i.val, _⟩).val <
      (insertMaximum h s a b ⟨l + 1 + j.val, _⟩).val ↔ b i < b j
    rw [insertMaximum_right h s a b i, insertMaximum_right h s a b j]
    exact (relabelRight (by omega) s).lt_iff_lt
  · rw [iff_false_intro (not_descent_of_le _ (by omega)),
      iff_false_intro (not_descent_of_le _ (by omega))]

private theorem not_descent_before_maximum {l r n : ℕ} (h : l + r + 1 = n)
    (p : Equiv.Perm (Fin n)) (hp : p (pivot h) = maximum n (by omega)) :
    ¬ Descent p l := by
  rintro ⟨hl, hd⟩
  change p (pivot h) < p ⟨l - 1, by omega⟩ at hd
  have hne : (⟨l - 1, by omega⟩ : Fin n) ≠ pivot h := by
    intro he
    have hv : l - 1 = l := congrArg Fin.val he
    omega
  have hlt : p ⟨l - 1, by omega⟩ < p (pivot h) := by
    rw [hp]
    exact lt_maximum (fun he => hne (p.injective (he.trans hp.symm)))
  exact (lt_asymm hlt) hd

private theorem descent_at_maximum {l r n : ℕ} (h : l + r + 1 = n)
    (p : Equiv.Perm (Fin n)) (hp : p (pivot h) = maximum n (by omega)) :
    Descent p (l + 1) ↔ 0 < r := by
  constructor
  · rintro ⟨hk, _⟩
    omega
  · intro hr
    refine (descent_iff p (by omega) (by omega)).2 ?_
    have hprev : (⟨l + 1 - 1, by omega⟩ : Fin n) = pivot h :=
      Fin.ext (Nat.add_sub_cancel l 1)
    rw [hprev, hp]
    apply lt_maximum
    intro he
    have heq := p.injective (he.trans hp.symm)
    have hv : l + 1 = l := congrArg Fin.val heq
    omega

/-- Inserting the maximum preserves exactly the two internal descent patterns and
forces both adjacent boundary comparisons whenever the respective neighbor exists. -/
private theorem exact_insertMaximum {d m j l r : ℕ}
    (hl : l + 1 = d * j) (hr : r = d * (m - j)) (h : l + r + 1 = d * m)
    (s : LabelChoice (d * m - 1) l) (a : Equiv.Perm (Fin l)) (b : Equiv.Perm (Fin r)) :
    Exact d m (insertMaximum h s a b) ↔ Exact d j a ∧ Exact d (m - j) b := by
  let p := insertMaximum h s a b
  have hp : p (pivot h) = maximum (d * m) (by omega) := insertMaximum_pivot h s a b
  have hleft (k : ℕ) (hk : k ≤ l) : Pattern d m k ↔ Pattern d j k := by
    have hkm : k < d * m := by omega
    have hkj : k < d * j := by omega
    simp [Pattern, hkm, hkj]
  have hdvd : d ∣ l + 1 := hl ▸ dvd_mul_right d j
  have hright (k : ℕ) (hk : 0 < k) :
      Pattern d m (l + 1 + k) ↔ Pattern d (m - j) k := by
    have hpos : 0 < l + 1 + k := by omega
    have hbound : l + 1 + k < d * m ↔ k < d * (m - j) := by omega
    unfold Pattern
    rw [hbound, ← (Nat.dvd_add_iff_right (n := k) hdvd)]
    exact ⟨fun h => ⟨hk, h.2⟩, fun h => ⟨hpos, h.2⟩⟩
  have hcut : Pattern d m (l + 1) ↔ 0 < r := by
    have hpos : 0 < l + 1 := by omega
    simp only [Pattern, hpos, hdvd, true_and, and_true]
    omega
  change Exact d m p ↔ _
  constructor
  · intro hpExact
    constructor
    · intro k
      rcases lt_trichotomy k l with hk | hk | hk
      · exact (descent_left h s a b hk).symm.trans
          ((hpExact k).trans (hleft k hk.le))
      · subst k
        rw [iff_false_intro (not_descent_of_le a le_rfl), ← hleft l le_rfl,
          ← hpExact l, iff_false_intro (not_descent_before_maximum h p hp)]
      · have hkj : ¬ k < d * j := by omega
        simp [not_descent_of_le a hk.le, Pattern, hkj]
    · intro k
      by_cases hk : 0 < k
      · exact (descent_right h s a b hk).symm.trans
          ((hpExact (l + 1 + k)).trans (hright k hk))
      · have hk0 : k = 0 := by omega
        simp [hk0, Descent, Pattern]
  · rintro ⟨ha, hb⟩ k
    rcases lt_trichotomy k l with hk | hk | hk
    · exact (descent_left h s a b hk).trans ((ha k).trans (hleft k hk.le).symm)
    · subst k
      rw [hleft l le_rfl, ← ha l,
        iff_false_intro (not_descent_of_le a le_rfl),
        iff_false_intro (not_descent_before_maximum h p hp)]
    · by_cases he : k = l + 1
      · subst k
        exact (descent_at_maximum h p hp).trans hcut.symm
      · let t := k - (l + 1)
        have ht : 0 < t := by dsimp [t]; omega
        have hkt : k = l + 1 + t := by dsimp [t]; omega
        rw [hkt]
        exact (descent_right h s a b ht).trans ((hb t).trans (hright t ht).symm)

/-- The choices at the cut consist of the left labels and the two standardized words. -/
abbrev CutPieces (d m j : ℕ) :=
  LabelChoice (d * m - 1) (d * j - 1) × Words d j (d * j - 1) ×
    Words d (m - j) (d * (m - j))

private theorem cut_lengths {d m j : ℕ} (hd : 0 < d) (hj : 0 < j) (hjm : j ≤ m) :
    (d * j - 1) + d * (m - j) + 1 = d * m := by
  have hsum : d * j + d * (m - j) = d * m := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hjm]
  have hpos := Nat.mul_pos hd hj
  omega

private def maximumIndex {d m : ℕ} (hn : 0 < d * m) (p : Equiv.Perm (Fin (d * m))) : ℕ :=
  ((p.symm (maximum (d * m) hn)).val + 1) / d

private theorem maximumIndex_spec {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (p : Words d m (d * m)) :
    maximumIndex (Nat.mul_pos hd hm) p.val ∈ Icc 1 m ∧
      d * maximumIndex (Nat.mul_pos hd hm) p.val =
        (p.val.symm (maximum (d * m) (Nat.mul_pos hd hm))).val + 1 := by
  obtain ⟨j, hj, he⟩ := maximum_position hd hm p
  have hi : maximumIndex (Nat.mul_pos hd hm) p.val = j := by
    unfold maximumIndex
    rw [he, Nat.mul_div_cancel_left j hd]
  rw [hi]
  exact ⟨hj, he.symm⟩

private theorem maximumIndex_eq_iff {d m j : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hj : 0 < j) (hjm : j ≤ m) (p : Words d m (d * m)) :
    maximumIndex (Nat.mul_pos hd hm) p.val = j ↔
      p.val (pivot (cut_lengths hd hj hjm)) = maximum (d * m) (Nat.mul_pos hd hm) := by
  rw [← p.val.eq_symm_apply]
  have h := (maximumIndex_spec hd hm p).2
  have hpos := Nat.mul_pos hd hj
  constructor
  · intro he
    rw [he] at h
    apply Fin.ext
    change d * j - 1 = _
    omega
  · intro he
    have hv : (p.val.symm (maximum (d * m) (Nat.mul_pos hd hm))).val = d * j - 1 :=
      congrArg Fin.val he.symm
    apply Nat.mul_left_cancel hd
    omega

private noncomputable def fixedCutEquiv {d m j : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hj : 0 < j) (hjm : j ≤ m) :
    {p : Words d m (d * m) // maximumIndex (Nat.mul_pos hd hm) p.val = j} ≃
      CutPieces d m j := by
  let hn := Nat.mul_pos hd hm
  let h := cut_lengths hd hj hjm
  let maxAtCut : Equiv.Perm (Fin (d * m)) → Prop :=
    fun p => p (pivot h) = maximum (d * m) hn
  have hl : d * j - 1 + 1 = d * j := Nat.sub_add_cancel (Nat.mul_pos hd hj)
  calc
    _ ≃ {p : Words d m (d * m) // maxAtCut p.val} :=
      Equiv.subtypeEquivRight (maximumIndex_eq_iff hd hm hj hjm)
    _ ≃ {p : Equiv.Perm (Fin (d * m)) // Exact d m p ∧ maxAtCut p} :=
      Equiv.subtypeSubtypeEquivSubtypeInter _ _
    _ ≃ {p : Equiv.Perm (Fin (d * m)) // maxAtCut p ∧ Exact d m p} :=
      Equiv.subtypeEquivRight (fun _ => and_comm)
    _ ≃ {p : Subtype maxAtCut // Exact d m p.val} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    _ ≃ {x : LabelChoice (d * m - 1) (d * j - 1) × Equiv.Perm (Fin (d * j - 1)) ×
        Equiv.Perm (Fin (d * (m - j))) // Exact d j x.2.1 ∧ Exact d (m - j) x.2.2} :=
      (Equiv.subtypeEquiv (maximumFiberEquiv h).symm (fun x =>
        (exact_insertMaximum hl rfl h x.1 x.2.1 x.2.2).symm)).symm
    _ ≃ CutPieces d m j :=
      { toFun := fun ⟨⟨s, a, b⟩, ha, hb⟩ => ⟨s, ⟨a, ha⟩, ⟨b, hb⟩⟩
        invFun := fun ⟨s, ⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨⟨s, a, b⟩, ha, hb⟩
        left_inv := by rintro ⟨⟨_, _, _⟩, _, _⟩; rfl
        right_inv := by rintro ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩; rfl }

/-- Cut at the maximum, remove it, and standardize both parts. The inverse relabels
each part in increasing order and inserts the maximum between them. -/
noncomputable def maximumCut {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    Words d m (d * m) ≃ Σ j : ↥(Icc 1 m), CutPieces d m j.val :=
  (Equiv.sigmaSubtypeFiberEquiv
    (fun p : Words d m (d * m) => maximumIndex (Nat.mul_pos hd hm) p.val)
    (· ∈ Icc 1 m) (fun p => (maximumIndex_spec hd hm p).1)).symm.trans
    (Equiv.sigmaCongrRight (fun j =>
      fixedCutEquiv hd hm (mem_Icc.mp j.property).1 (mem_Icc.mp j.property).2))

/-- The permutation recurrence in Sagan–Sundaram's Question 2.5. -/
theorem A_recurrence {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    A d m = ∑ j ∈ Icc 1 m, (d * m - 1).choose (d * j - 1) * B d j * A d (m - j) := by
  classical
  change Fintype.card (Words d m (d * m)) = _
  rw [Fintype.card_congr (maximumCut hd hm), Fintype.card_sigma]
  simp only [Fintype.card_prod, card_labelChoice, Nat.mul_assoc]
  exact Finset.sum_coe_sort (Icc 1 m)
    (fun j => (d * m - 1).choose (d * j - 1) * (B d j * A d (m - j)))

end SaganSundaram
