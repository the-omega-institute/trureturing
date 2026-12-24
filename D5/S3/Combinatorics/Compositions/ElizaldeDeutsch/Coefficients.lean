/- GID: D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Coefficient recurrences for bounded pair chains and monotone middle lists. -/

import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Foundations
import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Reconstruction
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.PairChains

/-- The size used in the finite enumeration agrees with the peeling weight. -/
theorem pairSum_eq (l : List (Nat × Nat)) :
    Finiteness.pairSum l = D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.pairSum l := rfl

/-- Bounded positive pair chains of total size `n` and asymmetry `k`. -/
noncomputable def pairFiber (a b n k : Nat) : Finset (List (Nat × Nat)) := by
  classical
  exact (Finiteness.positivePairLists n).filter
    (fun l => IsBounded a b l ∧ pairAsymmetry l = k)

/-- The exact bivariate coefficient of the bounded pair-chain series. -/
noncomputable def pairCoeff (a b n k : Nat) : Nat := (pairFiber a b n k).card

theorem mem_pairFiber {a b n k : Nat} {l : List (Nat × Nat)} :
    l ∈ pairFiber a b n k ↔
      pairSum l = n ∧ IsBounded a b l ∧ pairAsymmetry l = k := by
  classical
  rw [pairFiber, Finset.mem_filter, Finiteness.mem_positivePairLists, pairSum_eq]
  constructor
  · rintro ⟨⟨hsum, _⟩, hbounded, hdegree⟩
    exact ⟨hsum, hbounded, hdegree⟩
  · rintro ⟨hsum, hbounded, hdegree⟩
    exact ⟨⟨hsum, fun p hp => ⟨(hbounded.2 p hp).1.1, (hbounded.2 p hp).2.1⟩⟩,
      hbounded, hdegree⟩

private theorem pairSum_append_corner (l : List (Nat × Nat)) (a b : Nat) :
    pairSum (l ++ [(a, b)]) = pairSum l + (a + b) := by
  simp [pairSum, List.sum_append_nat]

private theorem pairAsymmetry_append_corner (l : List (Nat × Nat)) (a b : Nat) :
    pairAsymmetry (l ++ [(a, b)]) = pairAsymmetry l + mismatch a b := by
  simp [pairAsymmetry, List.sum_append_nat]

private theorem append_corner_bounded {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    {l : List (Nat × Nat)} (h : IsBounded a b l) : IsBounded a b (l ++ [(a, b)]) := by
  refine ⟨List.pairwise_append.mpr ⟨h.1, by simp, ?_⟩, ?_⟩
  · intro p hp q hq
    have hq' : q = (a, b) := by simpa using hq
    subst q
    exact ⟨(h.2 p hp).1.2, (h.2 p hp).2.2⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.2 p hp
    · have hp' : p = (a, b) := by simpa using hp
      subst p
      exact ⟨⟨ha, Nat.le_refl _⟩, ⟨hb, Nat.le_refl _⟩⟩

/-- A bounded chain containing its corner ends in that corner. Removing the
last entry preserves the same rectangle bound. -/
private theorem bounded_corner_dropLast {a b : Nat} {l : List (Nat × Nat)}
    (h : IsBounded a b l) (hc : (a, b) ∈ l) :
    IsBounded a b l.dropLast ∧ l.dropLast ++ [(a, b)] = l := by
  have hne : l ≠ [] := List.ne_nil_of_mem hc
  have hle : CoordLE (a, b) (l.getLast hne) :=
    h.1.rel_getLast_of_rel_getLast_getLast hc ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hlast := h.2 (l.getLast hne) (List.getLast_mem hne)
  have heq : l.getLast hne = (a, b) :=
    Prod.ext (Nat.le_antisymm hlast.1.2 hle.1) (Nat.le_antisymm hlast.2.2 hle.2)
  have hshape : l.dropLast ++ [(a, b)] = l := by
    rw [← heq]
    exact List.dropLast_append_getLast hne
  refine ⟨⟨?_, fun p hp => h.2 p (List.dropLast_subset _ hp)⟩, hshape⟩
  have hchain : (l.dropLast ++ [(a, b)]).Pairwise CoordLE := by
    rw [hshape]
    exact h.1
  exact (List.pairwise_append.mp hchain).1

private theorem corner_free_filter (a b n k : Nat) :
    (pairFiber a b n k).filter (fun l => (a, b) ∉ l) =
      pairFiber (a - 1) b n k ∪ pairFiber a (b - 1) n k := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_union, mem_pairFiber]
  constructor
  · rintro ⟨⟨hsum, hbounded, hdegree⟩, hc⟩
    rcases bounded_and_corner_not_mem_iff_lower.mp ⟨hbounded, hc⟩ with hl | hr
    · exact Or.inl ⟨hsum, hl, hdegree⟩
    · exact Or.inr ⟨hsum, hr, hdegree⟩
  · rintro (⟨hsum, hl, hdegree⟩ | ⟨hsum, hr, hdegree⟩)
    · obtain ⟨hbounded, hc⟩ := bounded_and_corner_not_mem_iff_lower.mpr (Or.inl hl)
      exact ⟨⟨hsum, hbounded, hdegree⟩, hc⟩
    · obtain ⟨hbounded, hc⟩ := bounded_and_corner_not_mem_iff_lower.mpr (Or.inr hr)
      exact ⟨⟨hsum, hbounded, hdegree⟩, hc⟩

private theorem lower_inter (a b n k : Nat) :
    pairFiber (a - 1) b n k ∩ pairFiber a (b - 1) n k =
      pairFiber (a - 1) (b - 1) n k := by
  ext l
  simp only [Finset.mem_inter, mem_pairFiber]
  constructor
  · rintro ⟨⟨hsum, hl, hdegree⟩, ⟨_, hr, _⟩⟩
    exact ⟨hsum, lower_intersection_iff.mp ⟨hl, hr⟩, hdegree⟩
  · rintro ⟨hsum, hbounded, hdegree⟩
    obtain ⟨hl, hr⟩ := lower_intersection_iff.mpr hbounded
    exact ⟨⟨hsum, hl, hdegree⟩, ⟨hsum, hr, hdegree⟩⟩

/-- Appending one corner is a bijection from the shifted fiber to the chains
containing that corner. Both shifts must fit inside the target weights. -/
private theorem card_corner_filter {a b : Nat} (ha : 0 < a) (hb : 0 < b) (n k : Nat) :
    ((pairFiber a b n k).filter (fun l => (a, b) ∈ l)).card =
      if a + b ≤ n ∧ mismatch a b ≤ k then
        pairCoeff a b (n - (a + b)) (k - mismatch a b)
      else 0 := by
  by_cases hshift : a + b ≤ n ∧ mismatch a b ≤ k
  · rw [if_pos hshift, pairCoeff]
    symm
    refine Finset.card_nbij' (fun l => l ++ [(a, b)]) List.dropLast ?_ ?_ ?_ ?_
    · intro l hl
      have ⟨hsum, hbounded, hdegree⟩ := mem_pairFiber.mp (Finset.mem_coe.mp hl)
      apply Finset.mem_coe.mpr
      refine Finset.mem_filter.mpr ⟨mem_pairFiber.mpr ⟨?_, append_corner_bounded ha hb hbounded, ?_⟩,
        by simp⟩
      · rw [pairSum_append_corner, hsum]
        exact Nat.sub_add_cancel hshift.1
      · rw [pairAsymmetry_append_corner, hdegree]
        exact Nat.sub_add_cancel hshift.2
    · intro l hl
      obtain ⟨hl, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      obtain ⟨hsum, hbounded, hdegree⟩ := mem_pairFiber.mp hl
      obtain ⟨hdrop, hshape⟩ := bounded_corner_dropLast hbounded hc
      have hs : pairSum l.dropLast + (a + b) = n := by
        rw [← pairSum_append_corner, hshape, hsum]
      have hk : pairAsymmetry l.dropLast + mismatch a b = k := by
        rw [← pairAsymmetry_append_corner, hshape, hdegree]
      exact Finset.mem_coe.mpr (mem_pairFiber.mpr ⟨by omega, hdrop, by omega⟩)
    · intro l _
      simp only [List.dropLast_concat]
    · intro l hl
      obtain ⟨hl, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      exact (bounded_corner_dropLast (mem_pairFiber.mp hl).2.1 hc).2
  · rw [if_neg hshift, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl, hc⟩ := Finset.mem_filter.mp hl
    obtain ⟨hsum, hbounded, hdegree⟩ := mem_pairFiber.mp hl
    obtain ⟨_, hshape⟩ := bounded_corner_dropLast hbounded hc
    have hs : pairSum l.dropLast + (a + b) = n := by
      rw [← pairSum_append_corner, hshape, hsum]
    have hk : pairAsymmetry l.dropLast + mismatch a b = k := by
      rw [← pairAsymmetry_append_corner, hshape, hdegree]
    exact hshift ⟨by omega, by omega⟩

/-- The exact coefficient recurrence of the bounded pair-chain series. -/
theorem pairCoeff_recurrence {a b : Nat} (ha : 0 < a) (hb : 0 < b) (n k : Nat) :
    pairCoeff a b n k + pairCoeff (a - 1) (b - 1) n k =
      pairCoeff (a - 1) b n k + pairCoeff a (b - 1) n k +
        (if a + b ≤ n ∧ mismatch a b ≤ k then
          pairCoeff a b (n - (a + b)) (k - mismatch a b)
        else 0) := by
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := pairFiber a b n k) (fun l => (a, b) ∈ l)
  rw [corner_free_filter, card_corner_filter ha hb] at hpartition
  have hunion := Finset.card_union_add_card_inter
    (pairFiber (a - 1) b n k) (pairFiber a (b - 1) n k)
  rw [lower_inter] at hunion
  unfold pairCoeff at *
  omega

/-- A zero bound leaves only the empty chain of size and degree zero. -/
theorem pairCoeff_zero_bound {a b : Nat} (hzero : a = 0 ∨ b = 0) (n k : Nat) :
    pairCoeff a b n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  have hmem (l : List (Nat × Nat)) : l ∈ pairFiber a b n k ↔
      l = [] ∧ n = 0 ∧ k = 0 := by
    rw [mem_pairFiber, bounded_iff_nil_of_zero hzero]
    constructor
    · rintro ⟨hsum, rfl, hdegree⟩
      exact ⟨rfl, hsum.symm, hdegree.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  by_cases hnk : n = 0 ∧ k = 0
  · rw [if_pos hnk]
    have hfiber : pairFiber a b n k = {[]} := by
      ext l
      rw [hmem, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun hl => ⟨hl, hnk⟩⟩
    simp [pairCoeff, hfiber]
  · rw [if_neg hnk, pairCoeff, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact hnk ((hmem l).mp hl).2

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.PairChains

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.BoundedMonotone

/-- The weakly increasing lists in the interval with prescribed sum and asymmetry. -/
noncomputable def middleFiber (a b n k : ℕ) : Finset (List ℕ) := by
  classical
  exact (Finiteness.positiveLists n).filter
    (fun l => l ∈ M a b ∧ degreeOfAsymmetry l = k)

/-- The coefficient that counts the bounded middle lists. -/
noncomputable def m (a b n k : ℕ) : ℕ :=
  (middleFiber a b n k).card

theorem mem_middleFiber {a b n k : ℕ} {l : List ℕ} :
    l ∈ middleFiber a b n k ↔ l ∈ M a b ∧ l.sum = n ∧ degreeOfAsymmetry l = k := by
  classical
  rw [middleFiber, Finset.mem_filter, Finiteness.mem_positiveLists]
  constructor
  · rintro ⟨⟨hsum, _, _⟩, hm, hk⟩
    exact ⟨hm, hsum, hk⟩
  · rintro ⟨hm, hsum, hk⟩
    have hpos : ∀ x ∈ l, 0 < x := fun x hx => (hm.2 x hx).1
    let c : Composition n := ⟨l, fun hx => hpos _ hx, hsum⟩
    exact ⟨⟨hsum, hpos, c.length_le⟩, hm, hk⟩

private theorem degree_surround_of_lt {a b : ℕ} (hab : a < b) (l : List ℕ) :
    degreeOfAsymmetry (surround a b l) = 1 + degreeOfAsymmetry l := by
  rw [degreeOfAsymmetry_surround, mismatch, if_pos (ne_of_lt hab)]

private theorem card_both_endpoints {a b : ℕ} (ha : 0 < a) (hab : a < b) (n k : ℕ) :
    ((middleFiber a b n k).filter fun l => a ∈ l ∧ b ∈ l).card =
      if a + b ≤ n ∧ 1 ≤ k then m a b (n - (a + b)) (k - 1) else 0 := by
  classical
  by_cases hguard : a + b ≤ n ∧ 1 ≤ k
  · rw [if_pos hguard]
    obtain ⟨hn, hk⟩ := hguard
    unfold m
    symm
    refine Finset.card_nbij' (surround a b) (fun l => l.tail.dropLast) ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hm, hsum, hdegree⟩ := mem_middleFiber.mp (Finset.mem_coe.mp hl)
      obtain ⟨hm', hma, hmb⟩ :=
        (both_endpoints_iff ha hab (l := surround a b l)).2 ⟨l, hm, rfl⟩
      have hsum' : (surround a b l).sum = n := by
        rw [sum_surround, hsum]
        omega
      have hdegree' : degreeOfAsymmetry (surround a b l) = k := by
        rw [degree_surround_of_lt hab, hdegree]
        omega
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨mem_middleFiber.mpr ⟨hm', hsum', hdegree'⟩, hma, hmb⟩)
    · intro l hl
      obtain ⟨hfiber, hma, hmb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      obtain ⟨hm, hsum, hdegree⟩ := mem_middleFiber.mp hfiber
      obtain ⟨middle, hmiddle, rfl⟩ := (both_endpoints_iff ha hab).1 ⟨hm, hma, hmb⟩
      change (surround a b middle).sum = n at hsum
      change degreeOfAsymmetry (surround a b middle) = k at hdegree
      rw [sum_surround] at hsum
      rw [degree_surround_of_lt hab] at hdegree
      apply Finset.mem_coe.mpr
      apply mem_middleFiber.mpr
      simp only [List.tail_cons, List.dropLast_concat]
      exact ⟨hmiddle, by omega, by omega⟩
    · intro l _
      change (l ++ [b]).dropLast = l
      exact List.dropLast_concat
    · intro l hl
      obtain ⟨hfiber, hma, hmb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      obtain ⟨middle, _, rfl⟩ := (both_endpoints_iff ha hab).1
        ⟨(mem_middleFiber.mp hfiber).1, hma, hmb⟩
      change a :: (((middle ++ [b]).dropLast) ++ [b]) = a :: (middle ++ [b])
      rw [List.dropLast_concat]
  · rw [if_neg hguard, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hfiber, hma, hmb⟩ := Finset.mem_filter.mp hl
    obtain ⟨hm, hsum, hdegree⟩ := mem_middleFiber.mp hfiber
    obtain ⟨middle, _, rfl⟩ := (both_endpoints_iff ha hab).1 ⟨hm, hma, hmb⟩
    change (surround a b middle).sum = n at hsum
    change degreeOfAsymmetry (surround a b middle) = k at hdegree
    rw [sum_surround] at hsum
    rw [degree_surround_of_lt hab] at hdegree
    exact hguard ⟨by omega, by omega⟩

/-- Inclusion–exclusion on the narrowed intervals and removal of both endpoints
give the bounded middle recurrence. -/
theorem m_recurrence {a b : ℕ} (ha : 0 < a) (hab : a < b) (n k : ℕ) :
    m a b n k + m (a + 1) (b - 1) n k =
      m (a + 1) b n k + m a (b - 1) n k +
        (if a + b ≤ n ∧ 1 ≤ k then m a b (n - (a + b)) (k - 1) else 0) := by
  classical
  have hb : 0 < b := ha.trans hab
  have hresidual :
      (middleFiber a b n k).filter (fun l => ¬ (a ∈ l ∧ b ∈ l)) =
        middleFiber (a + 1) b n k ∪ middleFiber a (b - 1) n k := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_union, mem_middleFiber]
    have h := Set.ext_iff.mp (residual_eq_union (a := a) hb) l
    change (l ∈ M a b ∧ ¬ (a ∈ l ∧ b ∈ l)) ↔
      (l ∈ M (a + 1) b ∨ l ∈ M a (b - 1)) at h
    constructor
    · rintro ⟨⟨hm, hsum, hk⟩, hendpoints⟩
      rcases h.mp ⟨hm, hendpoints⟩ with hlo | hhi
      · exact Or.inl ⟨hlo, hsum, hk⟩
      · exact Or.inr ⟨hhi, hsum, hk⟩
    · rintro (⟨hm, hsum, hk⟩ | ⟨hm, hsum, hk⟩)
      · obtain ⟨hm', hendpoints⟩ := h.mpr (Or.inl hm)
        exact ⟨⟨hm', hsum, hk⟩, hendpoints⟩
      · obtain ⟨hm', hendpoints⟩ := h.mpr (Or.inr hm)
        exact ⟨⟨hm', hsum, hk⟩, hendpoints⟩
  have hoverlap :
      middleFiber (a + 1) b n k ∩ middleFiber a (b - 1) n k =
        middleFiber (a + 1) (b - 1) n k := by
    ext l
    simp only [Finset.mem_inter, mem_middleFiber]
    have h := Set.ext_iff.mp (narrowed_inter_eq (a := a) hb) l
    change (l ∈ M (a + 1) b ∧ l ∈ M a (b - 1)) ↔
      l ∈ M (a + 1) (b - 1) at h
    constructor
    · rintro ⟨⟨hlo, hsum, hk⟩, hhi, _, _⟩
      exact ⟨h.mp ⟨hlo, hhi⟩, hsum, hk⟩
    · rintro ⟨hm, hsum, hk⟩
      obtain ⟨hlo, hhi⟩ := h.mpr hm
      exact ⟨⟨hlo, hsum, hk⟩, hhi, hsum, hk⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := middleFiber a b n k) (fun l => a ∈ l ∧ b ∈ l)
  rw [hresidual, card_both_endpoints ha hab] at hpartition
  have hunion := Finset.card_union_add_card_inter
    (middleFiber (a + 1) b n k) (middleFiber a (b - 1) n k)
  rw [hoverlap] at hunion
  unfold m at hpartition ⊢
  omega

private theorem nil_mem_middleFiber_iff (a b n k : ℕ) :
    [] ∈ middleFiber a b n k ↔ n = 0 ∧ k = 0 := by
  have hdegree : degreeOfAsymmetry ([] : List ℕ) = 0 := by
    simp [degreeOfAsymmetry]
  simp only [mem_middleFiber, nil_mem_M, List.sum_nil, hdegree, true_and, eq_comm]

private theorem m_of_only_nil (a b n k : ℕ)
    (h : ∀ l ∈ middleFiber a b n k, l = []) :
    m a b n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  classical
  by_cases hnk : n = 0 ∧ k = 0
  · rw [if_pos hnk]
    have heq : middleFiber a b n k = {[]} := by
      ext l
      constructor
      · intro hl
        exact Finset.mem_singleton.mpr (h l hl)
      · intro hl
        rw [Finset.mem_singleton.mp hl]
        exact (nil_mem_middleFiber_iff a b n k).mpr hnk
    rw [m, heq, Finset.card_singleton]
  · rw [if_neg hnk, m, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    rw [h l hl] at hl
    exact hnk ((nil_mem_middleFiber_iff a b n k).mp hl)

/-- An interval with no positive entries admits only the empty list. -/
theorem m_empty_interval {a b : ℕ} (h : b < a ∨ b = 0) (n k : ℕ) :
    m a b n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  apply m_of_only_nil
  intro l hl
  cases l with
  | nil => rfl
  | cons x xs =>
    have hm := (mem_middleFiber.mp hl).1
    obtain ⟨hxpos, hxlo, hxhi⟩ := hm.2 x List.mem_cons_self
    rcases h with hlt | hzero <;> omega

private theorem degree_replicate (len a : ℕ) :
    degreeOfAsymmetry (List.replicate len a) = 0 := by
  unfold degreeOfAsymmetry
  apply List.countP_eq_zero.mpr
  intro i hi hmismatch
  have hi' : i < (List.replicate len a).length / 2 := List.mem_range.mp hi
  have hne := (mirroredMismatch_iff hi').mp hmismatch
  exact hne (by simp only [List.getElem_replicate])

private theorem diagonal_shape {a n k : ℕ} {l : List ℕ}
    (hl : l ∈ middleFiber a a n k) :
    l = List.replicate l.length a ∧ n = l.length * a ∧ k = 0 := by
  obtain ⟨hm, hsum, hdegree⟩ := mem_middleFiber.mp hl
  have hrep : l = List.replicate l.length a := by
    apply List.eq_replicate_of_mem
    intro x hx
    exact le_antisymm (hm.2 x hx).2.2 (hm.2 x hx).2.1
  refine ⟨hrep, ?_, ?_⟩
  · calc
      n = l.sum := hsum.symm
      _ = (List.replicate l.length a).sum := congrArg List.sum hrep
      _ = l.length * a := List.sum_const_nat _ _
  · exact hdegree.symm.trans ((congrArg degreeOfAsymmetry hrep).trans (degree_replicate _ _))

/-- A diagonal fiber consists of a single constant list when its sum and
asymmetry are compatible with the common entry. -/
theorem m_diagonal {a : ℕ} (ha : 0 < a) (n k : ℕ) :
    m a a n k = if a ∣ n ∧ k = 0 then 1 else 0 := by
  classical
  by_cases hnk : a ∣ n ∧ k = 0
  · rw [if_pos hnk]
    obtain ⟨⟨len, hsum⟩, hk⟩ := hnk
    have hprod : len * a = n := (Nat.mul_comm len a).trans hsum.symm
    have heq : middleFiber a a n k = {List.replicate len a} := by
      ext l
      constructor
      · intro hl
        obtain ⟨hrep, hsize, _⟩ := diagonal_shape hl
        have hlen : l.length = len := Nat.mul_right_cancel ha (hsize.symm.trans hprod.symm)
        exact Finset.mem_singleton.mpr (by simpa only [hlen] using hrep)
      · intro hl
        rw [Finset.mem_singleton.mp hl]
        apply mem_middleFiber.mpr
        refine ⟨⟨List.sortedLE_replicate len, ?_⟩, ?_, (degree_replicate len a).trans hk.symm⟩
        · intro x hx
          have hxa : x = a := List.eq_of_mem_replicate hx
          subst x
          exact ⟨ha, le_rfl, le_rfl⟩
        · exact (List.sum_const_nat len a).trans hprod
    rw [m, heq, Finset.card_singleton]
  · rw [if_neg hnk, m, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨_, hsize, hk⟩ := diagonal_shape hl
    exact hnk ⟨⟨l.length, hsize.trans (Nat.mul_comm _ _)⟩, hk⟩

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.BoundedMonotone
