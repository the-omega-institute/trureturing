/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimal allocations on a fixed spine up to reversal. -/

import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.CaterpillarModel

set_option autoImplicit false

open SimpleGraph Poklukar.Caterpillar Poklukar.Allocation

namespace Poklukar.Classification

variable {m c K : ℕ}

private def internalEcc (i : Fin m) : ℚ := spineEcc (internal i)

private theorem internal_rev (i : Fin m) : internal i.rev = (internal i).rev := by
  apply Fin.ext
  simp only [internal, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  have := i.isLt
  omega

private theorem internalEcc_rev (i : Fin m) : internalEcc i.rev = internalEcc i := by
  unfold internalEcc
  rw [internal_rev]
  congr 1
  simp only [spineEcc, Fin.val_rev]
  have hi := (internal i).isLt
  omega

private theorem extend_rev (k : Fin m → ℕ) :
    extend (fun i => k i.rev) = fun i => extend k i.rev := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_zero, Fin.rev_zero, extend_last]
  · refine Fin.lastCases ?_ (fun s => ?_) j
    · have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      rw [hlast, extend_last, Fin.rev_last, extend_zero]
    · have hi : s.castSucc.succ = internal s := Fin.ext rfl
      rw [hi, ← internal_rev, extend_internal, extend_internal]

private theorem rankedEcc_pos (t : Fin m) : 0 < rankedEcc (m + 1) t := by
  rw [← spineEcc_alternating]
  have h : 0 < (internal (alternatingOrder m t)).val := Nat.succ_pos _
  unfold spineEcc
  exact_mod_cast (h.trans_le (le_max_left _ _))

private theorem rankedEcc_antitone : Antitone (fun t : Fin m => rankedEcc (m + 1) t) := by
  intro i j hij
  have h : rankDepth i ≤ rankDepth j := by
    unfold rankDepth
    exact Nat.div_le_div_right (Nat.add_le_add_right hij 2)
  unfold rankedEcc
  exact sub_le_sub_left (by exact_mod_cast h) _

private theorem paired_ranks {i j : Fin m} (hij : i < j)
    (he : rankDepth i = rankDepth j) :
    alternatingOrder m j = (alternatingOrder m i).rev ∧
      alternatingOrder m i < alternatingOrder m j := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  change (i.val + 2) / 2 = (j.val + 2) / 2 at he
  have heven : i.val % 2 = 0 := by omega
  have hodd : j.val % 2 ≠ 0 := by omega
  change (⟨_, _⟩ : Fin m) = (alternatingOrder m i).rev ∧
    (if i.val % 2 = 0 then i.val / 2 else m - 1 - i.val / 2) <
      (if j.val % 2 = 0 then j.val / 2 else m - 1 - j.val / 2)
  constructor
  · apply Fin.ext
    rw [Fin.val_rev]
    change (if j.val % 2 = 0 then j.val / 2 else m - 1 - j.val / 2) =
      m - ((if i.val % 2 = 0 then i.val / 2 else m - 1 - i.val / 2) + 1)
    rw [ite_eq_left heven, ite_eq_right hodd]
    omega
  · rw [ite_eq_left heven, ite_eq_right hodd]
    omega

private theorem depth_of_reflection (i : Fin m) :
    rankDepth ((alternatingOrder m).symm i.rev) = rankDepth ((alternatingOrder m).symm i) := by
  have h (j : Fin m) := spineEcc_alternating ((alternatingOrder m).symm j)
  simp only [Equiv.apply_symm_apply] at h
  have he : rankedEcc (m + 1) ((alternatingOrder m).symm i.rev) =
      rankedEcc (m + 1) ((alternatingOrder m).symm i) := by
    rw [← h i.rev, ← h i]
    exact internalEcc_rev i
  unfold rankedEcc at he
  exact_mod_cast (sub_right_inj.mp he)

private def swaps (k : Fin m → ℕ) (i : Fin m) : Prop :=
  (i < i.rev ∧ k i < k i.rev) ∨ (i.rev < i ∧ k i.rev < k i)

private theorem swaps_rev (k : Fin m → ℕ) (i : Fin m) : swaps k i.rev ↔ swaps k i := by
  simp only [swaps, Fin.rev_rev, or_comm]

private def orient (k : Fin m → ℕ) (i : Fin m) : Fin m :=
  if (i < i.rev ∧ k i < k i.rev) ∨ (i.rev < i ∧ k i.rev < k i) then i.rev else i

private theorem orient_apply (k : Fin m → ℕ) (i : Fin m) :
    orient k i = i ∨ orient k i = i.rev := by
  unfold orient
  split <;> simp

private theorem orient_involutive (k : Fin m → ℕ) : Function.Involutive (orient k) := by
  intro i
  by_cases h : swaps k i
  · have h' := (swaps_rev k i).mpr h
    have hi : orient k i = i.rev := ite_eq_left h
    have hr : orient k i.rev = i.rev.rev := ite_eq_left h'
    rw [hi, hr, Fin.rev_rev]
  · have hi : orient k i = i := ite_eq_right h
    rw [hi, hi]

private theorem orient_orders (k : Fin m → ℕ) {i : Fin m} (hi : i < i.rev) :
    k (orient k i.rev) ≤ k (orient k i) := by
  by_cases h : k i < k i.rev
  · have h' : swaps k i := Or.inl ⟨hi, h⟩
    have ht : orient k i = i.rev := ite_eq_left h'
    have hu : orient k i.rev = i.rev.rev := ite_eq_left ((swaps_rev k i).mpr h')
    rw [ht, hu, Fin.rev_rev]
    exact h.le
  · have h' : ¬ swaps k i := by
      rintro (⟨_, hh⟩ | ⟨hh, _⟩)
      · exact h hh
      · exact (not_lt_of_gt hi) hh
    have ht : orient k i = i := ite_eq_right h'
    have hu : orient k i.rev = i.rev := ite_eq_right (fun hs => h' ((swaps_rev k i).mp hs))
    rw [ht, hu]
    exact Nat.le_of_not_gt h

private theorem ecc_orient (k : Fin m → ℕ) (i : Fin m) :
    internalEcc (orient k i) = internalEcc i := by
  rcases orient_apply k i with h | h
  · rw [h]
  · rw [h, internalEcc_rev]

private theorem eq_canonical_of_packed {k : Fin m → ℕ}
    (hcap : ∀ i, k i ≤ c) (hpacked : ∀ ⦃i j⦄, i < j → k i = c ∨ k j = 0) :
    k = canonical c (∑ i, k i) := by
  induction m with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have hsum := Fin.sum_univ_succ k
    have hhead : k 0 = min c (∑ i, k i) := by
      by_cases hfull : k 0 = c
      · omega
      · have htail : ∀ i : Fin m, k i.succ = 0 :=
          fun i => (hpacked (Fin.succ_pos i)).resolve_left hfull
        simp only [htail, Finset.sum_const_zero, Nat.add_zero] at hsum
        rw [hsum, min_eq_right (hcap 0)]
    have htail : (∑ i : Fin m, k i.succ) = (∑ i, k i) - c := by omega
    have hind := ih (fun i => hcap i.succ)
      (fun _ _ hij => hpacked (Fin.succ_lt_succ_iff.mpr hij))
    funext i
    refine Fin.cases hhead (fun j => ?_) i
    have he := congrFun hind j
    simp only [canonical, Fin.val_succ, Nat.mul_succ, ← Nat.sub_sub, htail] at he ⊢
    simpa only [Nat.sub_sub, Nat.add_comm] using he

private theorem canonical_orientation {k : Fin m → ℕ} (hcap : ∀ i, k i ≤ c)
    (htotal : (∑ i, k i) = K) (hcon : Concentrated c k)
    (horder : RespectsEccentricity internalEcc k) :
    (fun t => k (orient k (alternatingOrder m t))) = canonical c K := by
  let e := (alternatingOrder m).trans ((orient_involutive k).toPerm (orient k))
  let l := fun t => k (e t)
  have hlcap : ∀ i, l i ≤ c := fun i => hcap (e i)
  have hlsum : (∑ i, l i) = K := (e.sum_comp k).trans htotal
  have hlord : Antitone l := by
    intro i j hij
    obtain he | he := lt_or_eq_of_le (rankedEcc_antitone hij)
    · apply horder
      change internalEcc (orient k (alternatingOrder m j)) <
        internalEcc (orient k (alternatingOrder m i))
      rw [ecc_orient, ecc_orient]
      simpa only [internalEcc, spineEcc_alternating] using he
    · by_cases hij' : i = j
      · simp [hij']
      have hdep : rankDepth i = rankDepth j := by
        unfold rankedEcc at he
        exact_mod_cast (sub_right_inj.mp he.symm)
      obtain ⟨hpair, hleft⟩ := paired_ranks (lt_of_le_of_ne hij hij') hdep
      change k (orient k (alternatingOrder m j)) ≤ k (orient k (alternatingOrder m i))
      rw [hpair]
      exact orient_orders k (hpair ▸ hleft)
  have hpack : ∀ ⦃i j⦄, i < j → l i = c ∨ l j = 0 := by
    intro i j hij
    by_contra! h
    have hle := hlord hij.le
    have he := hcon (show 0 < k (e i) by change 0 < l i; omega)
      (show k (e i) < c by have := hlcap i; change l i < c; omega)
      (show 0 < k (e j) by change 0 < l j; omega)
      (show k (e j) < c by have := hlcap i; change l j < c; omega)
    exact hij.ne (e.injective he)
  rw [← hlsum]
  exact eq_canonical_of_packed hlcap hpack

private theorem canonical_eq_cap_of_lt {i : Fin m} (hc : 0 < c) (hi : i.val < K / c) :
    canonical c K i = c := by
  have hm := (Nat.le_div_iff_mul_le hc).mp (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul, mul_comm i.val c] at hm
  exact min_eq_left (by omega)

private theorem canonical_eq_zero_of_gt {i : Fin m} (hc : 0 < c) (hi : K / c < i.val) :
    canonical c K i = 0 := by
  have hm := (Nat.div_lt_iff_lt_mul hc).mp hi
  unfold canonical
  rw [Nat.sub_eq_zero_of_le (by simpa only [mul_comm] using hm.le), Nat.min_zero]

private theorem canonical_pair_depth (hc : 0 < c) {i j : Fin m}
    (he : rankDepth i = rankDepth j) (hne : canonical c K i ≠ canonical c K j) :
    rankDepth i = rankDepth (K / c) := by
  have hi : i ≠ j := fun h => hne (congrArg _ h)
  have hod : i.val ≠ j.val := fun h => hi (Fin.ext h)
  have hdepth : (i.val + 2) / 2 = (j.val + 2) / 2 := he
  rcases lt_trichotomy i.val (K / c) with hlt | heq | hgt
  · have hj : j.val ≤ K / c := by omega
    by_cases hj' : j.val = K / c
    · simpa only [← hj'] using he
    have h' : j.val < K / c := lt_of_le_of_ne hj hj'
    exact (hne ((canonical_eq_cap_of_lt hc hlt).trans
      (canonical_eq_cap_of_lt hc h').symm)).elim
  · exact congrArg rankDepth heq
  · have hj : K / c ≤ j.val := by omega
    by_cases hj' : j.val = K / c
    · simpa only [← hj'] using he
    have h' : K / c < j.val := lt_of_le_of_ne hj (Ne.symm hj')
    exact (hne ((canonical_eq_zero_of_gt hc hgt).trans
      (canonical_eq_zero_of_gt hc h').symm)).elim

private theorem two_ranks_per_depth {x y z : Fin m} (hxy : rankDepth x = rankDepth y)
    (hxz : rankDepth x = rankDepth z) (hne : x ≠ y) : z = x ∨ z = y := by
  have hn : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have hxy' : (x.val + 2) / 2 = (y.val + 2) / 2 := hxy
  have hxz' : (x.val + 2) / 2 = (z.val + 2) / 2 := hxz
  have h : z.val = x.val ∨ z.val = y.val := by omega
  exact h.imp Fin.ext Fin.ext

/-- An optimal allocation agrees with the canonical one in one of the two spine orientations. -/
private theorem counts_eq_canonical_or_reverse {k : Fin m → ℕ} (hc : 0 < c)
    (hcap : ∀ i, k i ≤ c) (htotal : (∑ i, k i) = K)
    (hcon : Concentrated c k) (horder : RespectsEccentricity internalEcc k) :
    k = canonicalCounts m c K ∨ k = fun i => canonicalCounts m c K i.rev := by
  let l := canonicalCounts m c K
  have hsort (i : Fin m) : k (orient k i) = l i := by
    have h := congrFun (canonical_orientation hcap htotal hcon horder)
      ((alternatingOrder m).symm i)
    simpa only [l, canonicalCounts, Equiv.apply_symm_apply] using h
  have hpairs (i : Fin m) : (k i = l i ∧ k i.rev = l i.rev) ∨
      (k i = l i.rev ∧ k i.rev = l i) := by
    by_cases h : swaps k i
    · have hi : orient k i = i.rev := ite_eq_left h
      have hr : orient k i.rev = i.rev.rev := ite_eq_left ((swaps_rev k i).mpr h)
      have h₁ := hsort i
      have h₂ := hsort i.rev
      rw [hi] at h₁
      rw [hr, Fin.rev_rev] at h₂
      exact Or.inr ⟨h₂, h₁⟩
    · have hi : orient k i = i := ite_eq_right h
      have hr : orient k i.rev = i.rev := ite_eq_right (fun h' => h ((swaps_rev k i).mp h'))
      have h₁ := hsort i
      have h₂ := hsort i.rev
      rw [hi] at h₁
      rw [hr] at h₂
      exact Or.inl ⟨h₁, h₂⟩
  have hdepth (i : Fin m) (hi : l i ≠ l i.rev) :
      rankDepth ((alternatingOrder m).symm i) = rankDepth (K / c) :=
    canonical_pair_depth hc (depth_of_reflection i).symm hi
  by_cases h : k = l
  · exact Or.inl h
  right
  have hex : ∃ i, k i ≠ l i := by simpa only [funext_iff, not_forall] using h
  obtain ⟨i, hi⟩ := hex
  have hflip := (hpairs i).resolve_left (fun h => hi h.1)
  have huneq : l i ≠ l i.rev := fun hh => hi (hflip.1.trans hh.symm)
  have hir : i ≠ i.rev := fun h' => huneq (congrArg l h')
  funext j
  change k j = l j.rev
  by_cases hj : l j = l j.rev
  · exact (hpairs j).elim (fun h' => h'.1.trans hj) And.left
  · have he := (hdepth i huneq).trans (hdepth j hj).symm
    have hp := two_ranks_per_depth (depth_of_reflection i).symm he
      (fun h' => hir ((alternatingOrder m).symm.injective h'))
    rcases hp with hp | hp
    · rw [(alternatingOrder m).symm.injective hp]
      exact hflip.1
    · rw [(alternatingOrder m).symm.injective hp, Fin.rev_rev]
      exact hflip.2

private theorem inverseIndex_eq_ranked (k : Fin m → ℕ) :
    Poklukar.Caterpillar.inverseIndex (Graph (extend k)) =
      2 * (m + 1 : ℚ) + score (fun t : Fin m => rankedEcc (m + 1) t) (k ∘ alternatingOrder m) := by
  rw [inverseIndex_eq_score]
  congr 1
  unfold score
  rw [← (alternatingOrder m).sum_comp]
  simp only [Function.comp_apply, spineEcc_alternating]

theorem allocation_score_le {k : Fin m → ℕ} (hcap : ∀ i, k i ≤ c)
    (htotal : (∑ i, k i) = K) :
    Poklukar.Caterpillar.inverseIndex (Graph (extend k)) ≤
      Poklukar.Caterpillar.inverseIndex (canonicalGraph m c K) := by
  rw [inverseIndex_eq_ranked, inverseIndex_canonical_eq_rankedScore]
  apply add_le_add_right
  exact score_le_canonical rankedEcc_pos rankedEcc_antitone (fun i => hcap (alternatingOrder m i))
    (((alternatingOrder m).sum_comp k).trans htotal)

/-- Equality in the fixed-diameter score bound yields a canonical graph isomorphism. -/
theorem canonical_iso_of_score_eq {k : Fin m → ℕ} (hc : 0 < c)
    (hcap : ∀ i, k i ≤ c) (htotal : (∑ i, k i) = K)
    (hscore : Poklukar.Caterpillar.inverseIndex (Graph (extend k)) =
      Poklukar.Caterpillar.inverseIndex (canonicalGraph m c K)) :
    Nonempty (Graph (extend k) ≃g canonicalGraph m c K) := by
  rw [inverseIndex_eq_ranked, inverseIndex_canonical_eq_rankedScore, add_right_inj] at hscore
  let e := alternatingOrder m
  have heq := (score_eq_canonical_iff rankedEcc_pos rankedEcc_antitone
    (fun i => hcap (e i)) ((e.sum_comp k).trans htotal)).mp hscore
  have hcon : Concentrated c k := by
    intro i j hi hic hj hjc
    have h (s : Fin m) : e (e.symm s) = s := e.apply_symm_apply s
    apply e.symm.injective
    apply heq.1 <;> simpa only [Function.comp_apply, h] using ‹_›
  have ho : RespectsEccentricity internalEcc k := by
    intro i j hij
    have h (s : Fin m) : e (e.symm s) = s := e.apply_symm_apply s
    have he (s : Fin m) : rankedEcc (m + 1) (e.symm s) = internalEcc s := by
      rw [← spineEcc_alternating, show alternatingOrder m (e.symm s) = s from h s]
      rfl
    have hp := heq.2 (i := e.symm i) (j := e.symm j) (by simpa only [he] using hij)
    simpa only [Function.comp_apply, h] using hp
  rcases counts_eq_canonical_or_reverse hc hcap htotal hcon ho with h | h
  · subst k
    exact ⟨SimpleGraph.Iso.refl⟩
  · subst k
    rw [extend_rev]
    exact ⟨reverseCaterpillarIso _⟩

end Poklukar.Classification
