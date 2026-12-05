/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strong offsets and the overlap-sensitive upper bound for common insertion. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeCutCoordinates
import D5.S1.Words.ZeroCyclicEqualization.KawabeCost

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open Quiver (Path)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ}

/-- A cut after a position of minimum cumulative height. -/
def HeightMinimum (u v : Fin n → Bool) (c : Fin n) : Prop :=
  ∀ t, height u v c ≤ height u v t

/-- Every vertex has a path from and to the last label under the lattice-path edge criteria. -/
theorem strong_of_increasing_edges [NeZero w] (G : Graph (Fin w) (Fin n))
    (incoming : ∀ j : Fin w, ∃ e, G.head e = j ∧ (G.tail e = -1 ∨ G.tail e < j))
    (outgoing : ∀ i : Fin w, i ≠ -1 → ∃ e, G.tail e = i ∧ i < G.head e) :
    G.StronglyConnected := by
  let _ := G.forward
  let root : Fin w := -1
  have toVertex (j : Fin w) : Nonempty (Path root j) := by
    induction j using (measure (fun j : Fin w => j.val)).wf.induction with
    | h j ih =>
      obtain ⟨e, hhead, htail⟩ := incoming j
      have hprev : Nonempty (Path root (G.tail e)) := by
        rcases htail with h | h
        · exact ⟨h ▸ Path.nil⟩
        · exact ih _ h
      obtain ⟨p⟩ := hprev
      exact ⟨p.cons ⟨e, rfl, hhead⟩⟩
  have fromVertex (i : Fin w) : Nonempty (Path i root) := by
    induction i using (measure (fun i : Fin w => w - i.val)).wf.induction with
    | h i ih =>
      by_cases hi : i = root
      · subst i
        exact ⟨Path.nil⟩
      · obtain ⟨e, htail, hhead⟩ := outgoing i hi
        have hn : w - (G.head e).val < w - i.val := by
          have hlt : i.val < (G.head e).val := hhead
          have hb := (G.head e).isLt
          omega
        obtain ⟨p⟩ := ih _ hn
        have edge : @Quiver.Hom _ G.forward i (G.head e) := ⟨e, htail, rfl⟩
        exact ⟨(Path.nil.cons edge).comp p⟩
  intro a b
  obtain ⟨p⟩ := fromVertex a
  obtain ⟨q⟩ := toVertex b
  exact ⟨p.comp q⟩

private theorem val_last_gap [NeZero w] : ((-1 : Fin w) : ℕ) = w - 1 := by
  cases w with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ w => exact Fin.coe_neg_one

private theorem gapIndex_eq_last_of_prefix_zero [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {t : Fin n} (ht : prefixCount u t = 0) :
    gapIndex w u t = -1 := by
  apply Fin.ext
  rw [gapIndex_val_cases hu, ht, val_last_gap]
  simp

private theorem gapIndex_val_of_count_pos [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {t : Fin n} (ht : 0 < prefixCount u t) :
    (gapIndex w u t).val = prefixCount u t - 1 := by
  rw [gapIndex_val_cases hu, ite_eq_right (Nat.ne_of_gt ht)]

/-- Normalized offset zero works when the path stays above the diagonal and
no common one ends on the diagonal. The last normalized gaps also overlap. -/
theorem strong_zero_and_overlap_of_no_diagonal_common [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w)
    (habove : ∀ t, prefixCount v t ≤ prefixCount u t)
    (hdiag : ∀ t, u t = true → v t = true → prefixCount u t ≠ prefixCount v t) :
    (alignedGraph w u v 0).StronglyConnected ∧
      0 < gapZeros w u (-1) ∧ 0 < gapZeros w v (-1) := by
  let G := alignedGraph w u v 0
  have tail (t : Fin n) : G.tail t = gapIndex w v t := by
    simp [G, alignedGraph_tail]
  have head (t : Fin n) : G.head t = gapIndex w u t := rfl
  have strict_positions (j : Fin w) : oneAt hu j < oneAt hv j := by
    let t := oneAt hv j
    have ht : prefixCount v t = j.val + 1 := prefixCount_eq_at_one hv j
    have huj := (oneAt_le_iff_prefix hu j t).mpr (by have := habove t; omega)
    refine lt_of_le_of_ne huj ?_
    intro h
    have he := prefixCount_eq_at_one hu j
    rw [h] at he
    have hb := oneAt_bit hu j
    rw [h] at hb
    exact hdiag t hb (oneAt_bit hv j) (he.trans ht.symm)
  have earlier (j : Fin w) : prefixCount v (oneAt hu j) ≤ j.val :=
    Nat.le_of_not_gt (fun h =>
      (strict_positions j).not_ge ((oneAt_le_iff_prefix hv j _).mpr h))
  refine ⟨strong_of_increasing_edges G ?_ ?_, ?_, ?_⟩
  · intro j
    refine ⟨oneAt hu j, (head _).trans (gapIndex_oneAt hu j), ?_⟩
    rw [tail]
    have hb := earlier j
    by_cases hz : prefixCount v (oneAt hu j) = 0
    · exact Or.inl (gapIndex_eq_last_of_prefix_zero hv hz)
    · right
      change (gapIndex w v (oneAt hu j)).val < j.val
      rw [gapIndex_val_of_count_pos hv (Nat.pos_of_ne_zero hz)]
      omega
  · intro i hi
    have hnext : i.val + 1 < w := by
      have hne : i.val ≠ w - 1 := by
        intro he
        exact hi (Fin.ext (he.trans val_last_gap.symm))
      have := i.isLt
      omega
    let t := oneAt hv i
    have ht : prefixCount v t = i.val + 1 := prefixCount_eq_at_one hv i
    by_cases hab : i.val + 1 < prefixCount u t
    · refine ⟨t, (tail _).trans (gapIndex_oneAt hv i), ?_⟩
      change i.val < (gapIndex w u t).val
      rw [gapIndex_val_of_count_pos hu (by omega)]
      omega
    · have huEq : prefixCount u t = i.val + 1 := by have := habove t; omega
      let j : Fin w := ⟨i.val + 1, hnext⟩
      let q := oneAt hu j
      have htq : t < q := lt_of_not_ge (fun he => by
        have hh := (oneAt_le_iff_prefix hu j t).mp he
        change i.val + 1 < prefixCount u t at hh
        omega)
      have hbq : prefixCount v q = i.val + 1 := by
        have hb := earlier j
        have hl := (oneAt_le_iff_prefix hv i q).mp htq.le
        change prefixCount v q ≤ i.val + 1 at hb
        omega
      refine ⟨q, ?_, ?_⟩
      · apply Fin.ext
        rw [tail, gapIndex_val_of_count_pos hv (by omega), hbq]
        omega
      · rw [head, gapIndex_oneAt hu]
        exact Nat.lt_succ_self i.val
  · let t := oneAt hv (-1)
    have hlast := strict_positions (-1)
    have hprefix : prefixCount u t = w := by
      have hle := (oneAt_le_iff_prefix hu (-1) t).mp hlast.le
      have hupper := prefixCount_le_weight u t
      rw [val_last_gap] at hle
      have := NeZero.pos w
      omega
    have hb : u t = false := by
      by_contra hn
      obtain ⟨i, hi⟩ := exists_oneAt hu (by simpa using hn)
      have hil : i ≤ (-1 : Fin w) := by
        change i.val ≤ ((-1 : Fin w) : ℕ)
        rw [val_last_gap]
        have := i.isLt
        omega
      have hh := (oneAt hu).monotone hil
      rw [hi] at hh
      exact hlast.not_ge hh
    have hg : gapIndex w u t = -1 := by
      apply Fin.ext
      have := NeZero.pos w
      rw [gapIndex_val_of_count_pos hu (by omega), hprefix, val_last_gap]
    exact card_pos.mpr ⟨t, by simp [gapBlock, hg, hb]⟩
  · let t := oneAt hu (0 : Fin w)
    have hz : prefixCount v t = 0 := Nat.eq_zero_of_le_zero (earlier (0 : Fin w))
    have hb : v t = false := by
      by_contra hn
      obtain ⟨i, hi⟩ := exists_oneAt hv (show v t = true by simpa using hn)
      rw [← hi, prefixCount_eq_at_one hv] at hz
      omega
    have hg := gapIndex_eq_last_of_prefix_zero hv hz
    exact card_pos.mpr ⟨t, by simp [gapBlock, hg, hb]⟩

private theorem shifted_tail_val [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {t : Fin n} (ht : 1 < prefixCount u t) :
    (gapIndex w u t - 1).val = prefixCount u t - 2 := by
  have he := gapIndex_val_of_count_pos hu (show 0 < prefixCount u t by omega)
  have hn : gapIndex w u t ≠ 0 := by
    intro h
    rw [h, Fin.val_zero] at he
    omega
  rw [Fin.val_sub_one_of_ne_zero hn, he]
  omega

/-- Normalized offset one works after a cut starting with a common one.
It suffices that every prefix of the second word contains a one. -/
theorem strong_one_of_first_common [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w)
    (habove : ∀ t, prefixCount v t ≤ prefixCount u t)
    (hpositive : ∀ t, 0 < prefixCount v t) :
    (alignedGraph w u v 1).StronglyConnected := by
  let G := alignedGraph w u v 1
  have tail (t : Fin n) : G.tail t = gapIndex w v t - 1 := alignedGraph_tail u v 1 t
  have head (t : Fin n) : G.head t = gapIndex w u t := rfl
  apply strong_of_increasing_edges G
  · intro j
    let t := oneAt hu j
    have hU : prefixCount u t = j.val + 1 := prefixCount_eq_at_one hu j
    have hp := hpositive t
    have hB := habove t
    refine ⟨t, (head _).trans (gapIndex_oneAt hu j), ?_⟩
    rw [tail]
    by_cases h : prefixCount v t = 1
    · have hg : gapIndex w v t = 0 := by
        apply Fin.ext
        rw [gapIndex_val_of_count_pos hv hp, h, Fin.val_zero]
      exact Or.inl (by simp [hg])
    · right
      change (gapIndex w v t - 1).val < j.val
      rw [shifted_tail_val hv (by omega)]
      omega
  · intro i hi
    have hnext : i.val + 1 < w := by
      have hne : i.val ≠ w - 1 := by
        intro he
        exact hi (Fin.ext (he.trans val_last_gap.symm))
      have := i.isLt
      omega
    let j : Fin w := ⟨i.val + 1, hnext⟩
    let t := oneAt hv j
    have hV : prefixCount v t = i.val + 2 := prefixCount_eq_at_one hv j
    have hB := habove t
    refine ⟨t, ?_, ?_⟩
    · apply Fin.ext
      rw [tail, shifted_tail_val hv (by omega), hV]
      omega
    · change i.val < (gapIndex w u t).val
      rw [gapIndex_val_of_count_pos hu (by omega)]
      omega

/-- An edge-preserving relabeling with a surjective vertex map preserves strong connectivity. -/
theorem strong_of_relabel {V E V' E' : Type*} {G : Graph V E} {G' : Graph V' E'}
    (f : V → V') (g : E → E') (hf : Function.Surjective f)
    (hhead : ∀ e, G'.head (g e) = f (G.head e))
    (htail : ∀ e, G'.tail (g e) = f (G.tail e))
    (hG : G.StronglyConnected) : G'.StronglyConnected := by
  let _ := G.forward
  let _ := G'.forward
  let F : @Prefunctor V G.forward V' G'.forward :=
    { obj := f
      map := fun e => ⟨g e.val, (htail _).trans (congrArg f e.property.1),
        (hhead _).trans (congrArg f e.property.2)⟩ }
  intro a b
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  obtain ⟨p⟩ := hG a' b'
  exact ⟨F.mapPath p⟩

/-- Restores the original gap and position labels after a cut.
The original paper offset is the normalized offset plus the second shift minus the first. -/
theorem strong_original_of_cut [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (c : Fin n) (r' : Fin w)
    (h : (alignedGraph w (cutWord c u) (cutWord c v) r').StronglyConnected) :
    (alignedGraph w u v (r' + (gapIndex w v c + 1) - (gapIndex w u c + 1))).StronglyConnected := by
  let cu := gapIndex w u c + 1
  let cv := gapIndex w v c + 1
  apply strong_of_relabel (Equiv.addRight cu) (cutPosition c)
    (Equiv.addRight cu).surjective _ _ h
  · intro t
    exact gapIndex_cutWord hu c t
  · intro t
    change (alignedGraph w u v (r' + cv - cu)).tail (cutPosition c t) =
      (alignedGraph w (cutWord c u) (cutWord c v) r').tail t + cu
    rw [alignedGraph_tail, alignedGraph_tail, gapIndex_cutWord hv]
    change (gapIndex w (cutWord c v) t + cv) - (r' + cv - cu) = _
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    calc
      _ = (cv + -cv) + (gapIndex w (cutWord c v) t + -r' + cu) := by ac_rfl
      _ = _ := by simp

theorem gapZeros_cutWord [NeZero n] [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (c : Fin n) (i : Fin w) :
    gapZeros w (cutWord c u) i = gapZeros w u (i + (gapIndex w u c + 1)) := by
  have h (t : Fin n) : cutPosition c t ∈
      (gapBlock w u (i + (gapIndex w u c + 1))).filter (fun a => u a = false) ↔
      t ∈ (gapBlock w (cutWord c u) i).filter (fun a => cutWord c u a = false) := by
    rw [mem_filter, mem_filter]
    have he : (cutPosition c t ∈ gapBlock w u (i + (gapIndex w u c + 1))) ↔
        t ∈ gapBlock w (cutWord c u) i := by
      simp only [gapBlock, mem_filter, mem_univ, true_and, gapIndex_cutWord hu,
        add_right_cancel_iff]
    rw [he]
    rfl
  unfold gapZeros
  apply card_bij (fun t _ => cutPosition c t)
  · exact fun t ht => (h t).mpr ht
  · exact fun _ _ _ _ he => (cutPosition c).injective he
  · intro e he
    obtain ⟨t, rfl⟩ := (cutPosition c).surjective e
    exact ⟨t, (h t).mp he, rfl⟩

private theorem minimum_height_exists [NeZero n] (u v : Fin n → Bool) :
    ∃ c, HeightMinimum u v c := by
  obtain ⟨c, _, hc⟩ := exists_min_image univ (height u v) univ_nonempty
  exact ⟨c, fun t => hc t (mem_univ t)⟩

private theorem cut_above [NeZero n] {u v : Fin n → Bool} (hw : weight u = weight v)
    {c : Fin n} (hc : HeightMinimum u v c) :
    ∀ t, prefixCount (cutWord c v) t ≤ prefixCount (cutWord c u) t := by
  intro t
  have ht := height_cutWord hw c t
  have hm := hc (cutPosition c t)
  unfold height at ht hm
  omega

private theorem cut_no_diagonal_common [NeZero n] {u v : Fin n → Bool}
    (hw : weight u = weight v) {c : Fin n} (hc : HeightMinimum u v c)
    (h : ∀ t, HeightMinimum u v t → u t = true → v t = true → False) :
    ∀ t, cutWord c u t = true → cutWord c v t = true →
        prefixCount (cutWord c u) t ≠ prefixCount (cutWord c v) t := by
  intro t hu hv he
  have ht := height_cutWord hw c t
  unfold height at ht
  have he' : height u v (cutPosition c t) = height u v c := by
    unfold height
    omega
  exact h (cutPosition c t) (fun a => he'.symm ▸ hc a) hu hv

/-- A minimum height free of common ones gives a strong offset with positive gap overlap. -/
theorem strong_offset_with_overlap [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w)
    (h : ∀ t, HeightMinimum u v t → u t = true → v t = true → False) :
    ∃ r : Fin w, (alignedGraph w u v r).StronglyConnected ∧
      ∃ i : Fin w, 0 < gapZeros w u i ∧ 0 < gapZeros w v (i + r) := by
  obtain ⟨c, hc⟩ := minimum_height_exists u v
  have hw := hu.trans hv.symm
  obtain ⟨hstrong, hU, hV⟩ := strong_zero_and_overlap_of_no_diagonal_common
    ((weight_cutWord c u).trans hu) ((weight_cutWord c v).trans hv)
    (cut_above hw hc) (cut_no_diagonal_common hw hc h)
  let cu := gapIndex w u c + 1
  let cv := gapIndex w v c + 1
  refine ⟨0 + cv - cu, strong_original_of_cut hu hv c 0 hstrong, -1 + cu, ?_, ?_⟩
  · exact (gapZeros_cutWord hu c (-1)) ▸ hU
  · have he : -1 + cu + (0 + cv - cu) = -1 + cv := by
      rw [zero_add, ← add_sub_assoc, add_assoc, add_comm cu cv, add_sub_assoc, add_sub_cancel_right]
    rw [he]
    exact (gapZeros_cutWord hv c (-1)) ▸ hV

private theorem prefixCount_zero_of_true [NeZero n] {u : Fin n → Bool}
    (h : u 0 = true) : prefixCount u 0 = 1 := by
  change ((Iic (0 : Fin n)).filter fun t => u t = true).card = 1
  have he : Iic (0 : Fin n) = {0} := by
    ext t
    simp only [mem_Iic, mem_singleton]
    exact ⟨fun ht => Fin.ext (Nat.eq_zero_of_le_zero ht), fun ht => ht.le⟩
  rw [he]
  have hf : ({0} : Finset (Fin n)).filter (fun t => u t = true) = {0} :=
    filter_true_of_mem (fun t ht => (mem_singleton.mp ht).symm ▸ h)
  rw [hf, card_singleton]

/-- Kawabe Lemma 4.1 for every positive common weight. -/
theorem exists_strong_offset [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) :
    ∃ r : Fin w, (alignedGraph w u v r).StronglyConnected := by
  have hwle : w ≤ n := hu ▸ (card_le_univ (ones u)).trans_eq (Fintype.card_fin _)
  have : NeZero n := ⟨by have := NeZero.pos w; omega⟩
  have hw := hu.trans hv.symm
  by_cases h : ∃ b, HeightMinimum u v b ∧ u b = true ∧ v b = true
  · obtain ⟨b, hb, hub, hvb⟩ := h
    let c := b - 1
    have hc0 : cutPosition c 0 = b := by
      change 0 + ((b - 1) + 1) = b
      simp
    have hu0 : cutWord c u 0 = true := by
      change u (cutPosition c 0) = _
      rw [hc0, hub]
    have hv0 : cutWord c v 0 = true := by
      change v (cutPosition c 0) = _
      rw [hc0, hvb]
    have hc : HeightMinimum u v c := by
      have he := height_cutWord hw c 0
      rw [hc0] at he
      unfold height at he
      rw [prefixCount_zero_of_true hu0, prefixCount_zero_of_true hv0] at he
      intro t
      have ht := hb t
      unfold height at ht ⊢
      omega
    have hpositive (t : Fin n) : 0 < prefixCount (cutWord c v) t := by
      change 0 < ((Iic t).filter fun a => cutWord c v a = true).card
      exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_Iic.mpr (Fin.zero_le _), hv0⟩⟩
    have hstrong := strong_one_of_first_common
      ((weight_cutWord c u).trans hu) ((weight_cutWord c v).trans hv)
      (cut_above hw hc) hpositive
    exact ⟨_, strong_original_of_cut hu hv c 1 hstrong⟩
  · obtain ⟨r, hr, _⟩ := strong_offset_with_overlap hu hv (fun t ht hU hV => h ⟨t, ht, hU, hV⟩)
    exact ⟨r, hr⟩

/-- Source routing bound at any strongly connected offset, with the overlap kept explicit. -/
theorem zeroCyclicCost_le_at_strong_offset [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (r : Fin w)
    (hG : (alignedGraph w u v r).StronglyConnected) :
    zeroCyclicCost u v ≤
      (((n - w - ∑ i, min (gapZeros w u i) (gapZeros w v (i + r))) * (w - 1) : ℕ) :
        WithTop ℕ) := by
  let G := alignedGraph w u v r
  obtain ⟨f, hf, hcost⟩ := G.exists_optimal_of_sum_zero hG 0 _ (alignedDemand_sum hu hv r)
  have hn : 0 ≤ cost f := sum_nonneg (fun t _ => hf.1.1 t)
  have hcf := Int.toNat_of_nonneg hn
  have hc : (cost f).toNat ≤
      (n - w - ∑ i, min (gapZeros w u i) (gapZeros w v (i + r))) * (w - 1) := by
    have he : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by
      have := NeZero.pos w
      omega
    rw [positiveDemand_aligned hv, Fintype.card_fin, ← he, ← Nat.cast_mul, ← hcf] at hcost
    exact_mod_cast hcost
  obtain ⟨x, hx, hxCost⟩ :=
    (attainableCost_iff_integral_flow hu hv (cost f).toNat).mpr ⟨r, f, hf.1, hcf.symm⟩
  exact (minimumCost_le ⟨x, hx, hxCost⟩).trans (by exact_mod_cast hc)

/-- For every positive common weight, the source minimum is finite and satisfies
Kawabe's general `(n-w)(w-1)` routing bound. -/
theorem zeroCyclicCost_le_product [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) :
    zeroCyclicCost u v ≤ (((n - w) * (w - 1) : ℕ) : WithTop ℕ) := by
  obtain ⟨r, hG⟩ := exists_strong_offset hu hv
  exact (zeroCyclicCost_le_at_strong_offset hu hv r hG).trans
    (by exact_mod_cast Nat.mul_le_mul_right (w - 1) (Nat.sub_le _ _))

/-- If the minimum height has no common one, overlap saves one unit of demand. -/
theorem zeroCyclicCost_le_no_common_at_min [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w)
    (h : ∀ t, HeightMinimum u v t → u t = true → v t = true → False) :
    zeroCyclicCost u v ≤ (((n - w - 1) * (w - 1) : ℕ) : WithTop ℕ) := by
  obtain ⟨r, hG, i, hiu, hiv⟩ := strong_offset_with_overlap hu hv h
  have hm := single_le_sum (f := fun j => min (gapZeros w u j) (gapZeros w v (j + r)))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  have hp : 1 ≤ ∑ j, min (gapZeros w u j) (gapZeros w v (j + r)) :=
    (le_min hiu hiv).trans hm
  exact (zeroCyclicCost_le_at_strong_offset hu hv r hG).trans
    (by exact_mod_cast Nat.mul_le_mul_right (w - 1) (Nat.sub_le_sub_left hp _))

/-- If either extremum is free of common ones, orient the pair to obtain the overlap bound. -/
theorem zeroCyclicCost_le_no_common_at_extremum [NeZero n] [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w)
    (h : (∀ t, HeightMinimum u v t → u t = true → v t = true → False) ∨
      (∀ t, (∀ a, height u v a ≤ height u v t) → u t = true → v t = true → False)) :
    zeroCyclicCost u v ≤ (((n - w - 1) * (w - 1) : ℕ) : WithTop ℕ) := by
  rcases h with h | h
  · exact zeroCyclicCost_le_no_common_at_min hu hv h
  · rw [zeroCyclicCost_comm u v]
    apply zeroCyclicCost_le_no_common_at_min hv hu
    intro t ht hv' hu'
    apply h t _ hu' hv'
    intro a
    have he := ht a
    unfold height at he ⊢
    omega

theorem zeroCyclicCost_of_weight_one {u v : Fin n → Bool}
    (hu : weight u = 1) (hv : weight v = 1) : zeroCyclicCost u v = 0 :=
  le_antisymm (by simpa using zeroCyclicCost_le_product hu hv) zero_le

/-- Every equal-weight source pair has a minimizing simultaneous insertion. -/
theorem exists_minimum_insertion {u v : Fin n → Bool}
    (h : weight u = weight v) :
    ∃ x, Equalizes u v x ∧ zeroCyclicCost u v = (insertionCost x : WithTop ℕ) := by
  have hfinite : zeroCyclicCost u v < ⊤ := by
    by_cases hz : weight u = 0
    · rw [zeroCyclicCost_of_weight_zero hz (h.symm.trans hz)]
      exact WithTop.coe_lt_top (a := 0)
    · have : NeZero (weight u) := ⟨hz⟩
      exact lt_of_le_of_lt (zeroCyclicCost_le_product rfl h.symm) (WithTop.coe_lt_top _)
  obtain ⟨c, ⟨x, hx, he⟩, hc⟩ := minimumCost_exists_le hfinite
  exact ⟨x, hx, he.symm ▸ hc⟩

end Kawabe.CyclicGapOrder
