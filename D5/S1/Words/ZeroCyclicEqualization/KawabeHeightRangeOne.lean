/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeHeightRangeOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gap and edge counts for words whose height range is one. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeStrongOffset

set_option autoImplicit false

open Finset IntegralResidual
open D5.S1.Words.AssociatedMersenne.CircularWords
  (cycAdd cycAdd_val cycAdd_assoc cycAdd_zero cycAdd_offset offset)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ} {u v : Fin n → Bool}

/-- The original positions where only the first word has a one. -/
def onlyOnes (u v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun t => u t = true ∧ v t = false

@[simp] theorem mem_onlyOnes {t : Fin n} :
    t ∈ onlyOnes u v ↔ u t = true ∧ v t = false := by
  simp [onlyOnes]

private theorem cycAdd_one [NeZero n] (t : Fin n) : cycAdd t 1 = t + 1 := by
  apply Fin.ext
  simp only [cycAdd_val, Fin.val_add, Fin.val_one']
  exact (Nat.add_mod_mod _ _ _).symm

private theorem rightArc_prev [NeZero n] (t : Fin n) : rightArc (t - 1) t = {t} := by
  by_cases ht : t = 0
  · subst t
    have hval : ((0 : Fin n) - 1).val = n - 1 := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ k => simp [zero_sub, Fin.coe_neg_one]
    rw [rightArc, ite_eq_right (not_lt_of_ge (Fin.zero_le _))]
    ext z
    simp only [mem_union, mem_Ioi, mem_Iic, mem_singleton, ← Fin.val_fin_lt,
      ← Fin.val_fin_le, hval, Fin.val_zero, ← Fin.val_inj]
    have hz := z.isLt
    omega
  · have hval := Fin.val_sub_one_of_ne_zero ht
    have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
    have hlt : t - 1 < t := by
      change (t - 1).val < t.val
      omega
    rw [rightArc, ite_eq_left hlt]
    ext z
    simp only [mem_Ioc, mem_singleton, ← Fin.val_fin_lt, ← Fin.val_fin_le, hval, ← Fin.val_inj]
    omega

private theorem arcCount_prev [NeZero n] (u : Fin n → Bool) (t : Fin n) :
    arcCount u (t - 1) t = if u t = true then 1 else 0 := by
  rw [arcCount, rightArc_prev]
  rw [filter_singleton]
  split <;> simp

private theorem height_sub_height_eq_arc {a b : Fin n} (hw : weight u = weight v) :
    height u v b - height u v a = (arcCount u a b : ℤ) - arcCount v a b := by
  rcases lt_or_ge a b with hab | hba
  · have hU := arcCount_of_lt u hab
    have hV := arcCount_of_lt v hab
    unfold height
    omega
  · have hU := arcCount_of_le u hba
    have hV := arcCount_of_le v hba
    unfold height
    omega

private theorem height_onlyOnes_step [NeZero n] (hw : weight u = weight v)
    {t : Fin n} (ht : t ∈ onlyOnes u v) :
    height u v t = height u v (t - 1) + 1 := by
  obtain ⟨hu, hv⟩ := mem_onlyOnes.mp ht
  have h := height_sub_height_eq_arc (a := t - 1) (b := t) hw
  rw [arcCount_prev, arcCount_prev] at h
  simp [hu, hv] at h
  omega

theorem onlyOnes_nonempty_of_ne (hw : weight u = weight v) (hne : u ≠ v) :
    (onlyOnes u v).Nonempty := by
  by_contra h
  have hsub : ones u ⊆ ones v := by
    intro t ht
    have hu : u t = true := by simpa [ones] using ht
    cases hv : v t with
    | true => simp [ones, hv]
    | false => exact (h ⟨t, mem_onlyOnes.mpr ⟨hu, hv⟩⟩).elim
  have he : ones u = ones v := eq_of_subset_of_card_le hsub (by
    change weight v ≤ weight u
    omega)
  apply hne
  funext t
  have hm : t ∈ ones u ↔ t ∈ ones v := by rw [he]
  simp only [ones, mem_filter, mem_univ, true_and] at hm
  cases hu : u t <;> cases hv : v t <;> simp_all

theorem height_extrema_gap_pos [NeZero n] (hw : weight u = weight v) (hne : u ≠ v)
    {a z : Fin n} (ha : HeightMinimum u v a) (hz : ∀ t, height u v t ≤ height u v z) :
    0 < height u v z - height u v a := by
  obtain ⟨t, ht⟩ := onlyOnes_nonempty_of_ne hw hne
  have hstep := height_onlyOnes_step hw ht
  have hlo := ha (t - 1)
  have hhi := hz t
  omega

private theorem arcCount_le_weight (u : Fin n → Bool) (a b : Fin n) :
    arcCount u a b ≤ weight u := by
  unfold arcCount weight
  exact card_le_card (by intro t ht; simp [(mem_filter.mp ht).2])

private theorem arcCount_eq_zero_or_weight [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {a b : Fin n} (he : gapIndex w u a = gapIndex w u b) :
    arcCount u a b = 0 ∨ arcCount u a b = w := by
  have h := (gapIndex_advance hu a b).symm.trans he.symm
  have hmod := congrArg Fin.val h
  simp only [cycAdd_val] at hmod
  have hdiv : w ∣ arcCount u a b := by
    apply Nat.dvd_of_mod_eq_zero
    have hlt := (gapIndex w u a).isLt
    have hsum : (gapIndex w u a).val + arcCount u a b =
        (gapIndex w u a).val + w * (((gapIndex w u a).val + arcCount u a b) / w) := by
      have heq := Nat.mod_add_div ((gapIndex w u a).val + arcCount u a b) w
      rw [hmod] at heq
      exact heq.symm
    have hcancel := Nat.add_left_cancel hsum
    rw [hcancel, Nat.mul_mod_right]
  have hle : arcCount u a b ≤ w := (arcCount_le_weight u a b).trans_eq hu
  rcases Nat.eq_zero_or_pos (arcCount u a b) with hz | hp
  · exact Or.inl hz
  · exact Or.inr (Nat.le_antisymm hle (Nat.le_of_dvd hp hdiv))

private theorem arcCount_zero_one_direction [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {a b : Fin n} (hne : a ≠ b)
    (he : gapIndex w u a = gapIndex w u b) :
    arcCount u a b = 0 ∨ arcCount u b a = 0 := by
  rcases arcCount_eq_zero_or_weight hu he with hz | hf
  · exact Or.inl hz
  · right
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h₁ := arcCount_of_lt u hab
      have h₂ := arcCount_of_le u hab.le
      omega
    · have h₁ := arcCount_of_le u hba.le
      have h₂ := arcCount_of_lt u hba
      omega

private theorem arcCount_pos_at_end {u : Fin n → Bool} {a b : Fin n} (hb : u b = true) :
    0 < arcCount u a b := by
  unfold arcCount
  apply card_pos.mpr
  refine ⟨b, mem_filter.mpr ⟨?_, hb⟩⟩
  by_cases h : a < b <;> simp [rightArc, h]

/-- In height range at most one, a gap of the second word contains at most
one one belonging only to the first word. -/
theorem onlyOnes_gap_inj [NeZero n] [NeZero w] (hu : weight u = w) (hv : weight v = w)
    (hrange : ∀ a b, height u v b - height u v a ≤ 1) :
    Set.InjOn (gapIndex w v) (onlyOnes u v) := by
  intro a ha b hb he
  change a ∈ onlyOnes u v at ha
  change b ∈ onlyOnes u v at hb
  by_contra hne
  have hwa := height_onlyOnes_step (hu.trans hv.symm) ha
  have hwb := height_onlyOnes_step (hu.trans hv.symm) hb
  have heH : height u v a = height u v b := by
    have h₁ := hrange (a - 1) b
    have h₂ := hrange (b - 1) a
    omega
  rcases arcCount_zero_one_direction hv hne he with hz | hz
  · have h := height_sub_height_eq_arc (a := a) (b := b) (hu.trans hv.symm)
    have hp := arcCount_pos_at_end (a := a) (mem_onlyOnes.mp hb).1
    omega
  · have h := height_sub_height_eq_arc (a := b) (b := a) (hu.trans hv.symm)
    have hp := arcCount_pos_at_end (a := b) (mem_onlyOnes.mp ha).1
    omega

private theorem tail_prev_of_zero [NeZero n] [NeZero w] (hv : weight v = w)
    (r : Fin w) {t : Fin n} (ht : v t = false) :
    (alignedGraph w u v r).tail t = (alignedGraph w u v r).tail (t - 1) := by
  have h := gapIndex_advance hv (t - 1) t
  rw [arcCount_prev, ite_eq_right (by simp [ht]), cycAdd_zero] at h
  simp [alignedGraph_tail, h]

private theorem head_prev_of_zero [NeZero n] [NeZero w] (hu : weight u = w)
    (r : Fin w) {t : Fin n} (ht : u t = false) :
    (alignedGraph w u v r).head t = (alignedGraph w u v r).head (t - 1) := by
  change gapIndex w u t = gapIndex w u (t - 1)
  rw [gapIndex_advance hu (t - 1) t, arcCount_prev, ite_eq_right (by simp [ht]), cycAdd_zero]

private theorem tail_ne_prev_of_one [NeZero n] [NeZero w] (hw : 2 ≤ w)
    (hv : weight v = w) (r : Fin w) {t : Fin n} (ht : v t = true) :
    (alignedGraph w u v r).tail t ≠ (alignedGraph w u v r).tail (t - 1) := by
  simp only [alignedGraph_tail]
  have h := gapIndex_advance hv (t - 1) t
  rw [arcCount_prev, ite_eq_left ht, cycAdd_one] at h
  rw [h]
  intro he
  have hg : gapIndex w v (t - 1) + 1 = gapIndex w v (t - 1) := sub_left_injective he
  have hzero : (1 : Fin w) = 0 := add_left_cancel (hg.trans (add_zero _).symm)
  have he' := congrArg Fin.val hzero
  simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < w by omega)] at he'
  omega

private theorem head_ne_prev_of_one [NeZero n] [NeZero w] (hw : 2 ≤ w)
    (hu : weight u = w) (r : Fin w) {t : Fin n} (ht : u t = true) :
    (alignedGraph w u v r).head t ≠ (alignedGraph w u v r).head (t - 1) := by
  change gapIndex w u t ≠ gapIndex w u (t - 1)
  have h := gapIndex_advance hu (t - 1) t
  rw [arcCount_prev, ite_eq_left ht, cycAdd_one] at h
  rw [h]
  intro he
  have hzero : (1 : Fin w) = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have he' := congrArg Fin.val hzero
  simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < w by omega)] at he'
  omega

/-- The graph of ordered endpoint pairs can discard repeated labels. -/
def endpointPairs {V E : Type*} [DecidableEq V] [Fintype E] (G : Graph V E) :
    Finset (V × V) :=
  univ.image fun t => (G.tail t, G.head t)

/-- The ordered pair of a common-zero label is already represented by the
preceding label, so the image is covered by the union of one positions. -/
theorem endpointPairs_card_le [NeZero n] [NeZero w]
    (hu : weight u = w) (hv : weight v = w) (r : Fin w) :
    (endpointPairs (alignedGraph w u v r)).card ≤ w + (onlyOnes v u).card := by
  let G := alignedGraph w u v r
  let pair (t : Fin n) := (G.tail t, G.head t)
  let events := ones u ∪ onlyOnes v u
  have hevent (t : Fin n) : t ∈ events ↔ u t = true ∨ v t = true := by
    cases hu' : u t <;> cases hv' : v t <;> simp [events, ones, hu', hv']
  let a := oneAt hu 0
  have ha : a ∈ events := (hevent a).mpr (Or.inl (oneAt_bit hu 0))
  have hcover (j : ℕ) : pair (cycAdd a j) ∈ events.image pair := by
    induction j with
    | zero => simpa [cycAdd_zero] using (mem_image_of_mem pair ha)
    | succ j ih =>
      let t := cycAdd a (j + 1)
      by_cases ht : t ∈ events
      · exact mem_image_of_mem pair ht
      · have hu' : u t = false := Bool.eq_false_iff.mpr (fun h => ht ((hevent t).mpr (Or.inl h)))
        have hv' : v t = false := Bool.eq_false_iff.mpr (fun h => ht ((hevent t).mpr (Or.inr h)))
        have hprev : t - 1 = cycAdd a j := by
          dsimp [t]
          rw [show j + 1 = j + (1 : ℕ) by rfl, ← cycAdd_assoc, cycAdd_one, add_sub_cancel_right]
        have hpair : pair t = pair (t - 1) := Prod.ext
          (tail_prev_of_zero (u := u) hv r hv') (head_prev_of_zero (v := v) hu r hu')
        rw [hprev] at hpair
        exact hpair ▸ ih
  have hsub : endpointPairs G ⊆ events.image pair := by
    intro e he
    obtain ⟨t, _, rfl⟩ := mem_image.mp he
    simpa only [cycAdd_offset] using hcover (offset a t)
  calc
    (endpointPairs G).card ≤ (events.image pair).card := card_le_card hsub
    _ ≤ events.card := card_image_le
    _ ≤ (ones u).card + (onlyOnes v u).card := card_union_le _ _
    _ = w + (onlyOnes v u).card := congrArg (· + (onlyOnes v u).card) hu

private theorem card_pairs_off_path {V E : Type*} [DecidableEq V] [Fintype E]
    (G : Graph V E) {k : ℕ} (order : Fin (k + 1) ≃ V) (labels : Fin k → E)
    {s b : V} (hs : order 0 = s) (hb : order (Fin.last k) = b)
    (hpath : ∀ i, G.tail (labels i) = order i.castSucc ∧ G.head (labels i) = order i.succ)
    (hclose : ∀ t, G.tail t = b → G.head t ≠ s)
    {a a' z z' : E} (ha : G.tail a = b) (ha' : G.tail a' = b)
    (hz : G.head z = s) (hz' : G.head z' = s)
    (haa' : G.head a ≠ G.head a') (hzz' : G.tail z ≠ G.tail z') :
    k + 4 ≤ (endpointPairs G).card := by
  let pair (t : E) := (G.tail t, G.head t)
  let path := univ.image (pair ∘ labels)
  let outgoing : Finset (V × V) := {pair a, pair a'}
  let incoming : Finset (V × V) := {pair z, pair z'}
  have htail (i : Fin k) : (pair (labels i)).1 ≠ b := by
    rw [show (pair (labels i)).1 = _ from (hpath i).1, ← hb]
    intro h
    have he := congrArg Fin.val (order.injective h)
    exact i.isLt.ne (by simpa using he)
  have hhead (i : Fin k) : (pair (labels i)).2 ≠ s := by
    rw [show (pair (labels i)).2 = _ from (hpath i).2, ← hs]
    intro h
    have he := congrArg Fin.val (order.injective h)
    simp at he
  have hout (q : V × V) (hq : q ∈ outgoing) : q.1 = b ∧ q.2 ≠ s := by
    simp only [outgoing, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨ha, hclose a ha⟩
    · exact ⟨ha', hclose a' ha'⟩
  have hin (q : V × V) (hq : q ∈ incoming) : q.2 = s := by
    simp only [incoming, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hz
    · exact hz'
  have hdisjoint : Disjoint outgoing incoming :=
    disjoint_left.mpr fun q hq hq' => (hout q hq).2 (hin q hq')
  have hpath_disjoint : Disjoint path (outgoing ∪ incoming) := by
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    rcases mem_union.mp hq' with ho | hi
    · exact htail i (hout _ ho).1
    · exact hhead i (hin _ hi)
  have hcpath : path.card = k := by
    have hinj : Function.Injective (pair ∘ labels) := by
      intro i j h
      have hf := congrArg Prod.fst h
      change G.tail (labels i) = G.tail (labels j) at hf
      rw [(hpath i).1, (hpath j).1] at hf
      exact Fin.castSucc_injective _ (order.injective hf)
    simp [path, card_image_of_injective _ hinj]
  have hcout : outgoing.card = 2 := by
    have hne : pair a ≠ pair a' := fun h => haa' (congrArg Prod.snd h)
    simp [outgoing, card_insert_of_notMem, hne]
  have hcin : incoming.card = 2 := by
    have hne : pair z ≠ pair z' := fun h => hzz' (congrArg Prod.fst h)
    simp [incoming, card_insert_of_notMem, hne]
  have hcard : (path ∪ (outgoing ∪ incoming)).card = k + 4 := by
    rw [card_union_of_disjoint hpath_disjoint, card_union_of_disjoint hdisjoint, hcpath, hcout, hcin]
  rw [← hcard]
  apply card_le_card
  have hmem (t : E) : pair t ∈ endpointPairs G := mem_image_of_mem pair (mem_univ t)
  intro q hq
  rcases mem_union.mp hq with hp | hrest
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hmem (labels i)
  · rcases mem_union.mp hrest with ho | hi
    · simp only [outgoing, mem_insert, mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact hmem a
      · exact hmem a'
    · simp only [incoming, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hmem z
      · exact hmem z'

/-- When the reversed mismatch class has size one, a Hamiltonian path without a
closing edge precludes simultaneous extremal endpoints on opposite mismatches. -/
theorem one_mismatch_not_both_extreme [NeZero n] {j : ℕ} (hj : 1 ≤ j)
    (hu : weight u = j + 1) (hv : weight v = j + 1) (r : Fin (j + 1))
    {s b : Fin (j + 1)} {φ : Fin (j + 1) → ℤ}
    (hG : (alignedGraph (j + 1) u v r).StronglyConnected)
    (hφ : (alignedGraph (j + 1) u v r).UnitPotential φ)
    (hrange : φ b - φ s = (j : ℤ))
    (hclose : ∀ t, (alignedGraph (j + 1) u v r).tail t = b →
      (alignedGraph (j + 1) u v r).head t ≠ s)
    (hk : (onlyOnes v u).card = 1)
    {a z : Fin n} (ha : a ∈ onlyOnes u v) (hz : z ∈ onlyOnes v u) :
    ¬ ((alignedGraph (j + 1) u v r).tail a = b ∧
      (alignedGraph (j + 1) u v r).head z = s) := by
  let G := alignedGraph (j + 1) u v r
  rintro ⟨hat, hzh⟩
  obtain ⟨order, labels, hs, hb, hedges, _⟩ :=
    G.extremal_hamiltonian_order hG hφ (by simp) hrange
  rw [mem_onlyOnes] at ha hz
  have hat' : G.tail (a - 1) = b := (tail_prev_of_zero (u := u) hv r ha.2).symm.trans hat
  have hzh' : G.head (z - 1) = s := (head_prev_of_zero (v := v) hu r hz.2).symm.trans hzh
  have hlo := card_pairs_off_path G order labels hs hb hedges hclose hat hat' hzh hzh'
    (head_ne_prev_of_one (v := v) (by omega) hu r ha.1)
    (tail_ne_prev_of_one (u := u) (by omega) hv r hz.1)
  have hhi := endpointPairs_card_le hu hv r
  rw [hk] at hhi
  change j + 4 ≤ (endpointPairs G).card at hlo
  change (endpointPairs G).card ≤ j + 1 + 1 at hhi
  omega

end Kawabe.CyclicGapOrder
