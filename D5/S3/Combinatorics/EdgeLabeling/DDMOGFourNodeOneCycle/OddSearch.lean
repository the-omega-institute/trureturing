/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle.oneCycle_fourNode_length_ge_fifteen; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate13.check13_5
   digest: Completeness of the balanced-cover and cycle-trace search. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Checker

/-! Completeness of the balanced-partition search for cyclic labelings. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped List
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private theorem mem_offsets {L x : ℕ} : x ∈ offsets L ↔ 1 ≤ x ∧ x ≤ L := by
  simp only [offsets, List.mem_range'_1]
  omega

private theorem mem_splits {n L a : ℕ} {later rest p : List ℕ}
    (hr : rest <+ later) (hp : p <+ rest) (hlo : 2 ≤ rest.length)
    (hhi : rest.length + 1 ≤ L - 9)
    (hbal : shiftedSum n (a :: p) = shiftedSum n (rest.filter fun x => !p.contains x)) :
    (⟨a :: p, rest.filter fun x => !p.contains x⟩ : Split) ∈ splits n (L - 9) a later := by
  refine List.mem_flatMap.mpr ⟨rest.length, ?_, List.mem_flatMap.mpr ⟨rest, ?_, ?_⟩⟩
  · rw [List.mem_range'_1]
    omega
  · exact List.mem_sublistsLen.mpr ⟨hr, rfl⟩
  · rw [splitsOfRest_eq]
    exact List.mem_filterMap.mpr ⟨p, List.mem_sublists.mpr hp, by simp [hbal]⟩

private theorem splitTable_at {L a : ℕ} (ha : a ∈ offsets L) (n : ℕ) :
    ((splitTable n L)[a - 1]?).getD [] = splits n (L - 9) a ((offsets L).drop a) := by
  have bounds := mem_offsets.mp ha
  have hlt : a - 1 < L := by omega
  have he : (offsets L)[a - 1]? = some a := by
    rw [offsets, List.getElem?_range' hlt]
    congr 1
    omega
  simp [splitTable, he]

private theorem after_anchor {L a : ℕ} {later : List ℕ}
    (h : a :: later <+ offsets L) : later <+ (offsets L).drop a := by
  have ha : a ∈ offsets L := h.subset (by simp)
  have bounds := mem_offsets.mp ha
  have hr : offsets L = List.range' 1 (a - 1) ++ a :: List.range' (a + 1) (L - a) := by
    have h₁ : 1 + (a - 1) = a := by omega
    have h₂ : (a - 1) + (L - a + 1) = L := by omega
    calc
      offsets L = List.range' 1 ((a - 1) + (L - a + 1)) := by simp [offsets, h₂]
      _ = _ := by
        rw [← List.range'_append_1, h₁]
        rfl
  have dropEq : (offsets L).drop a = List.range' (a + 1) (L - a) := by
    rw [hr, List.drop_append, List.length_range']
    have : a - (a - 1) = 1 := by omega
    simp [this]
  rw [hr] at h
  have hordered : (a :: later).Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s := 1) (n := L)).sublist (show a :: later <+ offsets L by rwa [hr])
  have notInPrefix (x : ℕ) (hx : x ∈ a :: later) : x ∉ List.range' 1 (a - 1) := by
    have hg : a ≤ x := by
      rcases List.mem_cons.mp hx with rfl | hxl
      · omega
      · have := (List.pairwise_cons.mp hordered).1 x hxl
        omega
    rw [List.mem_range'_1]
    omega
  rw [dropEq]
  exact (List.cons_sublist_cons).mp (List.Sublist.of_sublist_append_right notInPrefix h)

private theorem shiftedSum_eq (n : ℕ) {xs : List ℕ} (hn : xs.Nodup) :
    shiftedSum n xs = ∑ x ∈ xs.toFinset, (n + x) := by
  induction xs with
  | nil => simp [shiftedSum]
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    rw [List.toFinset_cons, sum_insert (by simpa using h.1), ← ih h.2]
    simp [shiftedSum, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def remainingOffsets (L : ℕ) (w : ℕ → ℤ) (ks : Finset ℕ) : List ℕ :=
  (offsets L).filter fun x => decide ((w x).natAbs ∈ ks)

private def splitMatches (L : ℕ) (w : ℕ → ℤ) (t : Split × ℤ) : Prop :=
  ∀ x ∈ offsets L, (x ∈ t.1.plus ↔ w x = t.2) ∧ (x ∈ t.1.minus ↔ w x = -t.2)

private def offsetSet (L : ℕ) : Finset ℕ := (offsets L).toFinset

private def offsetMagnitudes (L : ℕ) (w : ℕ → ℤ) : Finset ℕ :=
  (offsetSet L).image fun x => (w x).natAbs

private def offsetGroup (L : ℕ) (w : ℕ → ℤ) (k : ℕ) : Finset ℕ :=
  (offsetSet L).filter fun x => (w x).natAbs = k

private theorem shift_match {L n : ℕ} {w : ℕ → ℤ} {s : Split} {z : ℤ}
    (m : splitMatches L w (s, z))
    (hp : s.plus <+ offsets L) (hq : s.minus <+ offsets L)
    (balance : ∀ k : ℕ,
      (∑ x ∈ (offsetSet L).filter (fun x => w x = (k : ℤ)), (n + x)) =
        ∑ x ∈ (offsetSet L).filter (fun x => w x = -(k : ℤ)), (n + x)) :
    shiftedSum n s.plus = shiftedSum n s.minus := by
  have nodup : (offsets L).Nodup := List.nodup_range'
  rw [shiftedSum_eq n (nodup.sublist hp), shiftedSum_eq n (nodup.sublist hq)]
  have h (xs : List ℕ) (hx : xs <+ offsets L) (q : ℤ)
      (hm : ∀ x ∈ offsets L, x ∈ xs ↔ w x = q) :
      xs.toFinset = (offsetSet L).filter (fun x => w x = q) := by
    ext x
    simp only [offsetSet, List.mem_toFinset, mem_filter]
    exact ⟨fun hf => ⟨hx.subset hf, (hm x (hx.subset hf)).mp hf⟩,
      fun hf => (hm x hf.1).mpr hf.2⟩
  rw [h _ hp _ (fun x hx => (m x hx).1), h _ hq _ (fun x hx => (m x hx).2)]
  rcases Int.natAbs_eq_iff.mp (show z.natAbs = z.natAbs from rfl) with e | e
  · rw [e]
    exact balance z.natAbs
  · rw [e, neg_neg]
    exact (balance z.natAbs).symm

private theorem recover_split {n L a : ℕ} {w : ℕ → ℤ} {ks : Finset ℕ} {later : List ℕ}
    (h : remainingOffsets L w ks = a :: later)
    (ha₀ : 0 < (w a).natAbs)
    (size : 3 ≤ (offsetGroup L w (w a).natAbs).card ∧
      (offsetGroup L w (w a).natAbs).card ≤ L - 9)
    (balance : ∀ k : ℕ,
      (∑ x ∈ (offsetSet L).filter (fun x => w x = (k : ℤ)), (n + x)) =
        ∑ x ∈ (offsetSet L).filter (fun x => w x = -(k : ℤ)), (n + x)) :
    ∃ s ∈ ((splitTable n L)[a - 1]?).getD [],
      s.points ⊆ a :: later ∧ splitMatches L w (s, w a) ∧
      later.filter (fun x => !s.points.contains x) =
        remainingOffsets L w (ks.erase (w a).natAbs) ∧
      s.imbalance * w a = ∑ x ∈ offsetGroup L w (w a).natAbs, w x := by
  let z := w a
  let rest := later.filter (fun x => (w x).natAbs == z.natAbs)
  let p := rest.filter (fun x => w x == z)
  let q := rest.filter (fun x => !p.contains x)
  let s : Split := ⟨a :: p, q⟩
  have hn : (offsets L).Nodup := List.nodup_range'
  have hsub : a :: later <+ offsets L := h ▸ List.filter_sublist
  have hl : later <+ offsets L := (List.sublist_cons_self _ _).trans hsub
  have hr : rest <+ later := List.filter_sublist
  have hp : p <+ rest := List.filter_sublist
  have hq : q <+ rest := List.filter_sublist
  have ha : a ∈ offsets L := hsub.subset (by simp)
  have hks : z.natAbs ∈ ks := by
    have ha' : a ∈ remainingOffsets L w ks := by rw [h]; simp
    simpa [remainingOffsets, z] using (List.mem_filter.mp ha').2
  have hrest (x : ℕ) (hx : x ∈ offsets L) :
      x ∈ a :: rest ↔ (w x).natAbs = z.natAbs := by
    have hu : x ∈ a :: later ↔ (w x).natAbs ∈ ks := by
      rw [← h]
      simp [remainingOffsets, hx]
    constructor
    · intro hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · rfl
      · simpa [rest] using (List.mem_filter.mp hx').2
    · intro he
      rcases List.mem_cons.mp (hu.mpr (he ▸ hks)) with rfl | hx'
      · simp
      · simp [rest, hx', he]
  have hmatch : splitMatches L w (s, z) := by
    intro x hx
    have hsign : (w x).natAbs = z.natAbs ↔ w x = z ∨ w x = -z :=
      Int.natAbs_eq_natAbs_iff
    have hne : z ≠ -z := by
      have hz : z ≠ 0 := by
        intro e
        change 0 < z.natAbs at ha₀
        simp [e] at ha₀
      omega
    by_cases hxa : x = a
    · subst x
      have han : a ∉ later := (List.nodup_cons.mp (hn.sublist hsub)).1
      change (a ∈ a :: p ↔ w a = z) ∧ (a ∈ q ↔ w a = -z)
      simpa [q, rest, han, show w a = z from rfl] using hne
    · have hrc := hrest x hx
      simp only [List.mem_cons, hxa, false_or] at hrc
      change (x ∈ a :: p ↔ w x = z) ∧ (x ∈ q ↔ w x = -z)
      rw [List.mem_cons, or_iff_right hxa]
      simp only [p, q, List.mem_filter, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, hrc, hsign]
      constructor
      · tauto
      · constructor
        · rintro ⟨hsgn, hneg⟩
          rcases hsgn with hp | hq
          · exact (hneg ⟨Or.inl hp, hp⟩).elim
          · exact hq
        · intro hneg
          refine ⟨Or.inr hneg, ?_⟩
          rintro ⟨_, hp⟩
          exact hne (hp.symm.trans hneg)
  have pointsSub : s.points ⊆ a :: later := by
    intro x hx
    simp only [Split.points, s, List.mem_append, List.mem_cons] at hx
    rcases hx with (rfl | hx) | hx
    · simp
    · exact List.mem_cons_of_mem _ (hr.subset (hp.subset hx))
    · exact List.mem_cons_of_mem _ (hr.subset (hq.subset hx))
  have pointsIff (x : ℕ) (hx : x ∈ offsets L) :
      x ∈ s.points ↔ (w x).natAbs = z.natAbs := by
    rw [Split.points, List.mem_append, (hmatch x hx).1, (hmatch x hx).2]
    exact Int.natAbs_eq_natAbs_iff.symm
  have hp' : s.plus <+ offsets L := ((hp.trans hr).cons_cons a).trans hsub
  have hq' : s.minus <+ offsets L := (hq.trans hr).trans hl
  have hrCard : (offsetGroup L w z.natAbs).card = rest.length + 1 := by
    have he : (a :: rest).toFinset = offsetGroup L w z.natAbs := by
      ext x
      simp only [offsetGroup, offsetSet, List.mem_toFinset, mem_filter]
      exact ⟨fun hx => ⟨hsub.subset ((hr.cons_cons a).subset hx),
        (hrest x (hsub.subset ((hr.cons_cons a).subset hx))).mp hx⟩,
        fun hx => (hrest x hx.1).mpr hx.2⟩
    rw [← he, List.toFinset_card_of_nodup (hn.sublist ((hr.cons_cons a).trans hsub))]
    simp
  rw [hrCard] at size
  refine ⟨s, ?_, pointsSub, hmatch, ?_, ?_⟩
  · rw [splitTable_at ha]
    exact mem_splits (hr.trans (after_anchor hsub)) hp (by omega) size.2
      (shift_match hmatch hp' hq' balance)
  · have old (x : ℕ) (hx : x ∈ offsets L) : x ∈ a :: later ↔ (w x).natAbs ∈ ks := by
      rw [← h]
      simp [remainingOffsets, hx]
    have step (xs : List ℕ) (hs : xs <+ offsets L) :
        xs.filter (fun x => !s.points.contains x) =
          xs.filter (fun x => (w x).natAbs != z.natAbs) := by
      apply List.filter_congr
      intro x hx
      by_cases he : (w x).natAbs = z.natAbs <;> simp [pointsIff x (hs.subset hx), he]
    rw [step later hl]
    have old' : (a :: later).filter (fun x => (w x).natAbs != z.natAbs) =
        later.filter (fun x => (w x).natAbs != z.natAbs) := by simp [z]
    rw [← old', ← h, remainingOffsets, remainingOffsets, List.filter_filter]
    apply List.filter_congr
    intro x _
    change ((w x).natAbs != z.natAbs && decide ((w x).natAbs ∈ ks)) =
      decide ((w x).natAbs ∈ ks.erase z.natAbs)
    by_cases he : (w x).natAbs = z.natAbs <;> simp [mem_erase, he]
  · have hunion : s.plus.toFinset ∪ s.minus.toFinset = offsetGroup L w z.natAbs := by
      ext x
      simp only [mem_union, List.mem_toFinset, offsetGroup, offsetSet, mem_filter]
      rw [← List.mem_append]
      change x ∈ s.points ↔ _
      refine ⟨fun hx => ?_, fun hx => (pointsIff x hx.1).mpr hx.2⟩
      have hx' := hsub.subset (pointsSub hx)
      exact ⟨hx', (pointsIff x hx').mp hx⟩
    have hd : Disjoint s.plus.toFinset s.minus.toFinset := by
      rw [disjoint_left]
      intro x hxp hxq
      have hxp' := List.mem_toFinset.mp hxp
      have hx := hp'.subset hxp'
      have hpos := (hmatch x hx).1.mp hxp'
      have hneg := (hmatch x hx).2.mp (List.mem_toFinset.mp hxq)
      have hz : z ≠ 0 := by
        intro hz
        change 0 < z.natAbs at ha₀
        simp [hz] at ha₀
      omega
    rw [← hunion, sum_union hd]
    have hpos : ∑ x ∈ s.plus.toFinset, w x = ∑ _x ∈ s.plus.toFinset, z :=
      sum_congr rfl fun x hx =>
        (hmatch x (hp'.subset (List.mem_toFinset.mp hx))).1.mp (List.mem_toFinset.mp hx)
    have hneg : ∑ x ∈ s.minus.toFinset, w x = ∑ _x ∈ s.minus.toFinset, -z :=
      sum_congr rfl fun x hx =>
        (hmatch x (hq'.subset (List.mem_toFinset.mp hx))).2.mp (List.mem_toFinset.mp hx)
    rw [hpos, hneg, sum_const, sum_const,
      List.toFinset_card_of_nodup (hn.sublist hp'),
      List.toFinset_card_of_nodup (hn.sublist hq')]
    simp [Split.imbalance, sub_eq_add_neg, add_mul, z]

private def magnitudeOf (t : Split × ℤ) : ℕ := t.2.natAbs

private def sumImbalances (ts : List (Split × ℤ)) : ℤ :=
  (ts.map fun t => t.1.imbalance * t.2).sum

private theorem recover_cover (n L : ℕ) (w : ℕ → ℤ)
    (nonzero : ∀ x ∈ offsets L, 0 < (w x).natAbs)
    (sizes : ∀ k ∈ offsetMagnitudes L w, 3 ≤ (offsetGroup L w k).card ∧
      (offsetGroup L w k).card ≤ L - 9)
    (balance : ∀ k : ℕ,
      (∑ x ∈ (offsetSet L).filter (fun x => w x = (k : ℤ)), (n + x)) =
        ∑ x ∈ (offsetSet L).filter (fun x => w x = -(k : ℤ)), (n + x))
    (fuel : ℕ) (ks : Finset ℕ) (hk : ks.card = fuel) (hs : ks ⊆ offsetMagnitudes L w) :
    ∃ ts : List (Split × ℤ),
      ts.map Prod.fst ∈ covers (splitTable n L) fuel (remainingOffsets L w ks) ∧
      (ts.map magnitudeOf).toFinset = ks ∧ (ts.map magnitudeOf).Nodup ∧
      (∀ t ∈ ts, splitMatches L w t) ∧
      sumImbalances ts = ∑ k ∈ ks, ∑ x ∈ offsetGroup L w k, w x := by
  induction fuel generalizing ks with
  | zero =>
    obtain rfl := card_eq_zero.mp hk
    exact ⟨[], by simp [remainingOffsets, covers], rfl, by simp, by simp,
      by simp [sumImbalances]⟩
  | succ fuel ih =>
    cases hu : remainingOffsets L w ks with
    | nil =>
      have hn : ks.Nonempty := card_pos.mp (by omega)
      obtain ⟨k, hk'⟩ := hn
      obtain ⟨x, hx, e⟩ := mem_image.mp (hs hk')
      have hmem : x ∈ remainingOffsets L w ks := by
        simp [remainingOffsets, List.mem_toFinset.mp hx, e, hk']
      simp [hu] at hmem
    | cons a later =>
      have hmem : a ∈ remainingOffsets L w ks := by simp [hu]
      obtain ⟨ha, hka⟩ : a ∈ offsets L ∧ (w a).natAbs ∈ ks := by
        simpa [remainingOffsets] using hmem
      obtain ⟨s, smem, ssub, hmatch, htail, hsum⟩ :=
        recover_split hu (nonzero a ha) (sizes _ (hs hka)) balance
      have hcard : (ks.erase (w a).natAbs).card = fuel := by
        rw [card_erase_of_mem hka, hk]
        omega
      obtain ⟨ts, hcover, hmag, hnodup, hm, he⟩ :=
        ih _ hcard (fun x hx => hs (mem_of_mem_erase hx))
      refine ⟨(s, w a) :: ts, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, covers, List.mem_flatMap]
        refine ⟨s, smem, ?_⟩
        have hall : s.points.all (a :: later).contains = true :=
          List.all_eq_true.mpr fun x hx => List.contains_iff_mem.mpr (ssub hx)
        simp only [hall, ite_true, List.mem_map, htail]
        exact ⟨_, hcover, rfl⟩
      · rw [List.map_cons, List.toFinset_cons, hmag]
        exact insert_erase hka
      · simp only [List.map_cons, List.nodup_cons, hnodup, and_true]
        intro hh
        have hh' := List.mem_toFinset.mpr hh
        rw [hmag] at hh'
        exact (notMem_erase _ _) hh'
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hmatch
        · exact hm t ht
      · rw [sumImbalances, List.map_cons, List.sum_cons, hsum, ← sumImbalances, he,
          ← sum_erase_add _ _ hka, add_comm]

private theorem coverAny_of_mem (table : List (List Split)) (fuel : ℕ) (unused : List ℕ)
    (test : List Split → Bool) (ss : List Split)
    (h : ss ∈ covers table fuel unused) (ht : test ss = true) :
    coverAny table fuel unused test = true := by
  induction fuel generalizing unused ss test with
  | zero =>
    cases unused with
    | nil =>
      simp only [covers, List.isEmpty_nil, ite_true, List.mem_singleton] at h
      simpa [coverAny, h] using ht
    | cons a unused => simp [covers] at h
  | succ fuel ih =>
    cases unused with
    | nil => simp [covers] at h
    | cons a later =>
      obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp h
      by_cases okay : s.points.all (a :: later).contains
      · simp only [okay, ite_true, List.mem_map] at hm
        obtain ⟨rest, hr, rfl⟩ := hm
        exact List.any_eq_true.mpr ⟨s, hs, Bool.and_eq_true_iff.mpr
          ⟨okay, ih _ _ _ hr ht⟩⟩
      · simp [okay] at hm

private theorem sumImbalances_ne_zero_of_one (ts : List (Split × ℤ))
    (nz : ∀ t ∈ ts, t.2 ≠ 0)
    (h : (ts.map Prod.fst).countP (fun s => s.imbalance != 0) = 1) :
    sumImbalances ts ≠ 0 := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    have hn : ∀ t ∈ ts, t.2 ≠ 0 := fun t ht => nz t (List.mem_cons_of_mem _ ht)
    rw [sumImbalances, List.map_cons, List.sum_cons, ← sumImbalances]
    simp only [List.map_cons, List.countP_cons] at h
    by_cases he : t.1.imbalance = 0
    · simp [he] at h
      simpa [he] using ih hn (by simpa using h)
    · have hcount : (ts.map Prod.fst).countP (fun s => s.imbalance != 0) = 0 := by
        simpa [he] using h
      have hz : sumImbalances ts = 0 := by
        unfold sumImbalances
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have zero := List.countP_eq_zero.mp hcount x.1 (List.mem_map_of_mem hx)
        have eq : x.1.imbalance = 0 := by simpa using zero
        simp [eq]
      simpa [hz] using mul_ne_zero he (nz t (by simp))

private theorem weightAt_eq {L : ℕ} {w : ℕ → ℤ} {ts : List (Split × ℤ)} {x : ℕ}
    (hx : x ∈ offsets L) (hm : ∀ t ∈ ts, splitMatches L w t)
    (h : (w x).natAbs ∈ ts.map magnitudeOf) : weightAt ts x = w x := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨s, z⟩ := t
    have hs := hm (s, z) (by simp) x hx
    by_cases hp : x ∈ s.plus
    · simpa [weightAt, hp] using (hs.1.mp hp).symm
    by_cases hq : x ∈ s.minus
    · simpa [weightAt, hp, hq] using (hs.2.mp hq).symm
    have hne : (w x).natAbs ≠ z.natAbs := by
      intro he
      rcases Int.natAbs_eq_natAbs_iff.mp he with he | he
      · exact hp (hs.1.mpr he)
      · exact hq (hs.2.mpr he)
    simp only [List.map_cons, List.mem_cons, magnitudeOf, hne, false_or] at h
    simp only [weightAt, List.contains_eq_mem, hp, decide_false, Bool.false_eq_true, ite_false,
      hq]
    exact ih (fun t ht => hm t (List.mem_cons_of_mem _ ht)) h

private theorem assign_complete (L : ℕ) (ts : List (Split × ℤ)) (available : List ℕ)
    (assigned : List (Split × ℤ)) (total : ℤ)
    (hnodup : (ts.map magnitudeOf).Nodup) (hfit : ts.map magnitudeOf ⊆ available)
    (hsum : total + sumImbalances ts = 0)
    (htrace : canTrace L (ts.reverse ++ assigned) = true) :
    assign L (ts.map Prod.fst) available assigned total = true := by
  induction ts generalizing available assigned total with
  | nil => simpa [assign, sumImbalances] using And.intro hsum htrace
  | cons t ts ih =>
    obtain ⟨s, z⟩ := t
    have hk : z.natAbs ∈ available := hfit (by simp [magnitudeOf])
    have hsign : z ∈ [(z.natAbs : ℤ), -(z.natAbs : ℤ)] := by
      simpa using (Int.natAbs_eq_iff.mp (show z.natAbs = z.natAbs from rfl))
    have hd := List.nodup_cons.mp hnodup
    have nextFit : ts.map magnitudeOf ⊆ available.erase z.natAbs := by
      intro k hk'
      have hne : k ≠ z.natAbs := fun e => hd.1 (by simpa [e, magnitudeOf] using hk')
      exact (List.mem_erase_of_ne hne).mpr (hfit (List.mem_cons_of_mem _ hk'))
    have nextSum : (total + s.imbalance * z) + sumImbalances ts = 0 := by
      simpa only [sumImbalances, List.map_cons, List.sum_cons, add_assoc] using hsum
    have guard : ((total + s.imbalance * z) == 0 ||
        (ts.map Prod.fst).any (fun t => t.imbalance != 0)) = true := by
      by_cases he : total + s.imbalance * z = 0
      · simp [he]
      · have hf : ((total + s.imbalance * z) == 0) = false := beq_eq_false_iff_ne.mpr he
        rw [hf, Bool.false_or]
        by_contra! hh
        have allZero : ∀ t ∈ ts, t.1.imbalance = 0 := by
          intro t ht
          have no := List.any_eq_false.mp (Bool.eq_false_iff.mpr hh) t.1 (List.mem_map_of_mem ht)
          simpa using no
        have zsum : sumImbalances ts = 0 := by
          unfold sumImbalances
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          simp [allZero t ht]
        exact he (by simpa [zsum] using nextSum)
    simp only [List.map_cons, assign, List.any_eq_true]
    refine ⟨z.natAbs, hk, z, hsign, ?_⟩
    rw [guard, Bool.true_and]
    exact ih _ _ _ hd.2 nextFit nextSum (by simpa using htrace)

private def follows (w : ℕ → ℤ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | a, b, c :: rest => (a : ℤ) - w b = (c : ℤ) ∧ follows w b c rest

private theorem trace_complete (w : ℕ → ℤ) (a b : ℕ) (path unused : List ℕ)
    (perm : path.Perm unused) (pos : ∀ x ∈ unused, 0 < x)
    (hf : follows w a b path) : trace w path.length a b unused = true := by
  induction path generalizing a b unused with
  | nil => rfl
  | cons c path ih =>
    obtain ⟨hc, htail⟩ := List.cons_perm_iff_perm_erase.mp perm
    have eq : (a : ℤ) - w b = c := hf.1
    have hpositive : 0 < (c : ℤ) := by exact_mod_cast pos c hc
    simp only [List.length_cons, trace, eq, hpositive, decide_true, Int.toNat_natCast,
      List.contains_iff_mem.mpr hc, Bool.true_and]
    exact ih _ _ _ htail (fun x hx => pos x (List.mem_of_mem_erase hx)) hf.2

private theorem follows_congr {L : ℕ} {w w' : ℕ → ℤ} (a b : ℕ) (path : List ℕ)
    (hb : b ∈ offsets L) (hp : path ⊆ offsets L)
    (hw : ∀ x ∈ offsets L, w' x = w x) (hf : follows w a b path) :
    follows w' a b path := by
  induction path generalizing a b with
  | nil => trivial
  | cons c path ih =>
    exact ⟨(hw b hb) ▸ hf.1, ih b c (hp (by simp)) (fun _ hx => hp (by simp [hx])) hf.2⟩

private theorem follows_of_getElem (w : ℕ → ℤ) (a b : ℕ) (path : List ℕ)
    (h : ∀ (i : ℕ) (hi : i + 2 < (a :: b :: path).length),
      ((a :: b :: path)[i] : ℤ) - w ((a :: b :: path)[i + 1]) =
        ((a :: b :: path)[i + 2] : ℤ)) : follows w a b path := by
  induction path generalizing a b with
  | nil => trivial
  | cons c path ih =>
    refine ⟨h 0 (by simp), ih b c ?_⟩
    intro i hi
    exact h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)

private theorem canTrace_complete {L : ℕ} {w : ℕ → ℤ} (assigned : List (Split × ℤ))
    (b : ℕ) (path : List ℕ) (perm : (1 :: b :: path).Perm (offsets L))
    (hw : ∀ x ∈ offsets L, weightAt assigned x = w x) (hf : follows w 1 b path) :
    canTrace L assigned = true := by
  cases L with
  | zero => simp [offsets] at perm
  | succ L =>
    have ht : (b :: path).Perm (List.range' 2 L) := perm.cons_inv
    obtain ⟨hb, hp⟩ := List.cons_perm_iff_perm_erase.mp ht
    have hlen : path.length = L.succ - 2 := by
      have he := ht.length_eq
      simp only [List.length_cons, List.length_range'] at he
      omega
    apply List.any_eq_true.mpr
    refine ⟨b, hb, ?_⟩
    change trace (weightAt assigned) (L.succ - 2) 1 b ((List.range' 2 L).erase b) = true
    rw [← hlen]
    apply trace_complete _ _ _ _ _ hp
    · intro x hx
      have h := List.mem_range'_1.mp (List.mem_of_mem_erase hx)
      omega
    · apply follows_congr 1 b path (perm.mem_iff.mp (by simp)) _ hw hf
      intro x hx
      exact perm.mem_iff.mp (by simp [hx])

private theorem canTrace_of_equiv {L : ℕ} (hL : 3 ≤ L) (e : Fin L ≃ Fin L)
    (w : ℕ → ℤ) (hw : ∀ i, w (DDMOGThreeNodeOrnaments.label 0 e i) =
        DDMOGThreeNodeOrnaments.cycleWeight e i)
    (assigned : List (Split × ℤ)) (hw' : ∀ x ∈ offsets L, weightAt assigned x = w x) :
    canTrace L assigned = true := by
  let : NeZero L := ⟨by omega⟩
  let shift : Fin L ≃ Fin L := Equiv.addLeft (e.symm 0)
  let f (i : Fin L) := DDMOGThreeNodeOrnaments.label 0 e (shift i)
  let xs := List.ofFn f
  have hperm : xs.Perm (offsets L) := by
    have erange : (List.ofFn fun i : Fin L => i.val + 1) = offsets L := by
      apply List.ext_getElem
      · simp [offsets]
      · intros
        simp [offsets, List.getElem_range', Nat.add_comm]
    rw [← erange]
    simpa only [xs, f, DDMOGThreeNodeOrnaments.label, Nat.zero_add, Function.comp_def,
      Equiv.trans_apply] using Equiv.Perm.ofFn_comp_perm (shift.trans e)
        (fun i : Fin L => i.val + 1)
  have hlen : xs.length = L := List.length_ofFn
  obtain ⟨a, b, path, hxs⟩ : ∃ a b path, xs = a :: b :: path := by
    cases h : xs with
    | nil => simp [h] at hlen; omega
    | cons a tail =>
      cases tail with
      | nil => simp [h] at hlen; omega
      | cons b path => exact ⟨a, b, path, rfl⟩
  have hhead : a = 1 := by
    have h := congrArg (fun ys : List ℕ => ys[0]?) hxs
    simpa [xs, f, shift, DDMOGThreeNodeOrnaments.label, show 0 < L by omega] using h.symm
  subst a
  apply canTrace_complete assigned b path (hxs ▸ hperm) hw'
  apply follows_of_getElem
  suffices hrec : ∀ (ys : List ℕ), ys = xs → ∀ (j : ℕ) (hj : j + 2 < ys.length),
      (ys[j] : ℤ) - w ys[j + 1] = (ys[j + 2] : ℤ) from hrec _ hxs.symm
  intro ys he j hj
  subst ys
  have hjL : j + 2 < L := hlen ▸ hj
  simp only [xs, List.getElem_ofFn, f]
  let i₀ : Fin L := ⟨j, by omega⟩
  let i₁ : Fin L := ⟨j + 1, by omega⟩
  let i₂ : Fin L := ⟨j + 2, hjL⟩
  change (DDMOGThreeNodeOrnaments.label 0 e (shift i₀) : ℤ) -
      w (DDMOGThreeNodeOrnaments.label 0 e (shift i₁)) =
      DDMOGThreeNodeOrnaments.label 0 e (shift i₂)
  have hi₁ : i₀ + 1 = i₁ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega)]
    exact Nat.mod_eq_of_lt (show j + 1 < L by omega)
  have hi₂ : i₁ + 1 = i₂ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega)]
    exact Nat.mod_eq_of_lt hjL
  have r₁ : finRotate L (shift i₀) = shift i₁ := by
    rw [finRotate_apply, ← hi₁]
    change (e.symm 0 + i₀) + 1 = e.symm 0 + (i₀ + 1)
    exact add_assoc (e.symm 0) i₀ 1
  have r₂ : finRotate L (shift i₁) = shift i₂ := by
    rw [finRotate_apply, ← hi₂]
    change (e.symm 0 + i₁) + 1 = e.symm 0 + (i₁ + 1)
    exact add_assoc (e.symm 0) i₁ 1
  rw [hw, DDMOGThreeNodeOrnaments.cycleWeight, ← r₁, Equiv.symm_apply_apply, r₁, r₂]
  simp only [DDMOGThreeNodeOrnaments.label, Nat.zero_add, Nat.cast_add, Nat.cast_one]
  omega

open DDMOGThreeNodeOrnaments

/-- Every cyclic order satisfying the labeling conditions is covered by the finite
checker. Its trace condition follows the cyclic order starting at offset one. -/
theorem hasWitness_of_cycle {L n : ℕ} (hL : 3 ≤ L) (e : Fin L ≃ Fin L)
    (fits : ∀ i, 0 < (cycleWeight e i).natAbs ∧ (cycleWeight e i).natAbs ≤ n)
    (bal : Balanced n e (cycleWeight e))
    (four : (magnitudes (cycleWeight e)).card = 4) :
    hasWitness n L = true := by
  let a : Fin L ↪ ℕ := ⟨label 0 e, by
    intro i j hij
    apply e.injective
    apply Fin.ext
    simp only [label] at hij
    omega⟩
  let decode (x : ℕ) : Fin L := ⟨(x - 1) % L, Nat.mod_lt _ (by omega)⟩
  let w (x : ℕ) : ℤ := cycleWeight e (e.symm (decode x))
  have hw (i : Fin L) : w (a i) = cycleWeight e i := by
    have he : decode (a i) = e i := by
      apply Fin.ext
      change (label 0 e i - 1) % L = (e i).val
      simp [label, Nat.mod_eq_of_lt (e i).isLt]
    simp [w, he]
  have hmap : offsetSet L = (univ : Finset (Fin L)).map a := by
    ext x
    simp only [offsetSet, List.mem_toFinset, mem_map, mem_univ, true_and, mem_offsets]
    constructor
    · intro hx
      refine ⟨e.symm (decode x), ?_⟩
      change label 0 e (e.symm (decode x)) = x
      simp [label, decode, Nat.mod_eq_of_lt (show x - 1 < L by omega),
        show x - 1 + 1 = x by omega]
    · rintro ⟨i, rfl⟩
      have hi := (e i).isLt
      change 1 ≤ label 0 e i ∧ label 0 e i ≤ L
      simp only [label]
      omega
  have hfilter (P : ℤ → Prop) [DecidablePred P] :
      (offsetSet L).filter (fun x => P (w x)) =
        ((univ : Finset (Fin L)).filter (fun i => P (cycleWeight e i))).map a := by
    rw [hmap, filter_map]
    simp only [Function.comp_def, hw]
  have hgood (x : ℕ) (hx : x ∈ offsets L) : 0 < (w x).natAbs ∧ (w x).natAbs ≤ n := by
    have hx' : x ∈ offsetSet L := List.mem_toFinset.mpr hx
    rw [hmap] at hx'
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx'
    rw [hw]
    exact fits i
  have hm : offsetMagnitudes L w = magnitudes (cycleWeight e) := by
    simp only [offsetMagnitudes, hmap, map_eq_image, image_image, Function.comp_def, hw, magnitudes]
  have sizes (k : ℕ) (hk : k ∈ offsetMagnitudes L w) :
      3 ≤ (offsetGroup L w k).card ∧ (offsetGroup L w k).card ≤ L - 9 := by
    rw [offsetGroup, hfilter (fun z => z.natAbs = k), card_map]
    change 3 ≤ (group (cycleWeight e) k).card ∧ (group (cycleWeight e) k).card ≤ L - 9
    rw [hm] at hk
    have pos (j : ℕ) (hj : j ∈ magnitudes (cycleWeight e)) : 0 < j := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact (fits i).1
    have lower j hj := group_card_ge_three e (cycleWeight e) bal hj (pos j hj)
    refine ⟨lower k hk, ?_⟩
    have bound := sum_le_sum (s := (magnitudes (cycleWeight e)).erase k)
      (f := fun _ => 3) (fun j hj => lower j (mem_of_mem_erase hj))
    have hsum := card_groups e (cycleWeight e)
    rw [← sum_erase_add _ _ hk] at hsum
    simp [card_erase_of_mem hk, four] at bound
    omega
  have hbal (k : ℕ) :
      (∑ x ∈ (offsetSet L).filter (fun x => w x = (k : ℤ)), (n + x)) =
        ∑ x ∈ (offsetSet L).filter (fun x => w x = -(k : ℤ)), (n + x) := by
    rw [hfilter (· = (k : ℤ)), hfilter (· = -(k : ℤ)), sum_map, sum_map]
    by_cases hk : k ∈ magnitudes (cycleWeight e)
    · have ha (i : Fin L) : n + a i = label n e i := by
        change n + label 0 e i = label n e i
        simp [label, Nat.add_assoc]
      simpa only [ha, positive, negative] using bal k hk
    · have no (z : ℤ) (hz : z.natAbs = k) :
          (univ.filter fun i : Fin L => cycleWeight e i = z) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have he : cycleWeight e i = z := (mem_filter.mp hi).2
        apply hk
        exact mem_image.mpr ⟨i, mem_univ _, he ▸ hz⟩
      rw [no _ (by simp), no _ (by simp)]
  have ht : (offsetMagnitudes L w).card = 4 := hm ▸ four
  obtain ⟨ts, hc, hmags, hnodup, hmatch, hsum⟩ :=
    recover_cover n L w (fun x hx => (hgood x hx).1) sizes hbal 4 (offsetMagnitudes L w) ht
      (Subset.rfl)
  have hremaining : remainingOffsets L w (offsetMagnitudes L w) = offsets L := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
  have hzero : sumImbalances ts = 0 := by
    rw [hsum, show (∑ k ∈ offsetMagnitudes L w, ∑ x ∈ offsetGroup L w k, w x) =
        ∑ x ∈ offsetSet L, w x from
      sum_fiberwise_of_maps_to (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) w,
      hmap, sum_map]
    simp only [hw]
    unfold cycleWeight
    rw [sum_sub_distrib, (finRotate L).symm.sum_comp (fun i => ((e i).val : ℤ)),
      Equiv.sum_comp (finRotate L) (fun i => ((e i).val : ℤ)), sub_self]
  have hfit : ts.map magnitudeOf ⊆ offsets n := by
    intro k hk
    have hm' := List.mem_toFinset.mpr hk
    rw [hmags] at hm'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm'
    have hh := hgood x (List.mem_toFinset.mp hx)
    exact mem_offsets.mpr ⟨hh.1, hh.2⟩
  have hw' (x : ℕ) (hx : x ∈ offsets L) : weightAt ts.reverse x = w x := by
    refine weightAt_eq hx (fun t ht => hmatch t (List.mem_reverse.mp ht)) ?_
    rw [List.map_reverse, List.mem_reverse, ← List.mem_toFinset, hmags]
    exact mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
  unfold hasWitness
  apply coverAny_of_mem _ _ _ _ _ (hremaining ▸ hc)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, assign_complete L ts _ [] 0 hnodup hfit (by simpa using hzero)
    (by simpa using canTrace_of_equiv hL e w hw ts.reverse hw')⟩
  apply bne_iff_ne.mpr
  intro one
  apply sumImbalances_ne_zero_of_one ts (fun t ht ht₀ => ?_) one hzero
  have hp := (mem_offsets.mp (hfit (List.mem_map_of_mem ht))).1
  simp [magnitudeOf, ht₀] at hp

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
