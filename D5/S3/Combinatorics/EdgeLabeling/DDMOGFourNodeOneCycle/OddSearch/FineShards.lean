/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/FineShards
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Size5Second3.check15_6_size5_second3
   digest: Completeness of the residue, imbalance and cover-list checkers for length fifteen. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards

/-! A length-fifteen certificate can fix the complete first group before
checking its possible signs and the remaining three groups. -/

set_option autoImplicit false
open scoped List

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

-- Once just one group remains, its offset set is already determined.
private def cover15 (n : ℕ) : ℕ → List ℕ → (List Split → Bool) → Bool
  | 0, unused, test => unused.isEmpty && test []
  | _ + 1, [], _ => false
  | 1, a :: later, test =>
    (splitsOfRest n a later).any fun s => test [s]
  | fuel + 2, a :: later, test =>
    (splits n 6 a later).any fun s =>
      cover15 n (fuel + 1) (later.filter fun x => !s.points.contains x) (test ∘ (s :: ·))

private theorem points_subset {n a : ℕ} {rest : List ℕ} {s : Split}
    (hs : s ∈ splitsOfRest n a rest) : s.points ⊆ a :: rest := by
  rw [splitsOfRest_eq] at hs
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  simp only [Bool.cond_eq_ite] at eq
  split at eq
  · cases eq
    intro x hx
    simp only [Split.points, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_filter] at hx ⊢
    exact hx.imp_right (fun h => h.elim (fun hx => (List.mem_sublists.mp hp).subset hx) And.left)
  · contradiction

private theorem cover15_complete (n fuel : ℕ) {unused : List ℕ} (hn : unused.Nodup)
    (test : List Split → Bool) (h : localCoverAny n 15 fuel unused test = true) :
    cover15 n fuel unused test = true := by
  induction fuel generalizing unused test with
  | zero => exact h
  | succ fuel ih =>
    cases unused with
    | nil => exact h
    | cons a later =>
      rw [localCoverAny, List.any_eq_true] at h
      obtain ⟨s, hs, hr⟩ := h
      cases fuel with
      | zero =>
        obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hs
        obtain ⟨rest, hrest, hsplit⟩ := List.mem_flatMap.mp hk
        have hsub := (List.mem_sublistsLen.mp hrest).1
        have hm : later ⊆ rest := by
          intro x hx
          have hit : x ∈ s.points := by
            by_contra miss
            have empty := (Bool.and_eq_true_iff.mp hr).1
            have mem : x ∈ later.filter (fun x => !s.points.contains x) := by
              simp [hx, miss]
            exact (List.not_mem_nil (a := x))
              ((List.isEmpty_iff.mp empty) ▸ mem)
          exact (List.mem_cons.mp (points_subset hsplit hit)).resolve_left
            (fun eq => (List.nodup_cons.mp hn).1 (eq ▸ hx))
        have eq : rest = later := hsub.eq_of_length (by
          have bound := hsub.length_le
          have rev := List.Nodup.length_le_of_subset (List.nodup_cons.mp hn).2 hm
          omega)
        exact List.any_eq_true.mpr ⟨s, eq ▸ hsplit, (Bool.and_eq_true_iff.mp hr).2⟩
      | succ fuel =>
        exact List.any_eq_true.mpr ⟨s, hs, ih
          (List.Nodup.filter _ (List.nodup_cons.mp hn).2) _ hr⟩

-- The last nonzero imbalance determines its signed magnitude when its absolute value is one.
private def choices (s : Split) (rest : List Split) (available : List ℕ) (total : ℤ) :
    List ℤ :=
  if rest.any (fun t => t.imbalance != 0) then
    available.flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]
  else if s.imbalance == 1 || s.imbalance == -1 then
    let w := if s.imbalance == 1 then -total else total
    if available.contains w.natAbs then [w] else []
  else
    available.flatMap fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]

private def assign15 : List Split → List ℕ → List (Split × ℤ) → ℤ → Bool
  | [], _, assigned, total => (total == 0) && canTrace 15 assigned
  | s :: rest, available, assigned, total =>
    (choices s rest available total).any fun w =>
      let next := total + s.imbalance * w
      (next == 0 || rest.any (fun t => t.imbalance != 0)) &&
        assign15 rest (available.erase w.natAbs) ((s, w) :: assigned) next

private theorem assign15_complete (ss : List Split) (available : List ℕ)
    (assigned : List (Split × ℤ)) (total : ℤ)
    (h : assign 15 ss available assigned total = true) :
    assign15 ss available assigned total = true := by
  induction ss generalizing available assigned total with
  | nil => exact h
  | cons s rest ih =>
    rw [assign, List.any_eq_true] at h
    obtain ⟨k, hk, hw⟩ := h
    obtain ⟨w, hsign, hnext⟩ := List.any_eq_true.mp hw
    have habs : w.natAbs = k := by
      rcases List.mem_cons.mp hsign with rfl | hneg
      · simp
      · have : w = -(k : ℤ) := List.mem_singleton.mp hneg
        simp [this]
    have hm : w ∈ choices s rest available total := by
      have allSigns : w ∈ available.flatMap (fun (k : ℕ) => [(k : ℤ), -(k : ℤ)]) :=
        List.mem_flatMap.mpr ⟨k, hk, hsign⟩
      unfold choices
      split
      · exact allSigns
      rename_i hn
      split
      · rename_i hunit
        have hz : total + s.imbalance * w = 0 := by
          have guard := (Bool.and_eq_true_iff.mp hnext).1
          simpa [show rest.any (fun t => t.imbalance != 0) = false from
            Bool.eq_false_iff.mpr hn] using guard
        have he : s.imbalance = 1 ∨ s.imbalance = -1 := by simpa using hunit
        have forced : (if s.imbalance == 1 then -total else total) = w := by
          rcases he with h | h <;> simp [h] at hz ⊢ <;> omega
        change w ∈ (if available.contains
          (if s.imbalance == 1 then -total else total).natAbs then
            [if s.imbalance == 1 then -total else total] else [])
        rw [forced]
        simp [habs, hk]
      · exact allSigns
    rw [assign15, List.any_eq_true]
    refine ⟨w, hm, ?_⟩
    rw [habs]
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hnext).1,
      ih _ _ _ (Bool.and_eq_true_iff.mp hnext).2⟩

private theorem cover15_mono {n : ℕ} {fuel : ℕ} {unused : List ℕ} {p q : List Split → Bool}
    (hpq : ∀ ts, p ts = true → q ts = true) :
    cover15 n fuel unused p = true → cover15 n fuel unused q = true := by
  induction fuel generalizing unused p q with
  | zero =>
    intro hp
    exact Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp hp).1, hpq _ (Bool.and_eq_true_iff.mp hp).2⟩
  | succ fuel ih =>
    cases unused with
    | nil => simp [cover15]
    | cons a later =>
      cases fuel with
      | zero =>
        intro hp
        obtain ⟨v, hv, htest⟩ := List.any_eq_true.mp hp
        exact List.any_eq_true.mpr ⟨v, hv, hpq _ htest⟩
      | succ fuel =>
        intro hp
        obtain ⟨v, hv, htest⟩ := List.any_eq_true.mp hp
        exact List.any_eq_true.mpr ⟨v, hv, ih (fun ts => hpq (v :: ts)) htest⟩

private theorem filter_eq_of_sublist {xs ys : List ℕ} {p : ℕ → Bool}
    (hn : ys.Nodup) (hs : xs <+ ys) (hm : ∀ x ∈ ys, p x = true ↔ x ∈ xs) :
    ys.filter p = xs := by
  induction hs with
  | slnil => rfl
  | @cons xs ys a hs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have hpa : p a = false := Bool.eq_false_iff.mpr
      (fun h => ha (hs.subset ((hm a (by simp)).mp h)))
    simpa [hpa] using ih hn (fun x hx => hm x (by simp [hx]))
  | @cons_cons xs ys a hs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have hpa : p a = true := (hm a (by simp)).mpr (by simp)
    simp only [List.filter_cons, hpa, ↓reduceIte, List.cons.injEq, true_and]
    apply ih hn
    intro x hx
    simpa [show x ≠ a from fun e => ha (e ▸ hx)] using hm x (by simp [hx])

-- The two sign lists exhaust the offsets with multiplicity.
private theorem split_data {n a : ℕ} {rest : List ℕ} {s : Split}
    (hn : rest.Nodup) (hs : s ∈ splitsOfRest n a rest) :
    s.points.Perm (a :: rest) ∧ shiftedSum n s.plus = shiftedSum n s.minus := by
  rw [splitsOfRest_eq] at hs
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  simp only [Bool.cond_eq_ite] at eq
  split at eq
  · rename_i h
    cases eq
    have hsub := List.mem_sublists.mp hp
    have hp' : rest.filter p.contains = p :=
      filter_eq_of_sublist hn hsub (fun _ _ => List.contains_iff_mem)
    refine ⟨?_, beq_iff_eq.mp h⟩
    change (a :: (p ++ rest.filter (fun x => !p.contains x))).Perm (a :: rest)
    conv_lhs => arg 2; arg 1; rw [← hp']
    exact (List.filter_append_perm p.contains rest).cons a
  · contradiction

private inductive CoverPath (n : ℕ) : ℕ → List ℕ → List Split → Prop
  | done : CoverPath n 0 [] []
  | last {a later s} : s ∈ splitsOfRest n a later → CoverPath n 1 (a :: later) [s]
  | step {fuel a later s ss} : s ∈ splits n 6 a later →
      CoverPath n (fuel + 1) (later.filter fun x => !s.points.contains x) ss →
      CoverPath n (fuel + 2) (a :: later) (s :: ss)

private theorem cover15_data {n fuel : ℕ} {unused : List ℕ} (hn : unused.Nodup)
    {test : List Split → Bool} (hit : cover15 n fuel unused test = true) :
    ∃ ss, (ss.flatMap Split.points).Perm unused ∧
      (∀ s ∈ ss, shiftedSum n s.plus = shiftedSum n s.minus) ∧
      CoverPath n fuel unused ss ∧ test ss = true := by
  induction fuel generalizing unused test with
  | zero =>
    rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hit).1] at *
    exact ⟨[], .rfl, by simp, .done, (Bool.and_eq_true_iff.mp hit).2⟩
  | succ fuel ih =>
    cases unused with
    | nil => simp [cover15] at hit
    | cons a later =>
      obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hn
      cases fuel with
      | zero =>
        obtain ⟨s, hs, ht⟩ := List.any_eq_true.mp hit
        obtain ⟨hp, hb⟩ := split_data hnl hs
        exact ⟨[s], by simpa using hp, by simpa using hb, .last hs, ht⟩
      | succ fuel =>
        obtain ⟨s, hsplit, ht⟩ := List.any_eq_true.mp hit
        obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hsplit
        obtain ⟨rest, hr, hs⟩ := List.mem_flatMap.mp hs
        have sub := (List.mem_sublistsLen.mp hr).1
        obtain ⟨hp, hb⟩ := split_data (hnl.sublist sub) hs
        obtain ⟨ss, hperm, hbal, hpath, htest⟩ := ih (hnl.filter _) ht
        refine ⟨s :: ss, ?_, ?_, .step hsplit hpath, htest⟩
        · have hf : (later.filter s.points.contains) = rest := by
            apply filter_eq_of_sublist hnl sub
            · intro x hx
              have hm : x ∈ s.points ↔ x ∈ a :: rest := hp.mem_iff
              simp [hm, show x ≠ a from fun e => hna (e ▸ hx)]
          rw [List.flatMap_cons]
          apply (hp.append hperm).trans
          rw [← hf]
          exact (List.filter_append_perm s.points.contains later).cons a
        · intro t h
          rcases List.mem_cons.mp h with rfl | h
          · exact hb
          · exact hbal _ h

private def smaller (s : Split) : List ℕ :=
  if s.plus.length ≤ s.minus.length then s.plus else s.minus

private def larger (s : Split) : List ℕ :=
  if s.plus.length ≤ s.minus.length then s.minus else s.plus

private theorem selected_data (n : ℕ) (ss : List Split)
    (balance : ∀ s ∈ ss, shiftedSum n s.plus = shiftedSum n s.minus) :
    let xs := ss.flatMap smaller
    let ys := ss.flatMap larger
    (xs ++ ys).Perm (ss.flatMap Split.points) ∧
      shiftedSum n xs = shiftedSum n ys ∧
      (ss.map fun s => s.imbalance.natAbs).sum + 2 * xs.length = xs.length + ys.length := by
  have sumAppend (xs ys : List ℕ) :
      shiftedSum n (xs ++ ys) = shiftedSum n xs + shiftedSum n ys := by
    simp only [shiftedSum, List.sum_append, List.length_append, Nat.mul_add]
    omega
  induction ss with
  | nil => simp [shiftedSum]
  | cons s ss ih =>
    obtain ⟨hp, hb, hl⟩ := ih (fun t ht => balance t (List.mem_cons_of_mem s ht))
    have hs := balance s (List.mem_cons_self ..)
    have move : ((smaller s ++ ss.flatMap smaller) ++ (larger s ++ ss.flatMap larger)).Perm
        ((smaller s ++ larger s) ++ (ss.flatMap smaller ++ ss.flatMap larger)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := ss.flatMap smaller) (l₂ := larger s)).append_left
          (smaller s) |>.append_right (ss.flatMap larger)
    have own : (smaller s ++ larger s).Perm s.points := by
      by_cases h : s.plus.length ≤ s.minus.length
      · simp [smaller, larger, h, Split.points]
      · simpa [smaller, larger, h, Split.points] using
          (List.perm_append_comm (l₁ := s.minus) (l₂ := s.plus))
    refine ⟨move.trans (own.append hp), ?_, ?_⟩
    · simp only [List.flatMap_cons, sumAppend, hb]
      by_cases h : s.plus.length ≤ s.minus.length <;> simp [smaller, larger, h, hs]
    · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      by_cases h : s.plus.length ≤ s.minus.length <;>
        simp only [smaller, larger, h, ite_true, ite_false] <;>
        simp only [Split.imbalance] at hl ⊢ <;> omega

private theorem sum_le_ten_add_excess (xs : List ℕ) :
    xs.sum ≤ 10 * xs.length + (xs.map fun x => x - 10).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, List.length_cons, List.map_cons]; omega

private theorem imbalance_budget {n : ℕ} (hn : 4 ≤ n) {ss : List Split}
    (perm : (ss.flatMap Split.points).Perm (offsets 15))
    (balance : ∀ s ∈ ss, shiftedSum n s.plus = shiftedSum n s.minus) :
    (ss.map fun s => s.imbalance.natAbs).sum = 1 ∨
      (ss.map fun s => s.imbalance.natAbs).sum = 3 := by
  obtain ⟨hp, hb, hl⟩ := selected_data n ss balance
  let xs := ss.flatMap smaller
  let ys := ss.flatMap larger
  change shiftedSum n xs = shiftedSum n ys at hb
  change _ + 2 * xs.length = xs.length + ys.length at hl
  have all : (xs ++ ys).Perm (offsets 15) := hp.trans perm
  have len := all.length_eq
  have sums := all.sum_eq
  have excess := (all.map (fun x => x - 10)).sum_eq
  simp only [List.length_append, List.sum_append, List.map_append] at len sums excess
  change xs.length + ys.length = 15 at len
  change xs.sum + ys.sum = 120 at sums
  change (xs.map fun x => x - 10).sum + (ys.map fun x => x - 10).sum = 15 at excess
  have half : 2 * shiftedSum n xs = 15 * n + 120 := by
    simp only [shiftedSum] at hb ⊢
    have e : n * xs.length + n * ys.length = n * 15 := by rw [← Nat.mul_add, len]
    omega
  have r : 6 ≤ xs.length := by
    by_contra! small
    have hm := Nat.mul_le_mul_left n (show xs.length ≤ 5 by omega)
    have hs := sum_le_ten_add_excess xs
    simp only [shiftedSum] at half
    omega
  omega

private theorem budget_three {n : ℕ} (hn : 4 ≤ n) {ss : List Split}
    (perm : (ss.flatMap Split.points).Perm (offsets 15))
    (balance : ∀ s ∈ ss, shiftedSum n s.plus = shiftedSum n s.minus)
    (count : ss.countP (fun s => s.imbalance != 0) ≠ 1) :
    (ss.map fun s => s.imbalance.natAbs).sum = 3 := by
  rcases imbalance_budget hn perm balance with h | h
  · exfalso
    apply count
    clear perm balance count
    induction ss with
    | nil => simp at h
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons] at h
      simp only [List.countP_cons]
      by_cases hz : s.imbalance = 0
      · simp [hz, ih (by simpa [hz] using h)]
      · have ha : 0 < s.imbalance.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz)
        have ht : (ss.map fun s => s.imbalance.natAbs).sum = 0 := by omega
        simp only [List.sum_eq_zero_iff, List.mem_map, forall_exists_index, and_imp] at ht
        have hc : ss.countP (fun s => s.imbalance != 0) = 0 := by
          rw [List.countP_eq_zero]
          intro t hm
          simp [Int.natAbs_eq_zero.mp (ht t.imbalance.natAbs t hm rfl)]
        simp [hz, hc]
  · exact h

private def absSum (ss : List Split) : ℕ :=
  (ss.map fun s => s.imbalance.natAbs).sum

private theorem max_side_identity (s : Split) :
    s.points.length + s.imbalance.natAbs = 2 * max s.plus.length s.minus.length := by
  simp only [Split.points, Split.imbalance, List.length_append]
  rw [max_def]
  split <;> omega

private theorem max_side_ge_two {n : ℕ} (hn : 4 ≤ n) (s : Split)
    (hs : s.points.Nodup) (ne : s.points ≠ [])
    (bal : shiftedSum n s.plus = shiftedSum n s.minus) :
    2 ≤ max s.plus.length s.minus.length := by
  by_contra! small
  have hp : s.plus.length < 2 := lt_of_le_of_lt (le_max_left ..) small
  have hq : s.minus.length < 2 := lt_of_le_of_lt (le_max_right ..) small
  rcases s with ⟨p, q⟩
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;>
    rcases q with _ | ⟨c, _ | ⟨d, q⟩⟩ <;>
    simp [Split.points, shiftedSum] at hp hq hs ne bal <;> omega

private theorem units_of_max {n : ℕ} (hn : 6 ≤ n) (s : Split)
    (hmax : max s.plus.length s.minus.length ≤ 3)
    (hs : s.points.Nodup) (ne : s.points ≠ [])
    (bounds : ∀ x ∈ s.points, 1 ≤ x ∧ x ≤ 15)
    (bal : shiftedSum n s.plus = shiftedSum n s.minus) :
    s.imbalance.natAbs ≤ 1 := by
  have hp := (le_max_left s.plus.length s.minus.length).trans hmax
  have hq := (le_max_right s.plus.length s.minus.length).trans hmax
  rcases s with ⟨p, q⟩
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, p⟩⟩⟩⟩ <;>
    rcases q with _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, q⟩⟩⟩⟩ <;>
    simp [Split.points, shiftedSum, Split.imbalance, Nat.mul_succ] at * <;>
    omega

private theorem CoverPath.length_eq {n fuel : ℕ} {unused : List ℕ} {ss : List Split}
    (path : CoverPath n fuel unused ss) : ss.length = fuel := by
  induction path with
  | done => rfl
  | last => rfl
  | step _ _ ih => simp [ih]

private theorem CoverPath.nonempty_points {n fuel : ℕ} {unused : List ℕ} {ss : List Split}
    (path : CoverPath n fuel unused ss) : ∀ s ∈ ss, s.points ≠ [] := by
  have own {a : ℕ} {later : List ℕ} {s : Split} (h : s ∈ splitsOfRest n a later) :
      s.points ≠ [] := by
    rw [splitsOfRest_eq] at h
    obtain ⟨p, _, he⟩ := List.mem_filterMap.mp h
    simp only [Bool.cond_eq_ite] at he
    split at he <;> cases he
    simp [Split.points]
  induction path with
  | done => simp
  | last hs => simpa using own hs
  | step hs _ ih =>
    obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hs
    intro s hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact own hs
    · exact ih s hm

private theorem CoverPath.offset_count {n fuel : ℕ} {unused : List ℕ} {ss : List Split}
    (path : CoverPath n fuel unused ss) (hn : unused.Nodup) :
    (ss.flatMap Split.points).length = unused.length := by
  -- At each step the selected offsets are removed exactly once.
  induction path with
  | done => rfl
  | last hs =>
    simpa using (split_data (List.nodup_cons.mp hn).2 hs).1.length_eq
  | @step fuel a later s ss hs path ih =>
    obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨rest, hr, hs⟩ := List.mem_flatMap.mp hs
    have sub := (List.mem_sublistsLen.mp hr).1
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have hp := (split_data (hl.sublist sub) hs).1
    have hf : later.filter s.points.contains = rest := by
      apply filter_eq_of_sublist hl sub
      intro x hx
      simp [hp.mem_iff, show x ≠ a from fun e => ha (e ▸ hx)]
    have hc := (List.filter_append_perm s.points.contains later).length_eq
    simp only [List.length_append, hf] at hc
    have ls := hp.length_eq
    simp only [List.flatMap_cons, List.length_append, ih (hl.filter _), List.length_cons] at ls ⊢
    omega

private theorem max_sum (ss : List Split) :
    (ss.flatMap Split.points).length + absSum ss =
      2 * (ss.map fun s => max s.plus.length s.minus.length).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h := max_side_identity s
    simp only [absSum, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem largest_sides {ss : List Split} (hsize : ss.length = 4)
    (hlen : (ss.flatMap Split.points).length = 15) (habs : absSum ss = 3)
    (hmin : ∀ s ∈ ss, 2 ≤ max s.plus.length s.minus.length) :
    ∀ s ∈ ss, max s.plus.length s.minus.length ≤ 3 := by
  intro s hs
  have sum := max_sum ss
  rw [hlen, habs] at sum
  have others : ∀ (ts : List Split), (∀ t ∈ ts, 2 ≤ max t.plus.length t.minus.length) →
      2 * ts.length ≤ (ts.map fun t => max t.plus.length t.minus.length).sum := by
    intro ts h
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := h t (by simp)
      have hr := ih (fun v hv => h v (by simp [hv]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
  have hp := others pre (fun t ht => hmin t (by simp [ht]))
  have hq := others post (fun t ht => hmin t (by simp [ht]))
  simp only [List.length_append, List.length_cons, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons] at hsize sum
  omega

private def possible (fuel unused budget : ℕ) : Bool :=
  decide (budget ≤ fuel ∧ 4 * fuel ≤ unused + budget)

-- For unit imbalances, a class spends one exactly when its size is odd.
private def coverUnits (n : ℕ) : ℕ → List ℕ → ℕ → (List Split → Bool) → Bool
  | 0, unused, budget, test => (budget == 0) && unused.isEmpty && test []
  | _ + 1, [], _, _ => false
  | 1, a :: later, budget, test =>
    (splitsOfRest n a later).any fun s => (s.imbalance.natAbs == budget) && test [s]
  | fuel + 2, a :: later, budget, test =>
    (List.range' 2 4).any fun tailSize =>
      let cost := (tailSize + 1) % 2
      decide (cost ≤ budget) && possible (fuel + 1) (later.length - tailSize) (budget - cost) &&
        (later.sublistsLen tailSize).any fun rest =>
          (splitsOfRest n a rest).any fun s =>
            (s.imbalance.natAbs == cost) &&
              coverUnits n (fuel + 1) (later.filter fun x => !s.points.contains x)
                (budget - cost) (test ∘ (s :: ·))

private theorem unit_limits (ss : List Split)
    (lo : ∀ s ∈ ss, 2 ≤ max s.plus.length s.minus.length)
    (unit : ∀ s ∈ ss, s.imbalance.natAbs ≤ 1) :
    absSum ss ≤ ss.length ∧ 4 * ss.length ≤ (ss.flatMap Split.points).length + absSum ss := by
  induction ss with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons s ss ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun s hs => lo s (by simp [hs])) (fun s hs => unit s (by simp [hs]))
    have n₁ := lo s (by simp)
    have n₂ := unit s (by simp)
    have id := max_side_identity s
    simp only [absSum, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      List.length_cons] at *
    omega

private theorem coverUnits_of_path {n fuel : ℕ} {unused : List ℕ} {ss : List Split}
    (path : CoverPath n fuel unused ss) (hn : unused.Nodup)
    (lo : ∀ s ∈ ss, 2 ≤ max s.plus.length s.minus.length)
    (unit : ∀ s ∈ ss, s.imbalance.natAbs ≤ 1)
    (test : List Split → Bool) (ht : test ss = true) :
    coverUnits n fuel unused (absSum ss) test = true := by
  induction path generalizing test with
  | done => exact ht
  | last hs =>
    exact List.any_eq_true.mpr ⟨_, hs, Bool.and_eq_true_iff.mpr ⟨by simp [absSum], ht⟩⟩
  | @step fuel a later s ss hs path ih =>
    obtain ⟨k, hk, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨rest, hr, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hr
    have hl := (List.nodup_cons.mp hn).2
    have hp := (split_data (hl.sublist sub) hs).1.length_eq
    have cost : (k + 1) % 2 = s.imbalance.natAbs := by
      have h := max_side_identity s
      have hu := unit s (by simp)
      simp only [List.length_cons, len] at hp
      omega
    have lo' (t) (hm : t ∈ ss) := lo t (by simp [hm])
    have unit' (t) (hm : t ∈ ss) := unit t (by simp [hm])
    have ⟨b₁, b₂⟩ := unit_limits ss lo' unit'
    have size := path.length_eq
    have rem := path.offset_count (hl.filter _)
    have all := (CoverPath.step (List.mem_flatMap.mpr ⟨k, hk, List.mem_flatMap.mpr
      ⟨rest, hr, hs⟩⟩) path).offset_count hn
    simp only [List.flatMap_cons, List.length_append, hp, List.length_cons, len, rem] at all
    have count : later.length - k = (ss.flatMap Split.points).length := by omega
    have spend : absSum (s :: ss) = s.imbalance.natAbs + absSum ss := rfl
    rw [coverUnits, List.any_eq_true]
    refine ⟨k, hk, ?_⟩
    simp only [cost, spend, Nat.add_sub_cancel_left, count, possible, decide_eq_true_eq,
      Bool.and_eq_true]
    exact ⟨⟨by omega, by omega, by omega⟩, List.any_eq_true.mpr
      ⟨rest, hr, List.any_eq_true.mpr ⟨s, hs, by simpa using ih (hl.filter _) lo' unit' _ ht⟩⟩⟩

private def test (n : ℕ) (ss : List Split) : Bool :=
  (ss.countP (fun t => t.imbalance != 0) != 1) && assign15 ss (offsets n) [] 0

private def checkSecond (n modulus residue : ℕ) (s : Split) : Bool :=
  match (List.range' 2 14).filter (fun x => !s.points.contains x) with
  | [] => false
  | a :: later => (splits n 6 a later).any fun t =>
      ((s.points.sum + 3 * t.points.sum) % modulus == residue) &&
        cover15 n 2 (later.filter fun x => !t.points.contains x) (test n ∘ (s :: t :: ·))

/-- Split a coarse shard by a residue of the first two groups' offset sums. -/
def hasWitness15InPairResidue (n size b modulus residue : ℕ) : Bool :=
  ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2)).any fun tail =>
    (splitsOfRest n 1 (b :: tail)).any (checkSecond n modulus residue)

/-- Every first pair belongs to one residue, and the final group is determined by its offsets. -/
theorem hasWitness15InFirstGroup_eq_false_of_pairResidues {n size b modulus : ℕ}
    (positive : 0 < modulus)
    (h : ∀ residue < modulus, hasWitness15InPairResidue n size b modulus residue = false) :
    hasWitness15InFirstGroup n size b = false := by
  apply List.any_eq_false.mpr
  intro tail ht found
  obtain ⟨s, hs, hw⟩ := List.any_eq_true.mp found
  let unused := (List.range' 2 14).filter (fun x => !s.points.contains x)
  have hn : unused.Nodup := List.Nodup.filter _ List.nodup_range'
  have fast := cover15_complete n 3 hn _ hw
  have optimized : cover15 n 3 unused (test n ∘ (s :: ·)) = true :=
    cover15_mono (fun ts hts => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp hts).1,
        assign15_complete (s :: ts) _ [] 0 (Bool.and_eq_true_iff.mp hts).2⟩) fast
  change cover15 n 3 unused _ = true at optimized
  cases hu : unused with
  | nil => simp [hu, cover15] at optimized
  | cons a later =>
    rw [hu, cover15] at optimized
    obtain ⟨t, ht', htrace⟩ := List.any_eq_true.mp optimized
    let r := (s.points.sum + 3 * t.points.sum) % modulus
    have yes : hasWitness15InPairResidue n size b modulus r = true := by
      apply List.any_eq_true.mpr
      refine ⟨tail, ht, List.any_eq_true.mpr ⟨s, hs, ?_⟩⟩
      unfold checkSecond
      rw [show (List.range' 2 14).filter (fun x => !s.points.contains x) = a :: later from hu]
      exact List.any_eq_true.mpr ⟨t, ht', Bool.and_eq_true_iff.mpr
        ⟨beq_self_eq_true _, htrace⟩⟩
    rw [h r (Nat.mod_lt _ positive)] at yes
    exact Bool.noConfusion yes

private def checkUnitTails (n b : ℕ) (tails : List (List ℕ))
    (test : List Split → Bool) : Bool :=
  tails.any fun tail =>
    (splitsOfRest n 1 (b :: tail)).any fun s =>
      let cost := s.imbalance.natAbs
      let unused := (List.range' 2 14).filter (fun x => !s.points.contains x)
      decide (cost ≤ 1) && possible 3 unused.length (3 - cost) &&
        coverUnits n 3 unused (3 - cost) (fun ss => test (s :: ss))

/-- Check a first-group shard using the unit-imbalance budget in each remaining prefix. -/
def hasWitness15InUnitGroup (n size b : ℕ) : Bool :=
  checkUnitTails n b ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2))
    (fun ss => assign15 ss (offsets n) [] 0)

/-- The unit-imbalance checker retains every witness in the original coarse shard. -/
theorem reject15_of_unitGroup {n size b : ℕ} (hn : 6 ≤ n) (hb : b ∈ List.range' 2 14)
    (reject : hasWitness15InUnitGroup n size b = false) :
    hasWitness15InFirstGroup n size b = false := by
  apply List.any_eq_false.mpr
  intro tail ht hit
  obtain ⟨s, hs, ht'⟩ := List.any_eq_true.mp hit
  let later := List.range' 2 14
  let unused := later.filter (fun x => !s.points.contains x)
  have hl : later.Nodup := List.nodup_range'
  have hu : unused.Nodup := hl.filter _
  obtain ⟨ss, hperm, hbal, hpath, htest⟩ :=
    cover15_data hu (cover15_complete n 3 hu _ ht')
  have part : b :: tail <+ later := by
    have hbr := List.mem_range'_1.mp hb
    have pre : later = List.range' 2 (b - 2) ++ b :: List.range' (b + 1) (15 - b) := by
      change List.range' 2 14 = _
      calc
        List.range' 2 14 = List.range' 2 ((b - 2) + (15 - b + 1)) := by
          rw [show (b - 2) + (15 - b + 1) = 14 by omega]
        _ = _ := by rw [← List.range'_append_1, show 2 + (b - 2) = b by omega]; rfl
    rw [pre]
    exact ((List.mem_sublistsLen.mp ht).1.cons_cons b).trans (List.sublist_append_right ..)
  obtain ⟨hp, hbalance⟩ := split_data (hl.sublist part) hs
  have filterEq : later.filter s.points.contains = b :: tail := by
    apply filter_eq_of_sublist hl part
    intro x hx
    have hx' : x ∈ List.range' 2 14 := hx
    have xne : x ≠ 1 := by have := List.mem_range'_1.mp hx'; omega
    simp [hp.mem_iff, xne]
  have all : ((s :: ss).flatMap Split.points).Perm (offsets 15) := by
    rw [List.flatMap_cons]
    apply (hp.append hperm).trans
    rw [← filterEq]
    exact (List.filter_append_perm s.points.contains later).cons 1
  have bal (t : Split) (hm : t ∈ s :: ss) :
      shiftedSum n t.plus = shiftedSum n t.minus := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbalance
    · exact hbal _ hm
  have belongs (t : Split) (hm : t ∈ s :: ss) :
      t.points <+ (s :: ss).flatMap Split.points := by
    obtain ⟨pre, post, eq⟩ := List.append_of_mem hm
    rw [eq, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)
  have nd (t : Split) (hm : t ∈ s :: ss) : t.points.Nodup :=
    (all.symm.nodup List.nodup_range').sublist (belongs t hm)
  have ne (t : Split) (hm : t ∈ s :: ss) : t.points ≠ [] := by
    rcases List.mem_cons.mp hm with rfl | hm
    · intro eq
      have h := hp.length_eq
      simp [eq] at h
    · exact hpath.nonempty_points _ hm
  have lo (t : Split) (hm : t ∈ s :: ss) : 2 ≤ max t.plus.length t.minus.length :=
    max_side_ge_two (by omega) t (nd t hm) (ne t hm) (bal t hm)
  have good := Bool.and_eq_true_iff.mp htest
  have budget : absSum (s :: ss) = 3 :=
    budget_three (by omega) all bal (bne_iff_ne.mp good.1)
  have high := largest_sides (ss := s :: ss) (by simp [hpath.length_eq]) all.length_eq budget lo
  have unit (t : Split) (hm : t ∈ s :: ss) : t.imbalance.natAbs ≤ 1 := by
    refine units_of_max hn t (high t hm) (nd t hm) (ne t hm) (fun x hx => ?_) (bal t hm)
    have mem := all.mem_iff.mp ((belongs t hm).subset hx)
    rw [offsets, List.mem_range'_1] at mem
    omega
  have lo' (t : Split) (hm : t ∈ ss) := lo t (List.mem_cons_of_mem s hm)
  have unit' (t : Split) (hm : t ∈ ss) := unit t (List.mem_cons_of_mem s hm)
  have limits := unit_limits ss lo' unit'
  have can := coverUnits_of_path hpath hu lo' unit'
    (fun ts => assign15 (s :: ts) (offsets n) [] 0)
    (assign15_complete _ _ _ _ good.2)
  change s.imbalance.natAbs + absSum ss = 3 at budget
  have rem : 3 - s.imbalance.natAbs = absSum ss := by omega
  have hp' : possible 3 unused.length (absSum ss) = true := by
    simpa [possible, hpath.length_eq, hperm.length_eq] using limits
  have yes : hasWitness15InUnitGroup n size b = true := List.any_eq_true.mpr
    ⟨tail, ht, List.any_eq_true.mpr ⟨s, hs, by
      change decide (s.imbalance.natAbs ≤ 1) && possible 3 unused.length (3 - s.imbalance.natAbs) &&
        coverUnits n 3 unused (3 - s.imbalance.natAbs) _ = true
      rw [rem, hp', can]
      simp [unit s (List.mem_cons_self ..)]⟩⟩
  rw [reject] at yes
  contradiction

private theorem coverUnits_mono {n fuel budget : ℕ} {unused : List ℕ}
    {p q : List Split → Bool} (h : ∀ ss, p ss = true → q ss = true) :
    coverUnits n fuel unused budget p = true → coverUnits n fuel unused budget q = true := by
  induction fuel generalizing unused budget p q with
  | zero =>
    simp only [coverUnits, Bool.and_eq_true]
    exact fun ⟨base, hp⟩ => ⟨base, h [] hp⟩
  | succ fuel ih =>
    cases unused with
    | nil => simp [coverUnits]
    | cons a later =>
      cases fuel with
      | zero =>
        simp only [coverUnits, List.any_eq_true, Bool.and_eq_true]
        exact fun ⟨s, hs, cost, hp⟩ => ⟨s, hs, cost, h [s] hp⟩
      | succ fuel =>
        simp only [coverUnits, List.any_eq_true, Bool.and_eq_true]
        rintro ⟨k, hk, ok, rest, hr, s, hs, cost, hit⟩
        exact ⟨k, hk, ok, rest, hr, s, hs, cost, ih (fun ts => h (s :: ts)) hit⟩

/-- Check a listed batch of first-group tails independently. -/
def hasWitness15InUnitTails (n b : ℕ) (tails : List (List ℕ)) : Bool :=
  checkUnitTails n b tails (fun ss => assign15 ss (offsets n) [] 0)

/-- Negative checks on batches covering all first-group tails reject the coarse shard. -/
theorem reject15_of_unitTailBatches {n size b : ℕ} (hn : 6 ≤ n)
    (hb : b ∈ List.range' 2 14) (batches : List (List (List ℕ)))
    (covers : batches.flatten = (List.range' (b + 1) (15 - b)).sublistsLen (size - 2))
    (checks : ∀ tails ∈ batches, hasWitness15InUnitTails n b tails = false) :
    hasWitness15InFirstGroup n size b = false := by
  apply reject15_of_unitGroup hn hb
  unfold hasWitness15InUnitGroup checkUnitTails
  rw [← covers]
  apply List.any_eq_false.mpr
  intro tail ht
  obtain ⟨tails, hbatch, ht⟩ := List.mem_flatten.mp ht
  exact List.any_eq_false.mp (checks tails hbatch) tail ht

private def listedCover (known : List (List (List ℕ × List ℕ))) (ss : List Split) : Bool :=
  (known.contains (ss.map fun s => (s.plus, s.minus)))

/-- Search for a unit cover outside the supplied list of signed groups. -/
def hasUnlisted15UnitCover (n size b : ℕ) (known : List (List (List ℕ × List ℕ))) : Bool :=
  checkUnitTails n b ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2))
    (fun ss => !listedCover known ss)

/-- Try a selected list of first signed weights for one cover. -/
def hasWitness15WithFirstWeights (n : ℕ) (gs : List (List ℕ × List ℕ))
    (weights : List ℤ) : Bool :=
  match gs.map (fun (p, q) => Split.mk p q) with
  | [] => false
  | s :: rest =>
    weights.any fun w =>
      assign15 rest ((offsets n).erase w.natAbs) [(s, w)] (s.imbalance * w)

/-- Every checked cover fails when its possible first weights all fail. -/
theorem reject15_of_unitCovers {n size b : ℕ} (hn : 6 ≤ n) (hb : b ∈ List.range' 2 14)
    (known : List (List (List ℕ × List ℕ)))
    (complete : hasUnlisted15UnitCover n size b known = false)
    (reject : ∀ gs ∈ known, ∀ k ∈ offsets n,
      hasWitness15WithFirstWeights n gs [(k : ℤ), -(k : ℤ)] = false) :
    hasWitness15InFirstGroup n size b = false := by
  apply reject15_of_unitGroup hn hb
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨tail, ht, yes⟩ := List.any_eq_true.mp hit
  obtain ⟨s, hs, yes⟩ := List.any_eq_true.mp yes
  have ok := (Bool.and_eq_true_iff.mp yes).1
  have outside := List.any_eq_false.mp (Bool.eq_false_iff.mpr (List.any_eq_false.mp complete tail ht)) s hs
  have covers := (Bool.and_eq_true_iff.mp yes).2
  have outside' : coverUnits n 3 ((List.range' 2 14).filter fun x => !s.points.contains x)
      (3 - s.imbalance.natAbs) (fun ss => !listedCover known (s :: ss)) = false := by
    simpa only [ok, Bool.true_and] using Bool.eq_false_iff.mpr outside
  have excluded (ss : List Split) (test : assign15 (s :: ss) (offsets n) [] 0 = true) :
      (!listedCover known (s :: ss)) = true := by
    by_cases mem : (s :: ss).map (fun t => (t.plus, t.minus)) ∈ known
    · exfalso
      rw [assign15, List.any_eq_true] at test
      obtain ⟨w, hw, pass⟩ := test
      have signed : ∃ k ∈ offsets n, w ∈ [(k : ℤ), -(k : ℤ)] := by
        have notZero : 0 ∉ offsets n := by simp [offsets, List.mem_range'_1]
        have zero : (if s.imbalance == 1 then -(0 : ℤ) else 0) = 0 := by
          split <;> simp
        unfold choices at hw
        split at hw
        · exact List.mem_flatMap.mp hw
        · dsimp only at hw
          rw [zero] at hw
          simp [notZero] at hw
          simpa using hw.2
      obtain ⟨k, hk, hw⟩ := signed
      have no := reject _ mem k hk
      have roundTrip (ts : List Split) :
          (ts.map fun t => (t.plus, t.minus)).map (fun (p, q) => Split.mk p q) = ts := by
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          cases t
          simp [ih]
      simp only [hasWitness15WithFirstWeights, roundTrip] at no
      have yes := (Bool.and_eq_true_iff.mp pass).2
      simp only [zero_add] at yes
      exact List.any_eq_false.mp no w hw yes
    · have no : listedCover known (s :: ss) = false :=
        Bool.eq_false_iff.mpr (fun h => mem (List.contains_iff_mem.mp h))
      simp [no]
  have bad := coverUnits_mono excluded covers
  rw [outside'] at bad
  exact Bool.noConfusion bad

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
