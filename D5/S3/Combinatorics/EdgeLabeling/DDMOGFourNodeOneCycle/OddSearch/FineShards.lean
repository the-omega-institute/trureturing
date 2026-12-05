import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards

/-! A length-fifteen certificate can fix the complete first group before
checking its possible signs and the remaining three groups. -/

set_option autoImplicit false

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
  unfold splitsOfRest at hs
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

-- The two sign lists exhaust the offsets with multiplicity.
private theorem split_data {n a : ℕ} {rest : List ℕ} {s : Split}
    (hn : rest.Nodup) (hs : s ∈ splitsOfRest n a rest) :
    s.points.Perm (a :: rest) ∧ shiftedSum n s.plus = shiftedSum n s.minus := by
  unfold splitsOfRest at hs
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  simp only [Bool.cond_eq_ite] at eq
  split at eq
  · rename_i h
    cases eq
    have hsub := List.mem_sublists.mp hp
    have hp' : rest.filter p.contains = p :=
      (hsub.filter_eq (fun x => p.contains x)
        (fun x => List.contains_iff_mem) hn).symm
    refine ⟨?_, beq_iff_eq.mp h⟩
    change (a :: (p ++ rest.filter (fun x => !p.contains x))).Perm (a :: rest)
    rw [← hp']
    exact (List.filter_append_perm p.contains rest).cons a
  · contradiction

private theorem cover15_data {n fuel : ℕ} {unused : List ℕ} (hn : unused.Nodup)
    {test : List Split → Bool} (hit : cover15 n fuel unused test = true) :
    ∃ ss, (ss.flatMap Split.points).Perm unused ∧
      (∀ s ∈ ss, shiftedSum n s.plus = shiftedSum n s.minus) ∧ test ss = true := by
  induction fuel generalizing unused test with
  | zero =>
    exact ⟨[], by simpa using (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hit).1).symm,
      by simp, (Bool.and_eq_true_iff.mp hit).2⟩
  | succ fuel ih =>
    cases unused with
    | nil => simp [cover15] at hit
    | cons a later =>
      obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hn
      cases fuel with
      | zero =>
        obtain ⟨s, hs, ht⟩ := List.any_eq_true.mp hit
        obtain ⟨hp, hb⟩ := split_data hnl hs
        exact ⟨[s], by simpa using hp, by simpa using hb, ht⟩
      | succ fuel =>
        obtain ⟨s, hs, ht⟩ := List.any_eq_true.mp hit
        obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨rest, hr, hs⟩ := List.mem_flatMap.mp hs
        have sub := (List.mem_sublistsLen.mp hr).1
        obtain ⟨hp, hb⟩ := split_data (hnl.sublist sub) hs
        obtain ⟨ss, hperm, hbal, htest⟩ := ih (hnl.filter _) ht
        refine ⟨s :: ss, ?_, ?_, htest⟩
        · have hf : (later.filter s.points.contains) = rest := by
            apply sub.filter_eq
            · intro x hx
              have hm : x ∈ s.points ↔ x ∈ a :: rest := hp.mem_iff
              simpa [List.contains_iff_mem, hm, show x ≠ a from fun e => hna (e ▸ hx)]
            · exact hnl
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
        simp only [smaller, larger, h, if_true, if_false, Split.imbalance] <;> omega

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

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
