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
