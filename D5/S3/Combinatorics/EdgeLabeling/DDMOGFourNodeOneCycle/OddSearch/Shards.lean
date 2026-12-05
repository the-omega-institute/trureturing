/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Shards
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderSix/Certificate.check15_orderSix
   digest: Completeness of the length-fifteen split by first-group size and second offset. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Checker

/-! A check by independent residue classes of the first balanced group. -/

set_option autoImplicit false

open scoped List

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Restrict the choice of the first group by the sum of its offsets. -/
def hasWitnessInResidue (n L modulus residue : ℕ) : Bool :=
  let table := splitTable n L
  match offsets L with
  | [] => false
  | a :: later =>
    (table[a - 1]?.getD []).any fun s =>
      (s.points.sum % modulus == residue) && s.points.all (a :: later).contains &&
        coverAny table 3 (later.filter fun x => !s.points.contains x) (fun tail =>
          let ss := s :: tail
          (ss.countP (fun t => t.imbalance != 0) != 1) && assign L ss (offsets n) [] 0)

/-- Independent residue checks imply the unrestricted rejection. -/
theorem hasWitness_eq_false_of_residues {n L modulus : ℕ} (pos : 0 < modulus)
    (h : ∀ i < modulus, hasWitnessInResidue n L modulus i = false) :
    hasWitness n L = false := by
  unfold hasWitness
  cases he : offsets L with
  | nil => rfl
  | cons a later =>
    rw [coverAny]
    apply List.any_eq_false.mpr
    intro s hs
    have reject := h (s.points.sum % modulus) (Nat.mod_lt _ pos)
    simp only [hasWitnessInResidue, he] at reject
    have blocked := List.any_eq_false.mp reject s hs
    simpa only [beq_self_eq_true, Bool.true_and, Function.comp_def, Bool.and_assoc] using blocked

-- Form candidate groups from the remaining offsets at each search node.
def localCoverAny (n L : ℕ) : ℕ → List ℕ → (List Split → Bool) → Bool
  | 0, unused, test => unused.isEmpty && test []
  | _ + 1, [], _ => false
  | fuel + 1, a :: later, test =>
    (splits n (L - 9) a later).any fun s =>
      localCoverAny n L fuel (later.filter fun x => !s.points.contains x) (test ∘ (s :: ·))

private theorem sublist_of_common_nodup {xs ys zs : List ℕ}
    (hx : xs <+ zs) (hy : ys <+ zs) (hn : zs.Nodup) (hxy : xs ⊆ ys) : xs <+ ys := by
  induction hy generalizing xs with
  | slnil => exact hx
  | @cons a ys zs hy ih =>
    have hna := (List.nodup_cons.mp hn).1
    refine ih ?_ (List.nodup_cons.mp hn).2 hxy
    cases hx with
    | cons _ hx => exact hx
    | cons_cons _ hx => exact False.elim (hna (hy.subset (hxy (by simp))))
  | @cons_cons a ys zs hy ih =>
    cases hx with
    | cons _ hx =>
      apply (ih hx (List.nodup_cons.mp hn).2 ?_).cons
      intro x hm
      rcases List.mem_cons.mp (hxy hm) with rfl | h
      · exact False.elim ((List.nodup_cons.mp hn).1 (hx.subset hm))
      · exact h
    | cons_cons _ hx =>
      apply (ih hx (List.nodup_cons.mp hn).2 ?_).cons_cons
      intro x hm
      rcases List.mem_cons.mp (hxy (List.mem_cons_of_mem _ hm)) with rfl | h
      · exact False.elim ((List.nodup_cons.mp hn).1 (hx.subset hm))
      · exact h

private theorem rest_mem {n a : ℕ} {rest : List ℕ} {s : Split}
    (hs : s ∈ splitsOfRest n a rest) : ∀ x ∈ rest, x ∈ s.points := by
  unfold splitsOfRest at hs
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hs
  simp only [Bool.cond_eq_ite] at hp
  split at hp
  · cases hp
    intro x hx
    by_cases h : x ∈ p <;> simp [Split.points, h, hx]
  · contradiction

private theorem localCoverAny_complete (n L : ℕ) (fuel : ℕ) {xs : List ℕ}
    (hx : xs <+ offsets L) (test : List Split → Bool)
    (h : coverAny (splitTable n L) fuel xs test = true) :
    localCoverAny n L fuel xs test = true := by
  induction fuel generalizing xs test with
  | zero => exact h
  | succ fuel ih =>
    cases xs with
    | nil => exact h
    | cons a later =>
      rw [coverAny, List.any_eq_true] at h
      obtain ⟨s, hs, hw⟩ := h
      obtain ⟨hall, ht⟩ := Bool.and_eq_true_iff.mp hw
      have ha : a ∈ offsets L := hx.subset (by simp)
      have hb := List.mem_range'_1.mp ha
      have he : (offsets L)[a - 1]? = some a := by
        rw [offsets, List.getElem?_range' (by omega)]
        congr 1
        omega
      simp only [splitTable, List.getElem?_map, he, Option.map_some, Option.getD_some] at hs
      obtain ⟨size, hsize, hs⟩ := List.mem_flatMap.mp (show s ∈
        (List.range' 2 (L - 9 - 2)).flatMap (fun size =>
          (((offsets L).drop a).sublistsLen size).flatMap (splitsOfRest n a)) from hs)
      obtain ⟨rest, hrest, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨hr, hlen⟩ := List.mem_sublistsLen.mp hrest
      have hnodup : (offsets L).Nodup := List.nodup_range'
      have hrd := hr.trans (List.drop_sublist _ _)
      have hra : a ∉ rest := by
        intro hm
        have hma := hr.subset hm
        rw [offsets, List.drop_range', List.mem_range'_1] at hma
        omega
      have hsubset : rest ⊆ later := by
        intro x hm
        have hm' := List.all_eq_true.mp hall x (rest_mem hs x hm)
        simp only [List.contains_iff_mem] at hm'
        exact (List.mem_cons.mp hm').resolve_left (fun e => hra (e ▸ hm))
      have hrl : rest <+ later :=
        sublist_of_common_nodup hrd (hx.tail.trans (List.tail_sublist _)) hnodup hsubset
      rw [localCoverAny, List.any_eq_true]
      refine ⟨s, List.mem_flatMap.mpr ⟨size, hsize,
        List.mem_flatMap.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hrl, hlen⟩, hs⟩⟩, ih ?_ _ ht⟩
      exact List.filter_sublist.trans ((List.sublist_cons_self _ _).trans hx)

private def test15 (n : ℕ) (ss : List Split) : Bool :=
  (ss.countP (fun s => s.imbalance != 0) != 1) && assign 15 ss (offsets n) [] 0

/-- Check first groups with a given size and a given second-smallest offset. -/
def hasWitness15InFirstGroup (n size b : ℕ) : Bool :=
  ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2)).any fun tail =>
    (splitsOfRest n 1 (b :: tail)).any fun s =>
      localCoverAny n 15 3 ((List.range' 2 14).filter fun x => !s.points.contains x)
        (test15 n ∘ (s :: ·))

/-- The first group has size from three through six and has a second-smallest offset. -/
theorem hasWitness15_eq_false_of_firstGroups {n : ℕ}
    (h : ∀ size ∈ List.range' 3 4, ∀ b ∈ List.range' 2 14,
      hasWitness15InFirstGroup n size b = false) : hasWitness n 15 = false := by
  by_contra! neq
  have found : hasWitness n 15 = true := Bool.eq_true_of_ne_false neq
  unfold hasWitness at found
  have localCheck := localCoverAny_complete n 15 4 (List.Sublist.refl _) (test15 n) found
  change (splits n 6 1 (List.range' 2 14)).any _ = true at localCheck
  obtain ⟨s, hs, ht⟩ := List.any_eq_true.mp localCheck
  obtain ⟨k, hk, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨rest, hrest, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hr, hlen⟩ := List.mem_sublistsLen.mp hrest
  have hk' := List.mem_range'_1.mp hk
  cases rest with
  | nil => simp at hlen; omega
  | cons b tail =>
    have hb := hr.subset (List.mem_cons_self ..)
    have hb' := List.mem_range'_1.mp hb
    have hshape : List.range' 2 14 =
        List.range' 2 (b - 2) ++ b :: List.range' (b + 1) (15 - b) := by
      have start : 2 + (b - 2) = b := by omega
      have len : (b - 2) + (15 - b + 1) = 14 := by omega
      calc
        List.range' 2 14 = List.range' 2 ((b - 2) + (15 - b + 1)) := by rw [len]
        _ = _ := by rw [← List.range'_append_1, start]; rfl
    have hsorted := (List.pairwise_lt_range' (s := 2) (n := 14)).sublist hr
    have hn (x : ℕ) (hx : x ∈ b :: tail) : x ∉ List.range' 2 (b - 2) := by
      have ge : b ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsorted).1 x hx).le
      simp only [List.mem_range'_1]
      omega
    rw [hshape] at hr
    have htail := List.cons_sublist_cons.mp (List.Sublist.of_sublist_append_right hn hr)
    have hz := h (k + 1) (List.mem_range'_1.mpr (by omega)) b hb
    have htail' : tail ∈ (List.range' (b + 1) (15 - b)).sublistsLen (k + 1 - 2) := by
      exact List.mem_sublistsLen.mpr ⟨htail, by simp at hlen; omega⟩
    exact (List.any_eq_false.mp hz) _ htail' (List.any_eq_true.mpr ⟨s, hs, ht⟩)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
