/- GID: D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DesignatedSummandRotation/MarkedPartitionDecomposition
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Three Young diagrams, a runner index and distinct multiples of three. -/

import Lean.Elab.Tactic.Omega
import D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.FiniteBetaSets
import D5.S3.Combinatorics.Partitions.DesignatedSummands
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Ring

/-! Hao's marked-partition bijection (arXiv:2103.02135v1, Lemma 3.1 and
equation (3.1)) with a fixed two-runner abacus. Halving the parts of the
three even partitions gives Young diagrams for Yaqubi and Mirzavaziri's
Problem 6.5 (arXiv:2611.05623v2). -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.DesignatedSummandRotation

namespace MarkedTupleMultiplicitySplit

-- The first mark sends every copy to the ordinary partition.
private def movedCopies (index : Nat) : Nat :=
  if index = 0 then 0 else index + 1

private def markIndex (b : Nat) : Nat :=
  if b = 0 then 0 else b - 1

private theorem movedCopies_le {m : Nat} (j : Fin m) : movedCopies j.val ≤ m := by
  have hj := j.isLt
  by_cases h : j.val = 0 <;> simp [movedCopies, h]

private theorem movedCopies_ne_one (index : Nat) : movedCopies index ≠ 1 := by
  by_cases h : index = 0 <;> simp [movedCopies, h]

private theorem markIndex_lt {b m : Nat} (hm : m ≠ 0) (hb : b ≤ m) :
    markIndex b < m := by
  by_cases h : b = 0 <;> simp [markIndex, h] <;> omega

private theorem markIndex_movedCopies (index : Nat) : markIndex (movedCopies index) = index := by
  by_cases h : index = 0
  · subst index
    rfl
  · simp only [movedCopies, markIndex, ite_eq_right h, ite_eq_right (Nat.add_one_ne_zero index),
      Nat.add_sub_cancel]

private theorem movedCopies_markIndex (b : Nat) (hb : b ≠ 1) :
    movedCopies (markIndex b) = b := by
  by_cases h : b = 0
  · simp [markIndex, movedCopies, h]
  · have hi : b - 1 ≠ 0 := by omega
    simp only [markIndex, movedCopies, ite_eq_right h, ite_eq_right hi]
    omega

private def splitPresent (m b : Nat) : Nat × Nat × Fin 2 :=
  (m - b, (b - 3 * (b % 2)) / 2, ⟨b % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)

private theorem pairs_and_triple (b : Nat) (hb : b ≠ 1) :
    2 * ((b - 3 * (b % 2)) / 2) + 3 * (b % 2) = b := by
  have hmod : b % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
  by_cases h : b % 2 = 0
  · rw [h]
    omega
  · have hv : b % 2 = 1 := by omega
    have hge : 3 ≤ b := by omega
    rw [hv]
    omega

private theorem splitPresent_combine (a u : Nat) (v : Fin 2) :
    splitPresent (a + (2 * u + 3 * v.val)) (2 * u + 3 * v.val) = (a, u, v) := by
  have hv := v.isLt
  have hmod : (2 * u + 3 * v.val) % 2 = v.val := by omega
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext hmod))
  · exact Nat.add_sub_cancel a (2 * u + 3 * v.val)
  · change (2 * u + 3 * v.val - 3 * ((2 * u + 3 * v.val) % 2)) / 2 = u
    rw [hmod]
    omega

private def encode : Option (Σ m : Nat, Fin m) → Nat × Nat × Fin 2
  | none => (0, 0, 0)
  | some ⟨m, j⟩ => splitPresent m (movedCopies j.val)

private def decode : Nat × Nat × Fin 2 → Option (Σ m : Nat, Fin m)
  | (a, u, v) =>
    let b := 2 * u + 3 * v.val
    let m := a + b
    if hm : m = 0 then none
    else some ⟨m, ⟨markIndex b, markIndex_lt hm (Nat.le_add_left b a)⟩⟩

private theorem marked_eq {m n : Nat} {j : Fin m} {k : Fin n}
    (hm : m = n) (hj : j.val = k.val) :
    (⟨m, j⟩ : Σ m : Nat, Fin m) = ⟨n, k⟩ := by
  subst n
  exact congrArg (fun i : Fin m => (⟨m, i⟩ : Σ m : Nat, Fin m)) (Fin.ext hj)

private theorem decode_encode : Function.LeftInverse decode encode := by
  intro x
  rcases x with _ | ⟨m, j⟩
  · rfl
  · let b := movedCopies j.val
    let u := (b - 3 * (b % 2)) / 2
    let v : Fin 2 := ⟨b % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
    have hb : b ≤ m := movedCopies_le j
    have hsplit : 2 * u + 3 * v.val = b :=
      pairs_and_triple b (movedCopies_ne_one j.val)
    have htotal : m - b + (2 * u + 3 * v.val) = m := by
      rw [hsplit, Nat.sub_add_cancel hb]
    have hpos : m - b + (2 * u + 3 * v.val) ≠ 0 := by
      rw [htotal]
      have hj := j.isLt
      omega
    change decode (m - b, u, v) = some ⟨m, j⟩
    simp only [decode, dite_eq_right hpos]
    apply congrArg some
    apply marked_eq htotal
    change markIndex (2 * u + 3 * v.val) = j.val
    rw [hsplit]
    exact markIndex_movedCopies j.val

private theorem encode_decode : Function.RightInverse decode encode := by
  rintro ⟨a, u, v⟩
  by_cases hm : a + (2 * u + 3 * v.val) = 0
  · have ha : a = 0 := by omega
    have hu : u = 0 := by omega
    have hv : v = 0 := by
      apply Fin.ext
      change v.val = 0
      omega
    subst a
    subst u
    subst v
    rfl
  · have hb : 2 * u + 3 * v.val ≠ 1 := by omega
    simp only [decode, dite_eq_right hm, encode]
    rw [movedCopies_markIndex _ hb]
    exact splitPresent_combine a u v

/-- For a fixed positive part length `d`, split a marked multiplicity into copies
of `d` in the ordinary partition, `2 * d` in the even partition, and `3 * d` in
the partition into distinct multiples of three. -/
private def multiplicitySplit : Option (Σ m : Nat, Fin m) ≃ Nat × Nat × Fin 2 where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

private theorem multiplicitySplit_none : multiplicitySplit none = (0, 0, 0) := rfl

/-- The original number of copies, with zero copies at an absent length. -/
private def multiplicity : Option (Σ m : Nat, Fin m) → Nat
  | none => 0
  | some ⟨m, _⟩ => m

/-- Splitting copies into parts of length `d`, `2 * d`, and `3 * d`
preserves their total multiplicity in units of `d`. -/
private theorem multiplicitySplit_preserves (x : Option (Σ m : Nat, Fin m)) :
    multiplicity x = (multiplicitySplit x).1 + 2 * (multiplicitySplit x).2.1 +
      3 * (multiplicitySplit x).2.2.val := by
  rcases x with _ | ⟨m, j⟩
  · rfl
  · let b := movedCopies j.val
    have hb : b ≤ m := movedCopies_le j
    have hsplit := pairs_and_triple b (movedCopies_ne_one j.val)
    change m = (m - b) + 2 * ((b - 3 * (b % 2)) / 2) + 3 * (b % 2)
    rw [Nat.add_assoc, hsplit, Nat.sub_add_cancel hb]

end MarkedTupleMultiplicitySplit

namespace MarkedTupleHaoSplit

open D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedPartition)
open MarkedTupleMultiplicitySplit
  (multiplicity multiplicitySplit multiplicitySplit_none multiplicitySplit_preserves)
open scoped BigOperators

noncomputable section

private structure SplitPartitions (N : ℕ) where
  ordinarySize : ℕ
  evenSize : ℕ
  tripleSize : ℕ
  ordinary : Nat.Partition ordinarySize
  even : Nat.Partition evenSize
  triple : Nat.Partition tripleSize
  even_dvd : ∀ j ∈ even.parts, 2 ∣ j
  triple_dvd : ∀ j ∈ triple.parts, 3 ∣ j
  triple_nodup : triple.parts.Nodup
  total : ordinarySize + evenSize + tripleSize = N

private abbrev LocalMark := Option (Σ m : ℕ, Fin m)
private abbrev SplitCount := ℕ × ℕ × Fin 2
private abbrev PackedCounts := ℕ →₀ SplitCount

private def markedLookup {N : ℕ} (x : MarkedPartition N) (d : ℕ) : LocalMark :=
  if hd : d ∈ x.1.parts.toFinset then
    some ⟨x.1.parts.count d, x.2 ⟨d, hd⟩⟩
  else none

private theorem markedLookup_multiplicity {N : ℕ} (x : MarkedPartition N) (d : ℕ) :
    multiplicity (markedLookup x d) = x.1.parts.count d := by
  by_cases hd : d ∈ x.1.parts.toFinset
  · rw [markedLookup, dite_eq_left hd]
    rfl
  · have hz : x.1.parts.count d = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hm => hd (Multiset.mem_toFinset.mpr hm))
    rw [markedLookup, dite_eq_right hd, hz]
    rfl

private theorem markedLookup_injective (N : ℕ) :
    Function.Injective (markedLookup (N := N)) := by
  unfold MarkedPartition
  rintro ⟨p, mark⟩ ⟨q, mark'⟩ h
  have hp : p = q := by
    apply Nat.Partition.ext
    apply Multiset.ext'
    intro d
    calc
      p.parts.count d = multiplicity (markedLookup ⟨p, mark⟩ d) :=
        (markedLookup_multiplicity (N := N) ⟨p, mark⟩ d).symm
      _ = multiplicity (markedLookup ⟨q, mark'⟩ d) :=
        congrArg multiplicity (congrFun h d)
      _ = q.parts.count d := markedLookup_multiplicity (N := N) ⟨q, mark'⟩ d
  subst q
  congr 1
  funext i
  have hi := congrFun h i.val
  simp only [markedLookup, dite_eq_left i.property] at hi
  exact Fin.ext (congrArg (fun z : Σ m : ℕ, Fin m => z.2.val)
    (Option.some_injective _ hi))

private def markOf (z : LocalMark) {m : ℕ}
    (h : multiplicity z = m) (hm : 0 < m) : Fin m := by
  rcases z with _ | ⟨n, j⟩
  · change 0 = m at h
    exact False.elim (by omega)
  · exact Fin.cast h j

private theorem some_markOf (z : LocalMark) {m : ℕ}
    (h : multiplicity z = m) (hm : 0 < m) :
    some (⟨m, markOf z h hm⟩ : Σ n : ℕ, Fin n) = z := by
  rcases z with _ | ⟨n, j⟩
  · change 0 = m at h
    omega
  · change n = m at h
    subst m
    rfl

private theorem eq_none_of_multiplicity_zero (z : LocalMark)
    (h : multiplicity z = 0) : z = none := by
  rcases z with _ | ⟨m, j⟩
  · rfl
  · change m = 0 at h
    subst m
    exact Fin.elim0 j

private def ofLookup {N : ℕ} (p : Nat.Partition N) (f : ℕ → LocalMark)
    (h : ∀ d, multiplicity (f d) = p.parts.count d) : MarkedPartition N :=
  ⟨p, fun i => markOf (f i.val) (h i.val)
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property))⟩

private theorem markedLookup_ofLookup {N : ℕ} (p : Nat.Partition N)
    (f : ℕ → LocalMark) (h : ∀ d, multiplicity (f d) = p.parts.count d) (d : ℕ) :
    markedLookup (ofLookup p f h) d = f d := by
  by_cases hd : d ∈ (ofLookup p f h).1.parts.toFinset
  · rw [markedLookup, dite_eq_left hd]
    exact some_markOf (f d) (h d) (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hd))
  · have hz : p.parts.count d = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hm => hd (Multiset.mem_toFinset.mpr hm))
    rw [markedLookup, dite_eq_right hd]
    exact (eq_none_of_multiplicity_zero (f d) ((h d).trans hz)).symm

private def splitCounts {N : ℕ} (x : MarkedPartition N) : PackedCounts :=
  Finsupp.onFinset x.1.parts.toFinset
    (fun d => multiplicitySplit (markedLookup x d)) (by
      intro d hnz
      by_contra hd
      apply hnz
      change multiplicitySplit (markedLookup x d) = (0, 0, 0)
      rw [markedLookup, dite_eq_right hd, multiplicitySplit_none])

private theorem splitCounts_apply {N : ℕ} (x : MarkedPartition N) (d : ℕ) :
    splitCounts x d = multiplicitySplit (markedLookup x d) :=
  Finsupp.onFinset_apply

private def ordinaryCounts (f : PackedCounts) : ℕ →₀ ℕ :=
  Finsupp.mapRange (fun t => t.1) rfl f

private def evenCounts (f : PackedCounts) : ℕ →₀ ℕ :=
  Finsupp.mapRange (fun t => t.2.1) rfl f

private def tripleCounts (f : PackedCounts) : ℕ →₀ ℕ :=
  Finsupp.mapRange (fun t => t.2.2.val) rfl f

private abbrev totalCount (t : SplitCount) : ℕ :=
  t.1 + 2 * t.2.1 + 3 * t.2.2.val

private def mergedCounts (f : PackedCounts) : ℕ →₀ ℕ :=
  Finsupp.mapRange totalCount rfl f

private def bitOfCount (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

private def packCounts (a e t : ℕ →₀ ℕ) : PackedCounts :=
  Finsupp.zipWith (fun n (q : ℕ × Fin 2) => (n, q.1, q.2)) rfl a
    (Finsupp.zipWith (fun n m => (n, bitOfCount m)) rfl e t)

private theorem packCounts_apply (a e t : ℕ →₀ ℕ) (d : ℕ) :
    packCounts a e t d = (a d, e d, bitOfCount (t d)) := rfl

private theorem pack_projections (f : PackedCounts) :
    packCounts (ordinaryCounts f) (evenCounts f) (tripleCounts f) = f := by
  apply Finsupp.ext
  intro d
  rw [packCounts_apply]
  change ((f d).1, (f d).2.1, bitOfCount (f d).2.2.val) = f d
  have hbit : bitOfCount (f d).2.2.val = (f d).2.2 :=
    Fin.ext (Nat.mod_eq_of_lt (f d).2.2.isLt)
  rw [hbit]

private def dilation (k : ℕ) (hk : 0 < k) : ℕ ↪ ℕ where
  toFun d := k * d
  inj' := fun _ _ h => Nat.mul_left_cancel hk h

private def pushCounts (k : ℕ) (hk : 0 < k) (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  f.embDomain (dilation k hk)

private def pullCounts (k : ℕ) (hk : 0 < k) (s : Multiset ℕ) : ℕ →₀ ℕ :=
  Finsupp.comapDomain (dilation k hk) s.toFinsupp (dilation k hk).injective.injOn

private theorem push_apply (k : ℕ) (hk : 0 < k) (f : ℕ →₀ ℕ) (d : ℕ) :
    pushCounts k hk f (k * d) = f d :=
  Finsupp.embDomain_apply_self (dilation k hk) f d

private theorem push_zero (k : ℕ) (hk : 0 < k) (f : ℕ →₀ ℕ) :
    pushCounts k hk f 0 = f 0 := by
  simpa only [Nat.mul_zero] using push_apply k hk f 0

private theorem pull_apply (k : ℕ) (hk : 0 < k) (s : Multiset ℕ) (d : ℕ) :
    pullCounts k hk s d = s.count (k * d) := rfl

private theorem pull_push (k : ℕ) (hk : 0 < k) (f : ℕ →₀ ℕ) :
    pullCounts k hk (pushCounts k hk f).toMultiset = f := by
  apply Finsupp.ext
  intro d
  rw [pull_apply, Finsupp.count_toMultiset, push_apply]

private theorem push_pull (k : ℕ) (hk : 0 < k) (s : Multiset ℕ)
    (hs : ∀ j ∈ s, k ∣ j) :
    (pushCounts k hk (pullCounts k hk s)).toMultiset = s := by
  have hr : (↑s.toFinsupp.support : Set ℕ) ⊆ Set.range (dilation k hk) := by
    intro j hj
    have hj' : j ∈ s := by simpa using hj
    obtain ⟨d, hd⟩ := hs j hj'
    exact ⟨d, hd.symm⟩
  unfold pushCounts pullCounts
  rw [Finsupp.embDomain_comapDomain hr, Multiset.toFinsupp_toMultiset]

private theorem dvd_of_mem_push (k : ℕ) (hk : 0 < k) (f : ℕ →₀ ℕ) {j : ℕ}
    (hj : j ∈ (pushCounts k hk f).toMultiset) : k ∣ j := by
  have hs := (Finsupp.mem_toMultiset (pushCounts k hk f) j).mp hj
  rw [pushCounts, Finsupp.support_embDomain] at hs
  obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hs
  exact ⟨d, hd.symm⟩

private theorem tripleParts_nodup (f : PackedCounts) :
    (pushCounts 3 (by decide) (tripleCounts f)).toMultiset.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro j
  rw [Finsupp.count_toMultiset]
  by_cases hj : j ∈ Set.range (dilation 3 (by decide))
  · obtain ⟨d, rfl⟩ := hj
    rw [pushCounts, Finsupp.embDomain_apply_self]
    exact Nat.le_of_lt_succ (f d).2.2.isLt
  · rw [pushCounts, Finsupp.embDomain_of_notMem_range _ _ _ hj]
    exact Nat.zero_le _

private def readPieces {N : ℕ} (y : SplitPartitions N) : PackedCounts :=
  packCounts
    (pullCounts 1 (by decide) y.ordinary.parts)
    (pullCounts 2 (by decide) y.even.parts)
    (pullCounts 3 (by decide) y.triple.parts)

private theorem ordinary_readPieces {N : ℕ} (y : SplitPartitions N) :
    ordinaryCounts (readPieces y) = pullCounts 1 (by decide) y.ordinary.parts := by
  ext d
  rfl

private theorem even_readPieces {N : ℕ} (y : SplitPartitions N) :
    evenCounts (readPieces y) = pullCounts 2 (by decide) y.even.parts := by
  ext d
  rfl

private theorem triple_readPieces {N : ℕ} (y : SplitPartitions N) :
    tripleCounts (readPieces y) = pullCounts 3 (by decide) y.triple.parts := by
  ext d
  change y.triple.parts.count (3 * d) % 2 = y.triple.parts.count (3 * d)
  exact Nat.mod_eq_of_lt
    (Nat.lt_succ_of_le (Multiset.nodup_iff_count_le_one.mp y.triple_nodup (3 * d)))

private theorem sum_splitParts (f : PackedCounts) :
    (mergedCounts f).toMultiset.sum =
      (pushCounts 1 (by decide) (ordinaryCounts f)).toMultiset.sum +
      (pushCounts 2 (by decide) (evenCounts f)).toMultiset.sum +
      (pushCounts 3 (by decide) (tripleCounts f)).toMultiset.sum := by
  simp only [Finsupp.sum_toMultiset, pushCounts, Finsupp.sum_embDomain]
  change (mergedCounts f).sum (fun d n => n * d) =
    (ordinaryCounts f).sum (fun d n => n * (1 * d)) +
    (evenCounts f).sum (fun d n => n * (2 * d)) +
    (tripleCounts f).sum (fun d n => n * (3 * d))
  have sumProjection (project : SplitCount → ℕ) (h0 : project 0 = 0) (weight : ℕ → ℕ) :
      (Finsupp.mapRange project h0 f).sum (fun d n => n * weight d) =
        f.sum (fun d count => project count * weight d) :=
    Finsupp.sum_mapRange_index (fun d => Nat.zero_mul (weight d))
  have hm : (mergedCounts f).sum (fun d n => n * d) =
      f.sum (fun d count => totalCount count * d) :=
    sumProjection totalCount rfl (fun d => d)
  have ha : (ordinaryCounts f).sum (fun d n => n * (1 * d)) =
      f.sum (fun d count => count.1 * (1 * d)) :=
    sumProjection Prod.fst rfl (fun d => 1 * d)
  have he : (evenCounts f).sum (fun d n => n * (2 * d)) =
      f.sum (fun d count => count.2.1 * (2 * d)) :=
    sumProjection (fun t => t.2.1) rfl (fun d => 2 * d)
  have ht : (tripleCounts f).sum (fun d n => n * (3 * d)) =
      f.sum (fun d count => count.2.2.val * (3 * d)) :=
    sumProjection (fun t => t.2.2.val) rfl (fun d => 3 * d)
  rw [hm, ha, he, ht]
  simp only [Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change totalCount (f d) * d =
    (f d).1 * (1 * d) + (f d).2.1 * (2 * d) + (f d).2.2.val * (3 * d)
  unfold totalCount
  ring

private theorem partition_count_zero {N : ℕ} (p : Nat.Partition N) :
    p.parts.count 0 = 0 :=
  Multiset.count_eq_zero_of_notMem (fun h => Nat.lt_irrefl 0 (p.parts_pos h))

private def partitionOfCounts {n : ℕ} (f : ℕ →₀ ℕ) (h0 : f 0 = 0)
    (hn : f.toMultiset.sum = n) : Nat.Partition n where
  parts := f.toMultiset
  parts_pos := by
    intro i hi
    apply Nat.pos_of_ne_zero
    rintro rfl
    have hm := Multiset.count_pos.mpr hi
    rw [Finsupp.count_toMultiset, h0] at hm
    exact Nat.lt_irrefl 0 hm
  parts_sum := hn

private theorem splitCounts_zero {N : ℕ} (x : MarkedPartition N) : splitCounts x 0 = 0 := by
  have h0 : 0 ∉ x.1.parts.toFinset :=
    fun h => Nat.lt_irrefl 0 (x.1.parts_pos (Multiset.mem_toFinset.mp h))
  rw [splitCounts_apply, markedLookup, dite_eq_right h0]
  rfl

private theorem merged_splitCounts {N : ℕ} (x : MarkedPartition N) :
    mergedCounts (splitCounts x) = x.1.parts.toFinsupp := by
  ext d
  change totalCount (splitCounts x d) = x.1.parts.count d
  rw [splitCounts_apply, ← markedLookup_multiplicity x d]
  exact (multiplicitySplit_preserves (markedLookup x d)).symm

private def encode {N : ℕ} (x : MarkedPartition N) : SplitPartitions N :=
  let f := splitCounts x
  let a := pushCounts 1 (by decide) (ordinaryCounts f)
  let e := pushCounts 2 (by decide) (evenCounts f)
  let t := pushCounts 3 (by decide) (tripleCounts f)
  have h0 : f 0 = 0 := splitCounts_zero x
  { ordinarySize := a.toMultiset.sum
    evenSize := e.toMultiset.sum
    tripleSize := t.toMultiset.sum
    ordinary := partitionOfCounts a (by
      exact (push_zero 1 (by decide) (ordinaryCounts f)).trans
        (congrArg Prod.fst h0)) rfl
    even := partitionOfCounts e (by
      exact (push_zero 2 (by decide) (evenCounts f)).trans
        (congrArg (fun b : SplitCount => b.2.1) h0)) rfl
    triple := partitionOfCounts t (by
      exact (push_zero 3 (by decide) (tripleCounts f)).trans
        (congrArg (fun b : SplitCount => b.2.2.val) h0)) rfl
    even_dvd := fun _ h => dvd_of_mem_push 2 (by decide) (evenCounts f) h
    triple_dvd := fun _ h => dvd_of_mem_push 3 (by decide) (tripleCounts f) h
    triple_nodup := tripleParts_nodup f
    total := by
      rw [← sum_splitParts f, merged_splitCounts, Multiset.toFinsupp_toMultiset,
        x.1.parts_sum] }

private theorem readPieces_zero {N : ℕ} (y : SplitPartitions N) : readPieces y 0 = 0 := by
  simp only [readPieces, packCounts_apply, pull_apply, Nat.mul_zero, partition_count_zero]
  rfl

private theorem sum_readPieces {N : ℕ} (y : SplitPartitions N) :
    (mergedCounts (readPieces y)).toMultiset.sum = N := by
  rw [sum_splitParts, ordinary_readPieces, even_readPieces, triple_readPieces,
    push_pull 1 (by decide) y.ordinary.parts (fun j _ => one_dvd j),
    push_pull 2 (by decide) y.even.parts y.even_dvd,
    push_pull 3 (by decide) y.triple.parts y.triple_dvd,
    y.ordinary.parts_sum, y.even.parts_sum, y.triple.parts_sum]
  exact y.total

private def decode {N : ℕ} (y : SplitPartitions N) : MarkedPartition N :=
  let f := readPieces y
  let p := partitionOfCounts (mergedCounts f)
    (congrArg totalCount (readPieces_zero y)) (sum_readPieces y)
  ofLookup p (fun d => multiplicitySplit.symm (f d)) (by
    intro d
    change multiplicity (multiplicitySplit.symm (f d)) =
      (mergedCounts f).toMultiset.count d
    rw [Finsupp.count_toMultiset]
    change multiplicity (multiplicitySplit.symm (f d)) = totalCount (f d)
    simpa only [totalCount, Equiv.apply_symm_apply] using
      multiplicitySplit_preserves (multiplicitySplit.symm (f d)))

private theorem markedLookup_decode {N : ℕ} (y : SplitPartitions N) (d : ℕ) :
    markedLookup (decode y) d = multiplicitySplit.symm (readPieces y d) := by
  unfold decode
  rw [markedLookup_ofLookup]

private theorem readPieces_encode {N : ℕ} (x : MarkedPartition N) :
    readPieces (encode x) = splitCounts x := by
  change packCounts
    (pullCounts 1 (by decide)
      (pushCounts 1 (by decide) (ordinaryCounts (splitCounts x))).toMultiset)
    (pullCounts 2 (by decide)
      (pushCounts 2 (by decide) (evenCounts (splitCounts x))).toMultiset)
    (pullCounts 3 (by decide)
      (pushCounts 3 (by decide) (tripleCounts (splitCounts x))).toMultiset) =
      splitCounts x
  simp only [pull_push, pack_projections]

private theorem splitCounts_decode {N : ℕ} (y : SplitPartitions N) :
    splitCounts (decode y) = readPieces y := by
  apply Finsupp.ext
  intro d
  rw [splitCounts_apply, markedLookup_decode, Equiv.apply_symm_apply]

private theorem splitPartitions_ext {N : ℕ} {x y : SplitPartitions N}
    (ha : x.ordinary.parts = y.ordinary.parts)
    (he : x.even.parts = y.even.parts)
    (ht : x.triple.parts = y.triple.parts) : x = y := by
  have haSize := (x.ordinary.parts_sum.symm.trans (congrArg Multiset.sum ha)).trans
    y.ordinary.parts_sum
  have heSize := (x.even.parts_sum.symm.trans (congrArg Multiset.sum he)).trans y.even.parts_sum
  have htSize := (x.triple.parts_sum.symm.trans (congrArg Multiset.sum ht)).trans y.triple.parts_sum
  obtain ⟨a, e, t, pa, pe, pt, _, _, _, _⟩ := x
  obtain ⟨a', e', t', qa, qe, qt, _, _, _, _⟩ := y
  change a = a' at haSize
  change e = e' at heSize
  change t = t' at htSize
  subst a' e' t'
  have haPart : pa = qa := Nat.Partition.ext ha
  have hePart : pe = qe := Nat.Partition.ext he
  have htPart : pt = qt := Nat.Partition.ext ht
  subst qa qe qt
  rfl

/-- Hao's weight-preserving equivalence for a single marked partition. -/
private def markedPartitionEquivSplit (N : ℕ) : MarkedPartition N ≃ SplitPartitions N where
  toFun := encode
  invFun := decode
  left_inv := by
    intro x
    apply markedLookup_injective N
    funext d
    rw [markedLookup_decode, readPieces_encode, splitCounts_apply, Equiv.symm_apply_apply]
  right_inv := by
    intro y
    apply splitPartitions_ext
    · change (pushCounts 1 (by decide) (ordinaryCounts (splitCounts (decode y)))).toMultiset =
        y.ordinary.parts
      rw [splitCounts_decode, ordinary_readPieces]
      exact push_pull 1 (by decide) _ (fun j _ => one_dvd j)
    · change (pushCounts 2 (by decide) (evenCounts (splitCounts (decode y)))).toMultiset =
        y.even.parts
      rw [splitCounts_decode, even_readPieces]
      exact push_pull 2 (by decide) _ y.even_dvd
    · change (pushCounts 3 (by decide) (tripleCounts (splitCounts (decode y)))).toMultiset =
        y.triple.parts
      rw [splitCounts_decode, triple_readPieces]
      exact push_pull 3 (by decide) _ y.triple_dvd

end

end MarkedTupleHaoSplit

namespace MarkedTupleHaoDecomposition

open D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedPartition)
open MarkedTupleHaoSplit (SplitPartitions markedPartitionEquivSplit splitPartitions_ext)
open MarkedTupleBetaSet (RowsAtMost betaEquiv)
open MarkedTupleBetaRunners (merge_card mergeRunners runnerEquiv splitRunners)
open MarkedTupleFixedRunnerEquiv (fixedRunnerEquiv signed_weight)
open MarkedTupleRunnerCapacity (colLen_le_card paddedDiagram runner_capacity)

noncomputable section

/-- The packed-runner weight at padding `4 * N + 2`. -/
def coreWeight (N a : ℕ) : ℤ :=
  let d : ℤ := (a : ℤ) - ((2 * N + 1 : ℕ) : ℤ)
  2 * d ^ 2 - d

private theorem coreWeight_nonneg (N a : ℕ) : 0 ≤ coreWeight N a := by
  let d : ℤ := (a : ℤ) - ((2 * N + 1 : ℕ) : ℤ)
  change 0 ≤ 2 * d ^ 2 - d
  have h : 0 ≤ d * (2 * d - 1) := by
    by_cases hd : d ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hd (by omega)
    · exact mul_nonneg (by omega) (by omega)
  calc
    0 ≤ d * (2 * d - 1) := h
    _ = 2 * d ^ 2 - d := by ring

/-- The runner index gives both capacities. Each quotient uses the common
size bound and can occupy any of the three slots. -/
structure Decomposition (N : ℕ) where
  a : Fin (4 * N + 2 + 1)
  first : YoungDiagram
  second : YoungDiagram
  third : YoungDiagram
  residual : Multiset ℕ
  left_capacity : N ≤ a.val
  right_capacity : N ≤ 4 * N + 2 - a.val
  residual_pos : ∀ j ∈ residual, 0 < j
  residual_dvd : ∀ j ∈ residual, 3 ∣ j
  residual_nodup : residual.Nodup
  weight : (N : ℤ) =
    2 * ((first.card : ℤ) + (second.card : ℤ) + (third.card : ℤ)) +
      coreWeight N a.val + (residual.sum : ℤ)

private theorem Decomposition.ext_fields {N : ℕ} {x y : Decomposition N}
    (ha : x.a = y.a) (hfirst : x.first = y.first) (hsecond : x.second = y.second)
    (hthird : x.third = y.third) (hresidual : x.residual = y.residual) : x = y := by
  cases x
  cases y
  cases ha
  cases hfirst
  cases hsecond
  cases hthird
  cases hresidual
  rfl

private theorem Decomposition.quotient_size_le {N : ℕ} (x : Decomposition N) :
    x.first.card ≤ N ∧ x.second.card ≤ N ∧ x.third.card ≤ N := by
  have h := x.weight
  have hc := coreWeight_nonneg N x.a.val
  exact ⟨by omega, by omega, by omega⟩

private theorem ofSums_parts {n : ℕ} (s : Multiset ℕ) (hs : s.sum = n)
    (hpos : ∀ j ∈ s, 0 < j) : (Nat.Partition.ofSums n s hs).parts = s := by
  change s.filter (· ≠ 0) = s
  exact Multiset.filter_eq_self.mpr fun j hj => Nat.ne_of_gt (hpos j hj)

private def diagramParts (μ : YoungDiagram) : Multiset ℕ :=
  (YoungDiagram.equivPartition (n := μ.card) ⟨μ, rfl⟩).parts

private def diagramOfParts (s : Multiset ℕ) : YoungDiagram :=
  (YoungDiagram.equivPartition.symm (Nat.Partition.ofMultiset s)).val

private theorem diagramParts_pos (μ : YoungDiagram) {j : ℕ} (hj : j ∈ diagramParts μ) :
    0 < j :=
  (YoungDiagram.equivPartition (n := μ.card) ⟨μ, rfl⟩).parts_pos hj

private theorem diagramParts_sum (μ : YoungDiagram) : (diagramParts μ).sum = μ.card :=
  (YoungDiagram.equivPartition (n := μ.card) ⟨μ, rfl⟩).parts_sum

private theorem diagramParts_ofPartition {n : ℕ} (p : Nat.Partition n) :
    diagramParts (YoungDiagram.equivPartition.symm p).val = p.parts :=
  congrArg (fun q : Nat.Partition n => q.parts) (YoungDiagram.equivPartition.apply_symm_apply p)

private theorem diagramParts_ofParts (s : Multiset ℕ) (hpos : ∀ j ∈ s, 0 < j) :
    diagramParts (diagramOfParts s) = s :=
  (diagramParts_ofPartition (Nat.Partition.ofMultiset s)).trans (ofSums_parts s rfl hpos)

private theorem diagramOfParts_diagramParts (μ : YoungDiagram) :
    diagramOfParts (diagramParts μ) = μ := by
  let p := YoungDiagram.equivPartition (n := μ.card) ⟨μ, rfl⟩
  have h : (Nat.Partition.ofMultiset (diagramParts μ)).parts = p.parts :=
    ofSums_parts (diagramParts μ) rfl (fun _ hj => diagramParts_pos μ hj)
  calc
    diagramOfParts (diagramParts μ) = (YoungDiagram.equivPartition.symm p).val :=
      congrArg (fun s : Multiset ℕ =>
        YoungDiagram.ofRowLens (s.sort (· ≥ ·)) (Multiset.pairwise_sort s (· ≥ ·)).sortedGE) h
    _ = μ := YoungDiagram.ofPartition_toPartition rfl

private def doubleParts (μ : YoungDiagram) : Multiset ℕ :=
  (diagramParts μ).map (fun j => 2 * j)

private def halfDiagram (s : Multiset ℕ) : YoungDiagram :=
  diagramOfParts (s.map (fun j => j / 2))

private theorem doubleParts_pos (μ : YoungDiagram) {j : ℕ} (hj : j ∈ doubleParts μ) :
    0 < j := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
  have h := diagramParts_pos μ hi
  omega

private theorem doubleParts_dvd (μ : YoungDiagram) {j : ℕ} (hj : j ∈ doubleParts μ) :
    2 ∣ j := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hj
  exact ⟨i, rfl⟩

private theorem doubleParts_sum (μ : YoungDiagram) : (doubleParts μ).sum = 2 * μ.card := by
  calc
    (doubleParts μ).sum = 2 * ((diagramParts μ).map id).sum :=
      Multiset.sum_map_mul_left (s := diagramParts μ) (a := 2) (f := id)
    _ = 2 * μ.card := by rw [Multiset.map_id, diagramParts_sum]

private theorem doubleParts_halfDiagram (s : Multiset ℕ)
    (hpos : ∀ j ∈ s, 0 < j) (hdvd : ∀ j ∈ s, 2 ∣ j) :
    doubleParts (halfDiagram s) = s := by
  have hhalf : ∀ j ∈ s.map (fun i => i / 2), 0 < j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
    have h := hpos i hi
    obtain ⟨k, hk⟩ := hdvd i hi
    omega
  unfold doubleParts halfDiagram
  rw [diagramParts_ofParts _ hhalf, Multiset.map_map]
  calc
    _ = s.map id := Multiset.map_congr rfl (fun j hj => by
      obtain ⟨k, hk⟩ := hdvd j hj
      change 2 * (j / 2) = j
      omega)
    _ = s := Multiset.map_id s

private theorem halfDiagram_doubleParts (μ : YoungDiagram) :
    halfDiagram (doubleParts μ) = μ := by
  have h : (doubleParts μ).map (fun j => j / 2) = diagramParts μ := by
    rw [doubleParts, Multiset.map_map]
    calc
      _ = (diagramParts μ).map id := Multiset.map_congr rfl (fun j _ => by
        change (2 * j) / 2 = j
        omega)
      _ = diagramParts μ := Multiset.map_id _
  rw [halfDiagram, h, diagramOfParts_diagramParts]

private abbrev RunnerPair (N : ℕ) :=
  Σ a : Fin (4 * N + 2 + 1), RowsAtMost a.val × RowsAtMost (4 * N + 2 - a.val)

private theorem paddedRunner_capacity (N : ℕ) (μ : YoungDiagram) (hμ : μ.card ≤ N) :
    let q := fixedRunnerEquiv (4 * N + 2) (paddedDiagram N μ hμ)
    N ≤ q.1.val ∧ N ≤ 4 * N + 2 - q.1.val := by
  let B := betaEquiv (4 * N + 2) (paddedDiagram N μ hμ)
  let runners := splitRunners B.val
  let q := fixedRunnerEquiv (4 * N + 2) (paddedDiagram N μ hμ)
  change N ≤ q.1.val ∧ N ≤ 4 * N + 2 - q.1.val
  have ha : q.1.val = runners.1.card := by
    with_unfolding_all rfl
  have hmerge : mergeRunners runners.1 runners.2 = B.val :=
    runnerEquiv.symm_apply_apply B.val
  have htotal : runners.1.card + runners.2.card = 4 * N + 2 := by
    rw [← merge_card, hmerge]
    exact B.property
  have hb : 4 * N + 2 - q.1.val = runners.2.card := by omega
  have hcap := runner_capacity N μ hμ
  constructor
  · rw [ha]
    exact hcap.1
  · rw [hb]
    exact hcap.2

private theorem runnerWeight {t h : ℕ} (ht : t = 2 * h) (μ : RowsAtMost t) :
    let q := fixedRunnerEquiv t μ
    let d : ℤ := (q.1.val : ℤ) - (h : ℤ)
    (μ.val.card : ℤ) =
      2 * ((q.2.1.val.card : ℤ) + (q.2.2.val.card : ℤ)) + (2 * d ^ 2 - d) := by
  subst t
  have hw := signed_weight h μ
  dsimp only at hw ⊢
  omega

private theorem ordinary_le {N : ℕ} (x : SplitPartitions N) :
    (YoungDiagram.equivPartition.symm x.ordinary).val.card ≤ N := by
  rw [(YoungDiagram.equivPartition.symm x.ordinary).property]
  have h := x.total
  omega

private def paddedOrdinary {N : ℕ} (x : SplitPartitions N) : RowsAtMost (4 * N + 2) :=
  paddedDiagram N (YoungDiagram.equivPartition.symm x.ordinary).val (ordinary_le x)

private theorem paddedOrdinary_card {N : ℕ} (x : SplitPartitions N) :
    (paddedOrdinary x).val.card = x.ordinarySize :=
  (YoungDiagram.equivPartition.symm x.ordinary).property

private def ordinaryRunners {N : ℕ} (x : SplitPartitions N) : RunnerPair N :=
  fixedRunnerEquiv (4 * N + 2) (paddedOrdinary x)

private def encode {N : ℕ} (x : SplitPartitions N) : Decomposition N :=
  let q := ordinaryRunners x
  let third := halfDiagram x.even.parts
  have hcap : N ≤ q.1.val ∧ N ≤ 4 * N + 2 - q.1.val :=
    paddedRunner_capacity N (YoungDiagram.equivPartition.symm x.ordinary).val (ordinary_le x)
  { a := q.1
    first := q.2.1.val
    second := q.2.2.val
    third := third
    residual := x.triple.parts
    left_capacity := hcap.1
    right_capacity := hcap.2
    residual_pos := fun _ hj => x.triple.parts_pos hj
    residual_dvd := x.triple_dvd
    residual_nodup := x.triple_nodup
    weight := by
      have hOrdinary : ((paddedOrdinary x).val.card : ℤ) =
          2 * ((q.2.1.val.card : ℤ) + (q.2.2.val.card : ℤ)) + coreWeight N q.1.val := by
        simpa only [coreWeight, q, ordinaryRunners] using
          (runnerWeight (t := 4 * N + 2) (h := 2 * N + 1) (by omega) (paddedOrdinary x))
      have hEven : 2 * third.card = x.evenSize := calc
        2 * third.card = (doubleParts third).sum := (doubleParts_sum third).symm
        _ = x.even.parts.sum := congrArg Multiset.sum
          (doubleParts_halfDiagram x.even.parts (fun _ hj => x.even.parts_pos hj) x.even_dvd)
        _ = x.evenSize := x.even.parts_sum
      rw [paddedOrdinary_card] at hOrdinary
      rw [x.triple.parts_sum]
      have hTotal := x.total
      omega }

private def runnersOf {N : ℕ} (x : Decomposition N) : RunnerPair N :=
  ⟨x.a, ⟨⟨x.first, (colLen_le_card x.first 0).trans
        (x.quotient_size_le.1.trans x.left_capacity)⟩,
    ⟨x.second, (colLen_le_card x.second 0).trans
        (x.quotient_size_le.2.1.trans x.right_capacity)⟩⟩⟩

private def ordinaryDiagram {N : ℕ} (x : Decomposition N) : RowsAtMost (4 * N + 2) :=
  (fixedRunnerEquiv (4 * N + 2)).symm (runnersOf x)

private def decode {N : ℕ} (x : Decomposition N) : SplitPartitions N :=
  let μ := ordinaryDiagram x
  let even := doubleParts x.third
  { ordinarySize := μ.val.card
    evenSize := even.sum
    tripleSize := x.residual.sum
    ordinary := YoungDiagram.equivPartition ⟨μ.val, rfl⟩
    even := Nat.Partition.ofMultiset even
    triple := Nat.Partition.ofMultiset x.residual
    even_dvd := by
      intro j hj
      change j ∈ (Nat.Partition.ofSums even.sum even rfl).parts at hj
      rw [ofSums_parts even rfl (fun _ hi => doubleParts_pos x.third hi)] at hj
      exact doubleParts_dvd x.third hj
    triple_dvd := by
      intro j hj
      change j ∈ (Nat.Partition.ofSums x.residual.sum x.residual rfl).parts at hj
      rw [ofSums_parts x.residual rfl x.residual_pos] at hj
      exact x.residual_dvd j hj
    triple_nodup := by
      change (Nat.Partition.ofSums x.residual.sum x.residual rfl).parts.Nodup
      rw [ofSums_parts x.residual rfl x.residual_pos]
      exact x.residual_nodup
    total := by
      have hOrdinary : (μ.val.card : ℤ) =
          2 * ((x.first.card : ℤ) + (x.second.card : ℤ)) + coreWeight N x.a.val := by
        have hRunners : fixedRunnerEquiv (4 * N + 2) μ = runnersOf x :=
          (fixedRunnerEquiv (4 * N + 2)).apply_symm_apply (runnersOf x)
        have hWeight := runnerWeight (t := 4 * N + 2) (h := 2 * N + 1) (by omega) μ
        dsimp only at hWeight
        rw [hRunners] at hWeight
        exact hWeight
      change μ.val.card + (doubleParts x.third).sum + x.residual.sum = N
      rw [doubleParts_sum]
      have hWeight := x.weight
      omega }

private theorem runnersOf_encode {N : ℕ} (x : SplitPartitions N) :
    runnersOf (encode x) = ordinaryRunners x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem ordinaryDiagram_encode {N : ℕ} (x : SplitPartitions N) :
    ordinaryDiagram (encode x) = paddedOrdinary x := by
  rw [ordinaryDiagram, runnersOf_encode, ordinaryRunners, Equiv.symm_apply_apply]

private theorem paddedOrdinary_decode {N : ℕ} (x : Decomposition N) :
    paddedOrdinary (decode x) = ordinaryDiagram x :=
  Subtype.ext (YoungDiagram.ofPartition_toPartition (μ := (ordinaryDiagram x).val) rfl)

private theorem ordinaryRunners_decode {N : ℕ} (x : Decomposition N) :
    ordinaryRunners (decode x) = runnersOf x := by
  rw [ordinaryRunners, paddedOrdinary_decode, ordinaryDiagram, Equiv.apply_symm_apply]

private theorem decode_even_parts {N : ℕ} (x : Decomposition N) :
    (decode x).even.parts = doubleParts x.third :=
  ofSums_parts _ rfl (fun _ hj => doubleParts_pos x.third hj)

private theorem decode_triple_parts {N : ℕ} (x : Decomposition N) :
    (decode x).triple.parts = x.residual :=
  ofSums_parts _ rfl x.residual_pos

private def splitEquiv (N : ℕ) : SplitPartitions N ≃ Decomposition N where
  toFun := encode
  invFun := decode
  left_inv := by
    intro x
    apply splitPartitions_ext
    · change diagramParts (ordinaryDiagram (encode x)).val = x.ordinary.parts
      rw [ordinaryDiagram_encode]
      exact diagramParts_ofPartition x.ordinary
    · rw [decode_even_parts]
      exact doubleParts_halfDiagram x.even.parts (fun _ hj => x.even.parts_pos hj) x.even_dvd
    · exact decode_triple_parts (encode x)
  right_inv := by
    intro x
    have hr := ordinaryRunners_decode x
    apply Decomposition.ext_fields
    · exact congrArg (fun r : RunnerPair N => r.1) hr
    · exact congrArg (fun r : RunnerPair N => r.2.1.val) hr
    · exact congrArg (fun r : RunnerPair N => r.2.2.val) hr
    · change halfDiagram (decode x).even.parts = x.third
      rw [decode_even_parts, halfDiagram_doubleParts]
    · exact decode_triple_parts x

/-- Split a D5 marked partition and extract the two abacus quotients and the
half-sized even quotient. The inverse doubles the third quotient and merges
the padded runners before applying the inverse marked split. -/
def markedPartitionEquivDecomposition (N : ℕ) :
    MarkedPartition N ≃ Decomposition N :=
  (markedPartitionEquivSplit N).trans (splitEquiv N)

end

end MarkedTupleHaoDecomposition

end D5.S3.Combinatorics.Partitions.DesignatedSummandRotation
