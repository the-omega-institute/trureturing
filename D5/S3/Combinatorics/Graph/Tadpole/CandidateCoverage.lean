/- GID: D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/CandidateCoverage
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Soundness and coverage of the finite family of native tadpole candidates. -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.NativeCycleCover
public import D5.S3.Combinatorics.Graph.Tadpole.MaximalCandidates
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.BooleanAlgebra

/-! Native soundness and coverage of the arithmetic tadpole candidates. -/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

open TailPrefix

/-- The cycle indices in residue class `a` modulo `q`. -/
def cycleResiduePart (m a q : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => x.val % q = a

/-- The singleton, opposite-parity pair, and nonzero residue-class cycle parts. -/
def admissibleCycleParts (m : ℕ) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).image fun u => {u}) ∪
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        m % 2 = 0 ∧ p.1.val % 2 ≠ p.2.val % 2).image fun p => {p.1, p.2}) ∪
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        1 < p.2.val ∧ p.2.val % 2 = 1 ∧ p.2.val ∣ m ∧ 3 ≤ m / p.2.val ∧
          1 ≤ p.1.val ∧ p.1.val < p.2.val).image fun p =>
            cycleResiduePart m p.1.val p.2.val))

theorem mem_admissibleCycleParts_iff {m : ℕ} {C : Finset (Fin m)} :
    C ∈ admissibleCycleParts m ↔ AdmissibleCyclePart C := by
  simp only [admissibleCycleParts, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨⟨u, v⟩, ⟨heven, hpar⟩, rfl⟩ |
      ⟨⟨a, q⟩, ⟨hq, hodd, hdvd, hsize, ha, haq⟩, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨heven, u, v, rfl, hpar⟩)
    · exact Or.inr (Or.inr ⟨a.val, q.val, hq, hodd, hdvd, hsize, ha, haq,
        fun x => by simp [cycleResiduePart]⟩)
  · rintro (⟨u, rfl⟩ | ⟨heven, u, v, rfl, hpar⟩ |
      ⟨a, q, hq, hodd, hdvd, hsize, ha, haq, hres⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨(u, v), ⟨heven, hpar⟩, rfl⟩)
    · have hmq : 3 * q ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hsize
      let aLabel : Fin m := ⟨a, by omega⟩
      let qLabel : Fin m := ⟨q, by omega⟩
      refine Or.inr (Or.inr ⟨(aLabel, qLabel), ⟨hq, hodd, hdvd, hsize, ha, haq⟩, ?_⟩)
      ext x
      simpa only [cycleResiduePart, Finset.mem_filter, Finset.mem_univ, true_and]
        using (hres x).symm

/-- The empty-tail parameters and all bounded positive starts and odd steps. -/
def candidateTailParameters (n : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 1) ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.2 % 2 = 1)

private theorem mem_candidateTailParameters_iff {n a s : ℕ} :
    (a, s) ∈ candidateTailParameters n ↔
      (a = 0 ∧ s = 1) ∨ (1 ≤ a ∧ a ≤ n ∧ 1 ≤ s ∧ s ≤ n ∧ s % 2 = 1) := by
  simp only [candidateTailParameters, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_assoc]

/-- An arithmetic candidate is indexed by its cycle part, tail start, and tail step. -/
structure CandidateIndex (m : ℕ) where
  cycle : Finset (Fin m)
  start : ℕ
  step : ℕ
  deriving DecidableEq

/-- The finite arithmetic index family in Problem 4.3. -/
def candidateIndices (m n : ℕ) : Finset (CandidateIndex m) :=
  (admissibleCycleParts m ×ˢ candidateTailParameters n).image
    fun p => ⟨p.1, p.2.1, p.2.2⟩

theorem mem_candidateIndices_iff {m n : ℕ} {i : CandidateIndex m} :
    i ∈ candidateIndices m n ↔ AdmissibleCyclePart i.cycle ∧
      ((i.start = 0 ∧ i.step = 1) ∨
        (1 ≤ i.start ∧ i.start ≤ n ∧ 1 ≤ i.step ∧ i.step ≤ n ∧ i.step % 2 = 1)) := by
  unfold candidateIndices
  constructor
  · rintro hi
    obtain ⟨⟨C, a, s⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hC, ht⟩ := Finset.mem_product.mp hp
    exact ⟨mem_admissibleCycleParts_iff.mp hC, mem_candidateTailParameters_iff.mp ht⟩
  · rintro ⟨hC, ht⟩
    exact Finset.mem_image.mpr ⟨(i.cycle, i.start, i.step),
      Finset.mem_product.mpr
        ⟨mem_admissibleCycleParts_iff.mpr hC, mem_candidateTailParameters_iff.mpr ht⟩,
      by cases i; rfl⟩

/-- The selected tail length, with zero for the empty-tail index. -/
def candidateLength {m : ℕ} (n : ℕ) (i : CandidateIndex m) : ℕ :=
  if i.start = 0 then 0 else longestPrefix i.cycle cycleDistance cycleDepth n i.start i.step

/-- Realization of an arithmetic index as a finset of native vertices. -/
def candidate {m : ℕ} (n : ℕ) (i : CandidateIndex m) : Finset (Vertex m n) :=
  prefixCandidate n i.cycle i.start i.step (candidateLength n i)

theorem candidate_prefix_valid {m n : ℕ} {i : CandidateIndex m}
    (hi : i ∈ candidateIndices m n) :
    0 < i.step ∧ ∀ k < candidateLength n i, 1 ≤ height i.start i.step k ∧
      height i.start i.step k ≤ n := by
  rcases (mem_candidateIndices_iff.mp hi).2 with ⟨ha, hs⟩ | ⟨ha, han, hs, _, _⟩
  · refine ⟨by omega, ?_⟩
    simp [candidateLength, ha]
  · have hL := (longestPrefix_spec i.cycle cycleDistance cycleDepth n i.start i.step).1
    refine ⟨hs, fun k hk => (index_lt_heightBound_iff ha han hs k).mp ?_⟩
    rw [candidateLength, ite_eq_right (by omega : i.start ≠ 0)] at hk
    exact hk.trans_le hL

theorem candidate_card {m n : ℕ} {i : CandidateIndex m} (hi : i ∈ candidateIndices m n) :
    (candidate n i).card = i.cycle.card + candidateLength n i :=
  prefixCandidate_card i.cycle (candidate_prefix_valid hi).1 (candidate_prefix_valid hi).2

private theorem selectedTail_midpointClosed {n a s L : ℕ} (hodd : s % 2 = 1) :
    TailMidpointClosed (selectedTail n a s L) := by
  intro i hi j hj k hmid
  obtain ⟨p, hp, hpi⟩ := mem_selectedTail_iff.mp hi
  obtain ⟨q, hq, hqj⟩ := mem_selectedTail_iff.mp hj
  change tailHeight i = height a s p at hpi
  change tailHeight j = height a s q at hqj
  rw [hpi, hqj] at hmid
  unfold height at hmid
  have hmul : 2 * (tailHeight k - a) = (p + q) * s := by
    rw [Nat.add_mul]
    omega
  have hpar : ((p + q) * s) % 2 = 0 := by rw [← hmul]; omega
  rw [Nat.mul_mod (p + q) s 2, hodd, Nat.mul_one, Nat.mod_mod] at hpar
  let r := (p + q) / 2
  have hr : 2 * r = p + q := by dsimp only [r]; omega
  have hdouble : 2 * (r * s) = (p + q) * s := by rw [← Nat.mul_assoc, hr]
  apply mem_selectedTail_iff.mpr
  refine ⟨r, by omega, ?_⟩
  change tailHeight k = height a s r
  unfold height
  omega

private theorem disjSum_isDDD_of_observers {m n : ℕ} (hm : 3 ≤ m)
    {C : Finset (Fin m)} {T : Finset (Fin n)}
    (hC : AdmissibleCyclePart C) (hobs : ObserverConditions C T) :
    IsDDD (C.disjSum T) := by
  obtain ⟨u, hu⟩ := hC.nonempty
  apply (isDDD_disjSum_iff hm C T).mpr
  refine ⟨⟨Sum.inl u, Finset.inl_mem_disjSum.mpr hu⟩, ?_, hobs⟩
  intro hfull
  apply hC.ne_univ hm
  apply Finset.eq_univ_of_forall
  intro x
  have hx : Sum.inl x ∈ C.disjSum T := by
    rw [hfull]
    exact Finset.mem_univ _
  exact Finset.inl_mem_disjSum.mp hx

/-- Every indexed candidate is a nonempty proper native DDD set. -/
theorem candidate_isDDD {m n : ℕ} (hm : 3 ≤ m) {i : CandidateIndex m}
    (hi : i ∈ candidateIndices m n) : IsDDD (candidate n i) := by
  obtain ⟨hC, ht⟩ := mem_candidateIndices_iff.mp hi
  change IsDDD (i.cycle.disjSum (selectedTail n i.start i.step (candidateLength n i)))
  apply disjSum_isDDD_of_observers hm hC
  have hcycle := hC.midpointClosed hm
  have hdepth (u : Fin m) (hu : u ∈ i.cycle) (v : Fin m) (hv : v ∈ i.cycle)
      (huv : u ≠ v) (he : cycleDepth u = cycleDepth v) : False :=
    huv (hC.injOn_cycleDepth hm hu hv he)
  rcases ht with ⟨ha, _⟩ | ⟨ha, han, hs, _, hodd⟩
  · have hnil : candidateLength n i = 0 := by simp [candidateLength, ha]
    rw [hnil, selectedTail_zero]
    refine ⟨hcycle, fun u hu v hv huv he _ => (hdepth u hu v hv huv he).elim, ?_, ?_, ?_⟩
    · intro j hj
      exact (Finset.notMem_empty j hj).elim
    · intro u hu j hj
      exact (Finset.notMem_empty j hj).elim
    · intro u hu j hj
      exact (Finset.notMem_empty j hj).elim
  · rw [candidateLength, ite_eq_right (by omega : i.start ≠ 0)]
    obtain ⟨hL, hpass, _⟩ :=
      longestPrefix_spec i.cycle cycleDistance cycleDepth n i.start i.step
    obtain ⟨hmixedCycle, hmixedTail⟩ := (mixedTests_on_prefix_iff ha han hs hL).mp hpass
    exact ⟨hcycle, fun u hu v hv huv he _ => (hdepth u hu v hv huv he).elim,
      selectedTail_midpointClosed hodd, hmixedCycle, hmixedTail⟩

private theorem le_longestPrefix_of_observers {m n a s L : ℕ} {C : Finset (Fin m)}
    (ha : 1 ≤ a) (han : a ≤ n) (hs : 0 < s) (hL : L ≤ heightBound n a s)
    (hobs : ObserverConditions C (selectedTail n a s L)) :
    L ≤ longestPrefix C cycleDistance cycleDepth n a s := by
  apply (le_longestPrefix_iff C cycleDistance cycleDepth n a s L).mpr
  exact ⟨hL, (mixedTests_on_prefix_iff ha han hs hL).mpr
    ⟨hobs.mixed_pair_cycle, hobs.mixed_pair_tail⟩⟩

/-- The full attached path occurs at cycle index zero, start one, and step one. -/
theorem attachedPath_mem_candidates {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∃ i ∈ candidateIndices m n, candidate n i = attachedPath hm n := by
  let z : Fin m := ⟨0, by omega⟩
  let i : CandidateIndex m := ⟨{z}, 1, 1⟩
  refine ⟨i, mem_candidateIndices_iff.mpr ⟨Or.inl ⟨z, rfl⟩,
    Or.inr ⟨le_rfl, hn, le_rfl, hn, rfl⟩⟩, ?_⟩
  have htail : selectedTail n 1 1 n = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact mem_selectedTail_iff.mpr ⟨j.val, j.isLt, by
      simpa only [height, Nat.mul_one] using Nat.add_comm j.val 1⟩
  have hbound : heightBound n 1 1 = n := by
    simp only [heightBound, Nat.div_one]
    omega
  have hpath : IsDDD (({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n))) :=
    attachedPath_isDDD hm
  have hobs := ((isDDD_disjSum_iff hm _ _).mp hpath).2.2
  rw [← htail] at hobs
  have hlo := le_longestPrefix_of_observers le_rfl hn Nat.one_pos hbound.symm.le hobs
  have hhi := (longestPrefix_spec ({z} : Finset (Fin m)) cycleDistance cycleDepth n 1 1).1
  have hlen : longestPrefix ({z} : Finset (Fin m)) cycleDistance cycleDepth n 1 1 = n :=
    le_antisymm (hhi.trans_eq hbound) hlo
  change ({z} : Finset (Fin m)).disjSum
    (selectedTail n 1 1 (candidateLength n i)) = ({z} : Finset (Fin m)).disjSum Finset.univ
  have hiLen : candidateLength n i = n := by simpa [candidateLength, i] using hlen
  rw [hiLen, htail]

theorem candidateIndices_nonempty {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (candidateIndices m n).Nonempty := by
  obtain ⟨i, hi, _⟩ := attachedPath_mem_candidates hm hn
  exact ⟨i, hi⟩

private theorem exists_exact_tail_prefix {n : ℕ} {T : Finset (Fin n)}
    (hne : T.Nonempty) (hmid : TailMidpointClosed T) :
    ∃ a s : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ s ∧ s ≤ n ∧ s % 2 = 1 ∧
      T.card ≤ heightBound n a s ∧ T = selectedTail n a s T.card := by
  have hpos : 0 < T.card := Finset.card_pos.mpr hne
  have hshape : ∃ a s : ℕ, s % 2 = 1 ∧ (T.card < 2 → s = 1) ∧
      ∀ h : ℕ, h ∈ T.image tailHeight ↔ ∃ k < T.card, h = height a s k := by
    by_cases hsize : 2 ≤ T.card
    · obtain ⟨a, s, hodd, hprog⟩ := tail_heights_progression hmid hsize
      exact ⟨a, s, hodd, fun h => (h.not_ge hsize).elim, hprog⟩
    · have hone : T.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
      refine ⟨tailHeight i, 1, by decide, fun _ => rfl, ?_⟩
      intro h
      simp only [Finset.image_singleton, Finset.mem_singleton, Finset.card_singleton]
      constructor
      · intro he
        exact ⟨0, by omega, by simpa only [height, Nat.zero_mul, Nat.add_zero] using he⟩
      · rintro ⟨k, hk, he⟩
        have hk0 : k = 0 := by omega
        simpa only [hk0, height, Nat.zero_mul, Nat.add_zero] using he
  obtain ⟨a, s, hodd, hsingle, hprog⟩ := hshape
  have hheight (k : ℕ) (hk : k < T.card) : 1 ≤ height a s k ∧ height a s k ≤ n := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp ((hprog (height a s k)).mpr ⟨k, hk, rfl⟩)
    have hi := i.isLt
    unfold tailHeight at he
    omega
  have ha : 1 ≤ a := by simpa [height] using (hheight 0 hpos).1
  have han : a ≤ n := by simpa [height] using (hheight 0 hpos).2
  have hs : 1 ≤ s := by omega
  have hsn : s ≤ n := by
    by_cases hsize : 2 ≤ T.card
    · have he := (hheight 1 (by omega)).2
      simp only [height, Nat.one_mul] at he
      omega
    · rw [hsingle (by omega)]
      exact ha.trans han
  have hbound : T.card ≤ heightBound n a s := by
    by_contra h
    have hk : heightBound n a s < T.card := by omega
    exact (lt_irrefl _) ((index_lt_heightBound_iff ha han hs _).mpr (hheight _ hk))
  refine ⟨a, s, ha, han, hs, hsn, hodd, hbound, ?_⟩
  ext i
  rw [mem_selectedTail_iff]
  change (i ∈ T ↔ ∃ k < T.card, tailHeight i = height a s k)
  rw [← hprog (tailHeight i)]
  constructor
  · exact fun hi => Finset.mem_image_of_mem _ hi
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    change j.val + 1 = i.val + 1 at he
    have hji : j = i := Fin.ext (Nat.add_right_cancel he)
    exact hji ▸ hj

/-- Every native DDD set is contained in one of the arithmetic candidates. -/
theorem exists_candidate_superset {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (S : Finset (Vertex m n)) (hS : IsDDD S) :
    ∃ i ∈ candidateIndices m n, S ⊆ candidate n i := by
  rcases S.toLeft.eq_empty_or_nonempty with hC | hC
  · obtain ⟨i, hi, he⟩ := attachedPath_mem_candidates hm hn
    exact ⟨i, hi, he.symm ▸ subset_attachedPath_of_toLeft_empty hm hC⟩
  · have hadm := hS.admissibleCyclePart hm hn hC
    rcases S.toRight.eq_empty_or_nonempty with hT | hT
    · refine ⟨⟨S.toLeft, 0, 1⟩, mem_candidateIndices_iff.mpr
        ⟨hadm, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      change S ⊆ S.toLeft.disjSum (selectedTail n 0 1 0)
      rw [selectedTail_zero, Finset.subset_disjSum, hT]
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
    · have hobs := ((isDDD_iff_observerConditions hm S).mp hS).2.2
      obtain ⟨a, s, ha, han, hs, hsn, hodd, hL, hprefix⟩ :=
        exists_exact_tail_prefix hT hobs.tail_midpoint
      let i : CandidateIndex m := ⟨S.toLeft, a, s⟩
      refine ⟨i, mem_candidateIndices_iff.mpr ⟨hadm, Or.inr ⟨ha, han, hs, hsn, hodd⟩⟩, ?_⟩
      have hprefixObs : ObserverConditions S.toLeft (selectedTail n a s S.toRight.card) := by
        rw [← hprefix]
        exact hobs
      have hle := le_longestPrefix_of_observers ha han hs hL hprefixObs
      change S ⊆ S.toLeft.disjSum (selectedTail n a s (candidateLength n i))
      have hlen : candidateLength n i = longestPrefix S.toLeft cycleDistance cycleDepth n a s := by
        simp [candidateLength, i, show a ≠ 0 by omega]
      rw [hlen]
      apply Finset.subset_disjSum.mpr
      refine ⟨Finset.Subset.rfl, ?_⟩
      intro j hj
      rw [hprefix] at hj
      obtain ⟨k, hk, he⟩ := mem_selectedTail_iff.mp hj
      exact mem_selectedTail_iff.mpr ⟨k, hk.trans_le hle, he⟩

/-- The maximal candidates recover exactly the inclusion-maximal native DDD sets. -/
theorem maximal_isDDD_iff_mem_candidates {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {S : Finset (Vertex m n)} :
    Maximal IsDDD S ↔ S ∈ FiniteCandidates.maximalCandidates (candidateIndices m n) (candidate n) :=
  FiniteCandidates.maximal_iff_mem_maximalCandidates (candidateIndices m n) (candidate n)
    (fun _ => candidate_isDDD hm) (exists_candidate_superset hm hn)

/-- The full attached path is a retained candidate of order `n + 1`. -/
theorem exists_maximal_candidate_card_tail_add_one {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∃ i ∈ candidateIndices m n, Maximal IsDDD (candidate n i) ∧ (candidate n i).card = n + 1 := by
  obtain ⟨i, hi, he⟩ := attachedPath_mem_candidates hm hn
  refine ⟨i, hi, ?_⟩
  rw [he]
  exact ⟨attachedPath_maximal hm hn, attachedPath_card hm⟩

end AlsinaiAhmed.Tadpole
