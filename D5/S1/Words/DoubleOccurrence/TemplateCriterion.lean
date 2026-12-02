/- GID: D5/S1/Words/DoubleOccurrence/TemplateCriterion
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/TemplateCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boundary joins characterize accepted templates independently of the long lengths. -/

import D5.S1.Words.DoubleOccurrence.TemplateDeletion

namespace DoubleOccurrence
namespace Mate

theorem card_eq_two_mul_firsts (p : Mate n) : n = 2 * p.firsts.card := by
  classical
  have eq : p.firstsᶜ.card = p.firsts.card := by
    symm
    apply Finset.card_nbij (fun i => p i)
    · intro i hi
      have h := (p.mem_firsts_iff i).mp hi
      apply Finset.mem_compl.mpr
      rw [p.mem_firsts_iff, apply_apply]
      exact not_lt_of_ge h.le
    · exact p.involutive.injective.injOn
    · intro j hj
      have h : ¬ j < p j := fun h => Finset.mem_compl.mp hj ((p.mem_firsts_iff j).mpr h)
      refine ⟨p j, ?_, p.apply_apply j⟩
      change p j ∈ p.firsts
      rw [p.mem_firsts_iff, apply_apply]
      exact lt_of_le_of_ne (le_of_not_gt h) (p.ne_self j)
  have comp : p.firstsᶜ.card = n - p.firsts.card := by rw [Finset.card_compl, Fintype.card_fin]
  have bound : p.firsts.card ≤ n := (Finset.card_le_univ p.firsts).trans_eq (Fintype.card_fin n)
  omega

theorem pairClasses_card_eq_firsts_contract (p : Mate n) :
    p.pairClasses.card = p.contract.firsts.card := by
  classical
  let f (x : Fin n) := p.contract.firstOccurrence (p.startIndex x)
  have fiber (x y : Fin n) : f x = f y ↔ p.pairClass x = p.pairClass y := by
    change p.contract.firstOccurrence (p.startIndex x) =
      p.contract.firstOccurrence (p.startIndex y) ↔ _
    rw [p.contract.firstOccurrence_eq_iff, p.contract_index, startIndex_eq_iff,
      startIndex_eq_iff, pairClass_eq_iff]
  let read (C : Finset (Fin n)) (h : C ∈ p.pairClasses) : Fin p.starts.card :=
    f (Classical.choose (show ∃ x, p.pairClass x = C from by
      obtain ⟨x, -, he⟩ := Finset.mem_image.mp h
      exact ⟨x, he⟩))
  have read_eq (x : Fin n) (C : Finset (Fin n)) (h : C ∈ p.pairClasses)
      (he : p.pairClass x = C) : read C h = f x := by
    apply (fiber _ _).mpr
    exact (Classical.choose_spec (p := fun x => p.pairClass x = C) _).trans he.symm
  apply Finset.card_bij read
  · intro C h
    obtain ⟨x, -, he⟩ := Finset.mem_image.mp h
    rw [read_eq x C h he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro C hC D hD he
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hC
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hD
    rw [read_eq x C hC hx, read_eq y D hD hy] at he
    exact hx.symm.trans ((fiber x y).mp he |>.trans hy)
  · intro j hj
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
    let x := p.startPosition i
    have hx : p.pairClass x ∈ p.pairClasses := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨p.pairClass x, hx, ?_⟩
    rw [read_eq x _ hx rfl]
    simpa [f, x] using hi

theorem surviving_card (q : Mate k) (i : Fin k) : (q.surviving i).card = k - 2 := by
  have eq : q.surviving i = Finset.univ \ {i, q i} := by
    ext x
    simp [ne_eq]
  rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    Finset.card_pair (q.ne_self i).symm]

namespace Expansion

variable {q : Mate k}

theorem cardinal_bounds (d : Expansion q) (h : d.Accepts) :
    2 ≤ q.firsts.card ∧ q.firsts.card ≤ 4 := by
  have size := q.card_eq_two_mul_firsts
  have upper : k ≤ 8 := by
    let p := d.layout.expand
    let letters : p.RealizesList d.word := p.realizesList_leximinWord
    obtain ⟨r, words, comm⟩ := realizesList_at_length letters
    let l : d.Layout d.word.length :=
      { start := d.layout.start
        bounded := fun i => (d.layout.bounded i).trans_eq letters.1.symm
        separated := d.layout.separated
        touching := d.layout.touching
        covers := fun x => d.layout.covers (x.cast letters.1) }
    have real : l.Realizes r := by
      intro i o
      apply Fin.cast_injective letters.1
      rw [comm]
      exact d.layout.expand_realizes i o
    have iso := l.recoverIndices real ((l.maximal_iff real).mpr h.1)
    have e : k = r.starts.card := by simpa using Fintype.card_congr iso.toEquiv
    have bound := indexTwo_pairClasses_le_four d.word_occursTwice words
      ((d.word_indexTwo_iff_accepts h.1).mpr h)
    have eq := r.pairClasses_card_eq_firsts_contract
    have twice : r.starts.card = 2 * r.contract.firsts.card := r.contract.card_eq_two_mul_firsts
    omega
  obtain ⟨i, -, cut⟩ := h.2.2
  obtain ⟨j, ⟨t, step, -⟩, -⟩ := cut
  have hj := j.isLt
  have survivorCount := q.surviving_card i
  omega

/-- The boundary test depends only on singleton status and the reversal flag. -/
theorem boundaryJoins_congr {d e : Expansion q}
    (single : ∀ i, d.length i = 1 ↔ e.length i = 1)
    (rev : ∀ i, d.reversed i = e.reversed i) (i j : Fin k) :
    d.BoundaryJoins i j ↔ e.BoundaryJoins i j := by
  simp only [BoundaryJoins, single, rev]

theorem accepts_congr {d e : Expansion q}
    (single : ∀ i, d.length i = 1 ↔ e.length i = 1)
    (rev : ∀ i, d.reversed i = e.reversed i) :
    d.Accepts ↔ e.Accepts := by
  have eq (i j : Fin k) : d.BoundaryJoins i j ↔ e.BoundaryJoins i j :=
    boundaryJoins_congr single rev i j
  have deq (drop : Fin k) (i j : Fin (q.surviving drop).card) :
      (d.delete drop).BoundaryJoins i j ↔ (e.delete drop).BoundaryJoins i j :=
    boundaryJoins_congr (fun i => single (q.survivor drop i))
      (fun i => rev (q.survivor drop i)) i j
  simp only [Accepts, MaximalTemplate, OneCut, eq, deq]

instance (d : Expansion q) (i j : Fin k) : Decidable (d.BoundaryJoins i j) := by
  unfold BoundaryJoins
  infer_instance

/-- The joined occurrence boundaries, indexed by their right endpoint. -/
def joinedBoundaries (d : Expansion q) : Finset (Fin k) :=
  Finset.univ.filter (fun j => ∃ i : Fin k, i.val + 1 = j.val ∧ d.BoundaryJoins i j)

theorem maximalTemplate_iff_no_joins (d : Expansion q) :
    d.MaximalTemplate ↔ d.joinedBoundaries.card = 0 := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨i, step, join⟩ := (Finset.mem_filter.mp hj).2
    exact h i j step join
  · intro h i j step join
    have hj : j ∈ d.joinedBoundaries :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, step, join⟩
    rw [h] at hj
    exact Finset.notMem_empty _ hj

/-- With at least two occurrences, exactly one unjoined cut is equivalent to
all but one occurrence boundary joining. -/
theorem oneCut_iff_join_count (d : Expansion q) (hk : 2 ≤ k) :
    d.OneCut ↔ d.joinedBoundaries.card = k - 2 := by
  let all : Finset (Fin k) := Finset.univ.erase ⟨0, by omega⟩
  let missing := all \ d.joinedBoundaries
  have inAll (j : Fin k) : j ∈ all ↔ 0 < j.val := by
    simp only [all, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => Nat.pos_of_ne_zero (fun e => h (Fin.ext e)),
      fun h e => (Nat.ne_of_gt h) (congrArg Fin.val e)⟩
  have joinedSubset : d.joinedBoundaries ⊆ all := by
    intro j hj
    obtain ⟨i, step, -⟩ := (Finset.mem_filter.mp hj).2
    exact (inAll j).mpr (by omega)
  have mem_missing (j : Fin k) : j ∈ missing ↔
      ∃ i : Fin k, i.val + 1 = j.val ∧ ¬ d.BoundaryJoins i j := by
    rw [Finset.mem_sdiff, inAll]
    constructor
    · rintro ⟨pos, notJoined⟩
      let i : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
      have step : i.val + 1 = j.val := by dsimp [i]; omega
      exact ⟨i, step, fun hj => notJoined (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, step, hj⟩)⟩
    · rintro ⟨i, step, notJoined⟩
      refine ⟨by omega, fun hj => ?_⟩
      obtain ⟨t, ht, join⟩ := (Finset.mem_filter.mp hj).2
      have e : t = i := Fin.ext (by omega)
      exact notJoined (e ▸ join)
  have one : d.OneCut ↔ missing.card = 1 := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨j, hj, unique⟩
      refine ⟨j, ?_⟩
      ext t
      rw [mem_missing, Finset.mem_singleton]
      exact ⟨unique t, fun h => h.symm ▸ hj⟩
    · rintro ⟨j, eq⟩
      refine ⟨j, (mem_missing j).mp (eq.symm ▸ Finset.mem_singleton_self j), ?_⟩
      intro t ht
      have hm := (mem_missing t).mpr ht
      rwa [eq, Finset.mem_singleton] at hm
  have cards : missing.card = (k - 1) - d.joinedBoundaries.card := by
    rw [Finset.card_sdiff_of_subset joinedSubset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have countBound : d.joinedBoundaries.card ≤ k - 1 := by
    have h := Finset.card_le_card joinedSubset
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h
    exact h
  rw [one, cards]
  omega

/-- The numerical predicate used by the finite table for cores with at least
two paired letters. -/
theorem accepts_iff_join_counts (d : Expansion q) (hk : 4 ≤ k) :
    d.Accepts ↔ d.joinedBoundaries.card = 0 ∧
      ∃ i : Fin k, i < q i ∧ (d.delete i).joinedBoundaries.card = k - 4 := by
  have hcut : d.OneCut ↔ d.joinedBoundaries.card = k - 2 := d.oneCut_iff_join_count (by omega)
  have del (i : Fin k) :
      (d.delete i).OneCut ↔ (d.delete i).joinedBoundaries.card = k - 4 := by
    have hsize := q.surviving_card i
    have enough : 2 ≤ (q.surviving i).card := by omega
    have eq : (q.surviving i).card - 2 = k - 4 := by omega
    rw [(d.delete i).oneCut_iff_join_count enough, eq]
  simp only [Accepts, maximalTemplate_iff_no_joins, hcut, del]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.1]; omega, h.2⟩⟩

/-- Word size is the sum of the lengths of the first occurrences of the
contracted letters. -/
theorem word_length_eq (d : Expansion q) :
    d.word.length = 2 * (q.firsts.sum d.length) := by
  classical
  have h : d.word.length = d.prefixSize k := d.layout.expand.length_leximinWord
  rw [h, d.prefix_eq_sum k le_rfl]
  change Finset.univ.sum d.length = _
  have partition : q.firsts ∪ q.firstsᶜ = Finset.univ := by
    ext i
    simp
  have disjoint : Disjoint q.firsts q.firstsᶜ := by
    apply Finset.disjoint_left.mpr
    intro i hi hc
    exact (Finset.mem_compl.mp hc) hi
  have same : q.firsts.sum d.length = q.firstsᶜ.sum d.length := by
    apply Finset.sum_bij' (fun i _ => q i) (fun i _ => q i)
    · intro i hi
      apply Finset.mem_compl.mpr
      rw [q.mem_firsts_iff, apply_apply]
      exact not_lt_of_ge ((q.mem_firsts_iff i).mp hi).le
    · intro i hi
      rw [q.mem_firsts_iff, apply_apply]
      have h : ¬ i < q i := fun h => Finset.mem_compl.mp hi ((q.mem_firsts_iff _).mpr h)
      exact lt_of_le_of_ne (le_of_not_gt h) (q.ne_self i)
    · intro i _
      exact q.apply_apply i
    · intro i _
      exact q.apply_apply i
    · intro i _
      exact (d.length_mate i).symm
  rw [← partition, Finset.sum_union disjoint, ← same, two_mul]

/-- Minimal representative of the three length and orientation types. -/
def normalizeLengths (d : Expansion q) : Expansion q where
  length i := if d.length i = 1 then 1 else 2
  length_pos i := by split <;> decide
  length_mate i := by rw [d.length_mate]
  reversed := d.reversed
  reversed_mate := d.reversed_mate
  singleton_forward i h := by
    have e : d.length i = 1 := by
      by_contra hn
      have : (if d.length i = 1 then 1 else 2) = 1 := h
      rw [ite_eq_right hn] at this
      contradiction
    exact d.singleton_forward i e

theorem normalizeLengths_accepts (d : Expansion q) :
    d.normalizeLengths.Accepts ↔ d.Accepts := by
  refine accepts_congr (d := d.normalizeLengths) (e := d) ?_ (fun _ => rfl)
  intro i
  change (if d.length i = 1 then 1 else 2) = 1 ↔ d.length i = 1
  by_cases h : d.length i = 1 <;> simp [h]

end Expansion
end Mate

namespace ExpansionCode

/-- At fixed word size the code counts each paired length on its first
occurrence, and the word has twice that many positions. -/
noncomputable def acceptedSizeEquiv (size : ℕ) :
    {c : ExpansionCode // c.2.2.Accepts ∧ c.2.1.firsts.sum c.2.2.length = size} ≃
      {w : List ℕ // OccursTwice w ∧ Leximin w ∧ IndexTwo w ∧ w.length = 2 * size} :=
  Equiv.ofBijective (fun c => by
    let w := acceptedEquiv ⟨c.val, c.property.1⟩
    refine ⟨w.val, w.property.1, w.property.2.1, w.property.2.2, ?_⟩
    change c.val.word.length = 2 * size
    rw [show c.val.word.length = 2 * (c.val.2.1.firsts.sum c.val.2.2.length) from
      c.val.2.2.word_length_eq, c.property.2]) (by
    constructor
    · intro a b eq
      apply Subtype.ext
      have eq' : a.val.word = b.val.word := congrArg Subtype.val eq
      exact word_injective_of_maximal a.property.1.1 b.property.1.1 eq'
    · rintro ⟨w, twice, leximin, idx, length⟩
      obtain ⟨⟨c, ok⟩, eq⟩ := acceptedEquiv.surjective ⟨w, twice, leximin, idx⟩
      have e : c.word = w := congrArg Subtype.val eq
      have read : c.2.1.firsts.sum c.2.2.length = size := by
        have sizeEq : c.word.length = 2 * (c.2.1.firsts.sum c.2.2.length) := c.2.2.word_length_eq
        rw [e, length] at sizeEq
        omega
      exact ⟨⟨c, ok, read⟩, Subtype.ext e⟩)

end ExpansionCode

end DoubleOccurrence
