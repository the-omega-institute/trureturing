/- GID: D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sorting each target block gives the unique minimum-inversion atom below a face. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
import Mathlib.Data.Fin.Tuple.Sort

/-! The bottom edge and the first merge in Rossi's face lattice. -/

namespace Rossi.BottomIntervals

open Finset CutLocality D5.S3.Combinatorics.Graph.PrefixHamming

/-- The singleton blocks of a permutation, listed in permutation order. -/
def atomPartition {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) : OrderedPartition n where
  separators := n - 1
  blockOf a := ⟨(p.symm a).val, by have := (p.symm a).isLt; omega⟩
  onto i := by
    have hi := i.isLt
    refine ⟨p ⟨i.val, by omega⟩, Fin.ext ?_⟩
    simp

private theorem atomPartition_cut {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (i : Fin (atomPartition hn p).separators) :
    (atomPartition hn p).cut i = prefixSet p (i.val + 1) := by
  ext a
  rw [mem_prefix]
  simp only [OrderedPartition.cut, mem_filter, mem_univ, true_and]
  change (p.symm a).val ≤ i.val ↔ (p.symm a).val < i.val + 1
  omega

theorem atomPartition_toCuts {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (atomPartition hn p).toCuts = flag p := by
  apply CutChain.ext_cuts
  ext c
  change c ∈ univ.image (atomPartition hn p).cut ↔
    c ∈ univ.image (fun d : Rank n => prefixSet p d.val.val)
  simp only [mem_image, mem_univ, true_and, atomPartition_cut]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < n - 1 := i.isLt
    exact ⟨⟨⟨i.val + 1, by have h : i.val + 1 ≤ n - 1 := hi; omega⟩, Nat.succ_pos _⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    have hp := d.property
    have hd := d.val.isLt
    refine ⟨⟨d.val.val - 1, by change d.val.val - 1 < n - 1; omega⟩, ?_⟩
    change prefixSet p (d.val.val - 1 + 1) = prefixSet p d.val.val
    rw [show d.val.val - 1 + 1 = d.val.val by omega]

theorem rank_atom {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    rank (atom p) = 0 := by
  change rank (flag p : Face n) = 0
  rw [← atomPartition_toCuts hn p, OrderedPartition.rank_toCuts]
  change (n : ℤ) - (↑(n - 1 + 1) : ℤ) = 0
  rw [show n - 1 + 1 = n by omega, sub_self]

/-- A permutation is below a target exactly when its block indices are nondecreasing. -/
private theorem atom_le_iff_monotone {n : ℕ} (target : OrderedPartition n)
    (p : Equiv.Perm (Fin n)) :
    atom p ≤ (target.toCuts : Face n) ↔ Monotone (target.blockOf ∘ p) := by
  have hn : 1 ≤ n := by
    obtain ⟨a, _⟩ := target.onto 0
    have := a.isLt
    omega
  change (flag p : Face n) ≤ (target.toCuts : Face n) ↔ _
  rw [← atomPartition_toCuts hn p, WithBot.coe_le_coe, ← mergesAdjacent_iff]
  constructor
  · rintro ⟨f, hf, _, he⟩ i j hij
    change target.blockOf (p i) ≤ target.blockOf (p j)
    rw [← he, ← he]
    apply hf
    change (p.symm (p i)).val ≤ (p.symm (p j)).val
    simpa using hij
  · intro hm
    have hsize : (atomPartition hn p).separators + 1 = n := by
      change n - 1 + 1 = n
      omega
    let position := Fin.cast hsize
    have hpos (a : Fin n) : position ((atomPartition hn p).blockOf a) = p.symm a :=
      Fin.ext rfl
    refine ⟨target.blockOf ∘ p ∘ position, hm.comp (fun _ _ h => h), ?_, ?_⟩
    · intro b
      obtain ⟨a, ha⟩ := target.onto b
      exact ⟨(atomPartition hn p).blockOf a, by simpa [hpos] using ha⟩
    · intro a
      change target.blockOf (p (position ((atomPartition hn p).blockOf a))) = target.blockOf a
      rw [hpos, p.apply_symm_apply]

/-- The permutation obtained by listing each target block in increasing order. -/
def sortedAtom {n : ℕ} (target : OrderedPartition n) : Equiv.Perm (Fin n) :=
  Tuple.sort target.blockOf

private theorem sortedAtom_le {n : ℕ} (target : OrderedPartition n) :
    atom (sortedAtom target) ≤ (target.toCuts : Face n) :=
  (atom_le_iff_monotone target _).2 (Tuple.monotone_sort _)

private theorem sortedAtom_increasing {n : ℕ} (target : OrderedPartition n)
    {i j : Fin n} (hij : i < j)
    (hblock : target.blockOf (sortedAtom target i) = target.blockOf (sortedAtom target j)) :
    sortedAtom target i < sortedAtom target j :=
  (Tuple.eq_sort_iff.mp (rfl : sortedAtom target = Tuple.sort target.blockOf)).2 i j hij hblock

/-- Inverted pairs indexed by their values, with the larger value first. -/
def inversionPairs {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => ab.2 < ab.1 ∧ p.symm ab.1 < p.symm ab.2

def inversionCount {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := (inversionPairs p).card

theorem inversionCount_eq_card_positions {n : ℕ} (p : Equiv.Perm (Fin n)) :
    inversionCount p =
      (univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ p ij.2 < p ij.1).card := by
  let e := (p.prodCongr p).toEmbedding
  have he : (univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ p ij.2 < p ij.1).map e =
      inversionPairs p := by
    ext ab
    rcases ab with ⟨a, b⟩
    simp only [mem_map, inversionPairs, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hij, hji⟩, h⟩
      change (p i, p j) = (a, b) at h
      cases h
      simpa only [Equiv.symm_apply_apply] using And.intro hji hij
    · rintro ⟨hba, hab⟩
      exact ⟨p.symm a, p.symm b, ⟨hab, by simpa using hba⟩,
        Prod.ext (p.apply_symm_apply a) (p.apply_symm_apply b)⟩
  rw [inversionCount, ← he, card_map]

private theorem cross_block_positions {n : ℕ} {target : OrderedPartition n}
    {p : Equiv.Perm (Fin n)} (hp : atom p ≤ (target.toCuts : Face n))
    {a b : Fin n} (hab : target.blockOf a < target.blockOf b) :
    p.symm a < p.symm b := by
  by_contra! h
  have hm := (atom_le_iff_monotone target p).1 hp h
  exact hab.not_ge (by simpa [Function.comp_apply] using hm)

private theorem sortedAtom_inversionPairs {n : ℕ} (target : OrderedPartition n) :
    inversionPairs (sortedAtom target) =
      univ.filter fun ab => ab.2 < ab.1 ∧ target.blockOf ab.1 < target.blockOf ab.2 := by
  let p := sortedAtom target
  ext ab
  rcases ab with ⟨a, b⟩
  simp only [inversionPairs, mem_filter, mem_univ, true_and, and_congr_right_iff]
  intro hba
  constructor
  · intro hpos
    have hle := (atom_le_iff_monotone target p).1 (sortedAtom_le target) hpos.le
    have hle' : target.blockOf a ≤ target.blockOf b := by
      simpa [Function.comp_apply, p] using hle
    refine lt_of_le_of_ne hle' ?_
    intro hblock
    have hblock' : target.blockOf (p (p.symm a)) = target.blockOf (p (p.symm b)) := by
      simpa only [Equiv.apply_symm_apply] using hblock
    have hh : p (p.symm a) < p (p.symm b) := sortedAtom_increasing target hpos hblock'
    exact hba.not_gt (by simpa only [Equiv.apply_symm_apply] using hh)
  · exact cross_block_positions (sortedAtom_le target)

private theorem inversionPairs_decomposition {n : ℕ} {target : OrderedPartition n}
    {p : Equiv.Perm (Fin n)} (hp : atom p ≤ (target.toCuts : Face n)) :
    inversionPairs p = inversionPairs (sortedAtom target) ∪
      (inversionPairs p).filter (fun ab => target.blockOf ab.1 = target.blockOf ab.2) := by
  rw [sortedAtom_inversionPairs]
  ext ab
  simp only [mem_union, mem_filter, inversionPairs,
    mem_univ, true_and]
  constructor
  · rintro ⟨hval, hpos⟩
    have hle := (atom_le_iff_monotone target p).1 hp hpos.le
    have hblock : target.blockOf ab.1 ≤ target.blockOf ab.2 := by
      simpa [Function.comp_apply] using hle
    exact hblock.eq_or_lt.elim (fun he => Or.inr ⟨⟨hval, hpos⟩, he⟩)
      (fun hl => Or.inl ⟨hval, hl⟩)
  · rintro (⟨hval, hblock⟩ | ⟨h, _⟩)
    · exact ⟨hval, cross_block_positions hp hblock⟩
    · exact h

/-- Every other atom below the target has strictly more inversions. -/
theorem sortedAtom_unique_minimum {n : ℕ} (target : OrderedPartition n) :
    (⊥ : Face n) ⋖ atom (sortedAtom target) ∧
    atom (sortedAtom target) ≤ (target.toCuts : Face n) ∧
    ∀ p : Equiv.Perm (Fin n), atom p ≤ (target.toCuts : Face n) →
      p ≠ sortedAtom target → inversionCount (sortedAtom target) < inversionCount p := by
  refine ⟨(bottom_cover_iff_flag _).2 ⟨_, rfl⟩, sortedAtom_le target, ?_⟩
  intro p hp hne
  apply card_lt_card
  have hsub : inversionPairs (sortedAtom target) ⊆ inversionPairs p := by
    rw [inversionPairs_decomposition hp]
    exact subset_union_left
  refine (ssubset_iff_of_subset hsub).2 ?_
  have hunsorted : ¬ ∀ i j : Fin n, i < j →
      target.blockOf (p i) = target.blockOf (p j) → p i < p j := fun h =>
    hne (Tuple.eq_sort_iff.2 ⟨(atom_le_iff_monotone _ _).1 hp, h⟩)
  push Not at hunsorted
  obtain ⟨i, j, hij, hblock, hval⟩ := hunsorted
  have hdesc : p j < p i :=
    lt_of_le_of_ne hval (fun he => hij.ne (p.injective he).symm)
  refine ⟨(p i, p j), ?_, ?_⟩
  · simpa [inversionPairs] using And.intro hdesc hij
  · simp [sortedAtom_inversionPairs, hblock]

/-- Noninverted pairs indexed by their values, with the larger value first. -/
private def noninversionPairs {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => ab.2 < ab.1 ∧ p.symm ab.2 < p.symm ab.1

private theorem card_valuePairs (n : ℕ) :
    (univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1).card = Nat.choose n 2 := by
  let source := univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1
  let pair (ab : Fin n × Fin n) : Finset (Fin n) := {ab.1, ab.2}
  have hinj : Set.InjOn pair (↑source : Set (Fin n × Fin n)) := by
    intro ab hab cd hcd he
    have hba : ab.2 < ab.1 := (mem_filter.mp hab).2
    have hdc : cd.2 < cd.1 := (mem_filter.mp hcd).2
    have hmax : ∀ xy : Fin n × Fin n, xy.2 < xy.1 →
        (pair xy).max' (insert_nonempty _ _) = xy.1 := fun xy h =>
      (max'_pair _ _).trans (max_eq_left h.le)
    have hmin : ∀ xy : Fin n × Fin n, xy.2 < xy.1 →
        (pair xy).min' (insert_nonempty _ _) = xy.2 := fun xy h =>
      (min'_pair _ _).trans (min_eq_right h.le)
    refine Prod.ext ?_ ?_
    · rw [← hmax ab hba, ← hmax cd hdc]
      congr 1
    · rw [← hmin ab hba, ← hmin cd hdc]
      congr 1
  have himage : source.image pair = (univ : Finset (Fin n)).powersetCard 2 := by
    ext s
    rw [mem_image, mem_powersetCard_univ]
    constructor
    · rintro ⟨ab, hab, rfl⟩
      exact card_pair ((mem_filter.mp hab).2.ne.symm)
    · intro hs
      obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hs
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, h⟩, pair_comm _ _⟩
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  calc
    source.card = (source.image pair).card := (card_image_of_injOn hinj).symm
    _ = Nat.choose n 2 := by rw [himage, card_powersetCard, card_univ, Fintype.card_fin]

theorem inversionCount_add_noninversionCount {n : ℕ} (p : Equiv.Perm (Fin n)) :
    inversionCount p + (noninversionPairs p).card = Nat.choose n 2 := by
  let source := univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1
  let inverted (ab : Fin n × Fin n) := p.symm ab.1 < p.symm ab.2
  have hInv : source.filter inverted = inversionPairs p := by
    ext ab
    simp [source, inverted, inversionPairs]
  have hNon : source.filter (fun ab => ¬ inverted ab) = noninversionPairs p := by
    ext ab
    simp only [source, inverted, noninversionPairs, mem_filter, mem_univ, true_and]
    refine and_congr_right fun hval => ?_
    rw [not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (fun he => hval.ne (p.symm.injective he)), le_of_lt⟩
  rw [inversionCount, ← hInv, ← hNon, card_filter_add_card_filter_not]
  exact card_valuePairs n

/-- The position immediately before the cut of rank `d`. -/
private def leftPos {n : ℕ} (d : Rank n) : Fin n :=
  ⟨d.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) d.val.isLt⟩

private theorem leftPos_lt {n : ℕ} (d : Rank n) : leftPos d < d.val := by
  have hd := d.property
  change d.val.val - 1 < d.val.val
  omega

private theorem atom_cutRank_val {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (i : Fin (atomPartition hn p).separators) :
    (cutRank (atomPartition hn p) i).val.val = i.val + 1 := by
  have hi : i.val + 1 ≤ n - 1 := i.isLt
  change ((atomPartition hn p).cut i).card = i.val + 1
  rw [atomPartition_cut, prefix_card p (by omega)]

def atomCutIndex {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (d : Rank n) : Fin (atomPartition hn p).separators :=
  ⟨d.val.val - 1, by
    have hpos := d.property
    have hlt := d.val.isLt
    change d.val.val - 1 < n - 1
    omega⟩

theorem atom_cutRank_index {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (d : Rank n) : cutRank (atomPartition hn p) (atomCutIndex hn p d) = d := by
  have hd := d.property
  apply Subtype.ext
  apply Fin.ext
  rw [atom_cutRank_val]
  change d.val.val - 1 + 1 = d.val.val
  omega

theorem atom_occupied {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (d : Rank n) :
    d ∈ occupied (flag p) := by
  rw [← atomPartition_toCuts hn p, mem_occupied_iff_cutRank]
  exact ⟨atomCutIndex hn p d, atom_cutRank_index hn p d⟩

/-- A good rank is occupied and its cut is good. -/
def GoodAtRank {n : ℕ} (p : OrderedPartition n) (d : Rank n) : Prop :=
  d ∈ occupied p.toCuts ∧ ¬ BadAtRank p d

private theorem atom_badAtRank_iff_descent {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (d : Rank n) : BadAtRank (atomPartition hn p) d ↔ p d.val < p (leftPos d) := by
  let i := atomCutIndex hn p d
  have hi : cutRank (atomPartition hn p) i = d := atom_cutRank_index hn p d
  rw [← hi, badAtRank_cutRank]
  rw [hi]
  change (∃ a b : Fin n, (p.symm a).val = i.val ∧
    (p.symm b).val = i.val + 1 ∧ b < a) ↔ p d.val < p (leftPos d)
  have hd := d.property
  have hpos : i.val + 1 = d.val.val := by
    change d.val.val - 1 + 1 = d.val.val
    omega
  constructor
  · rintro ⟨a, b, ha, hb, hba⟩
    have ha' : p.symm a = leftPos d := Fin.ext ha
    have hb' : p.symm b = d.val := Fin.ext (hb.trans hpos)
    rw [← ha', ← hb', p.apply_symm_apply, p.apply_symm_apply]
    exact hba
  · intro h
    refine ⟨p (leftPos d), p d.val, ?_, ?_, h⟩
    · rw [p.symm_apply_apply]
      rfl
    · rw [p.symm_apply_apply, hpos]

private theorem atom_goodAtRank_iff_ascent {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (d : Rank n) : GoodAtRank (atomPartition hn p) d ↔ p (leftPos d) < p d.val := by
  rw [GoodAtRank, atomPartition_toCuts, and_iff_right (atom_occupied hn p d),
    atom_badAtRank_iff_descent, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (fun he => (leftPos_lt d).ne (p.injective he)), le_of_lt⟩

private noncomputable def badRanks {n : ℕ} (p : OrderedPartition n) : Finset (Rank n) := by
  classical
  exact (occupied p.toCuts).filter (BadAtRank p)

private noncomputable def goodRanks {n : ℕ} (p : OrderedPartition n) : Finset (Rank n) := by
  classical
  exact (occupied p.toCuts).filter (GoodAtRank p)

theorem mem_badRanks {n : ℕ} {p : OrderedPartition n} {d : Rank n} :
    d ∈ badRanks p ↔ BadAtRank p d := by
  simp only [badRanks, mem_filter, and_iff_right_iff_imp]
  rintro ⟨i, rfl, _⟩
  exact mem_occupied_iff_cutRank.mpr ⟨i, rfl⟩

theorem mem_goodRanks {n : ℕ} {p : OrderedPartition n} {d : Rank n} :
    d ∈ goodRanks p ↔ GoodAtRank p d := by
  simp only [goodRanks, mem_filter, and_iff_right_iff_imp]
  exact And.left

noncomputable def badRight {n : ℕ} (p : OrderedPartition n) (d : Rank n) : ℕ :=
  ((badRanks p).filter fun e => d < e).card

noncomputable def goodRight {n : ℕ} (p : OrderedPartition n) (d : Rank n) : ℕ :=
  ((goodRanks p).filter fun e => d < e).card

private theorem atom_badRanks_le_inversionCount {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (badRanks (atomPartition hn p)).card ≤ inversionCount p := by
  rw [inversionCount_eq_card_positions]
  apply card_le_card_of_injOn (fun d : Rank n => (leftPos d, d.val))
  · intro d hd
    have hdesc := (atom_badAtRank_iff_descent hn p d).mp (mem_badRanks.mp hd)
    exact mem_filter.mpr ⟨mem_univ _, leftPos_lt d, hdesc⟩
  · intro d _ e _ he
    exact Subtype.ext (congrArg Prod.snd he)

private theorem atom_goodRanks_le_noninversionCount {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (goodRanks (atomPartition hn p)).card ≤ (noninversionPairs p).card := by
  apply card_le_card_of_injOn (fun d : Rank n => (p d.val, p (leftPos d)))
  · intro d hd
    have hasc := (atom_goodAtRank_iff_ascent hn p d).mp (mem_goodRanks.mp hd)
    simpa [noninversionPairs] using And.intro hasc (leftPos_lt d)
  · intro d _ e _ he
    exact Subtype.ext (p.injective (congrArg Prod.fst he))

private theorem card_filter_right_add_one_le {n : ℕ} {s : Finset (Rank n)} {d : Rank n}
    (hd : d ∈ s) : (s.filter fun e => d < e).card + 1 ≤ s.card := by
  classical
  have hnot : d ∉ s.filter (fun e => d < e) := by simp
  rw [← card_insert_of_notMem hnot]
  exact card_le_card (insert_subset_iff.mpr ⟨hd, filter_subset _ _⟩)

theorem goodRight_add_one_le_noninversions {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) (hgood : GoodAtRank (atomPartition hn p) d) :
    goodRight (atomPartition hn p) d + 1 ≤ Nat.choose n 2 - inversionCount p := by
  have hle := (card_filter_right_add_one_le (mem_goodRanks.mpr hgood)).trans
    (atom_goodRanks_le_noninversionCount hn p)
  have htotal := inversionCount_add_noninversionCount p
  change goodRight (atomPartition hn p) d + 1 ≤ _ at hle
  omega

private theorem badRight_add_one_le_inversions {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) (hbad : BadAtRank (atomPartition hn p) d) :
    badRight (atomPartition hn p) d + 1 ≤ inversionCount p :=
  (card_filter_right_add_one_le (mem_badRanks.mpr hbad)).trans
    (atom_badRanks_le_inversionCount hn p)

/-- Strict merge label at a present, stable cut rank. -/
noncomputable def strictMergeLabel {n : ℕ} (p : OrderedPartition n) (d : Rank n) : ℤ := by
  classical
  exact if BadAtRank p d then rank (p.toCuts : Face n) + badRight p d
    else (Nat.choose n 2 : ℤ) - goodRight p d

/-- The weak convention subtracts source rank from each merge label. -/
private noncomputable def weakMergeLabel {n : ℕ} (p : OrderedPartition n) (d : Rank n) : ℤ :=
  strictMergeLabel p d - rank (p.toCuts : Face n)

private theorem atom_weakMergeLabel_eq_strict {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) :
    weakMergeLabel (atomPartition hn p) d = strictMergeLabel (atomPartition hn p) d := by
  rw [weakMergeLabel, atomPartition_toCuts, show rank (flag p : Face n) = 0 from rank_atom hn p,
    sub_zero]

theorem inversionCount_lt_first_good_label {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) (hgood : GoodAtRank (atomPartition hn p) d) :
    (inversionCount p : ℤ) < strictMergeLabel (atomPartition hn p) d := by
  have h := goodRight_add_one_le_noninversions hn p d hgood
  have htotal := inversionCount_add_noninversionCount p
  rw [strictMergeLabel, ite_eq_right hgood.2]
  omega

theorem first_bad_label_lt_inversionCount {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) (hbad : BadAtRank (atomPartition hn p) d) :
    strictMergeLabel (atomPartition hn p) d < (inversionCount p : ℤ) := by
  have h := badRight_add_one_le_inversions hn p d hbad
  rw [strictMergeLabel, ite_eq_left hbad, atomPartition_toCuts,
    show rank (flag p : Face n) = 0 from rank_atom hn p, zero_add]
  omega

private theorem partition_mem_cut {n : ℕ} (p : OrderedPartition n)
    (i : Fin p.separators) (a : Fin n) :
    a ∈ p.cut i ↔ (p.blockOf a).val ≤ i.val := by
  simp [OrderedPartition.cut]

/-- A cut of an atom survives in the target exactly at a boundary between target blocks. -/
private theorem not_free_iff_block_lt {n : ℕ} {target : OrderedPartition n}
    {p : Equiv.Perm (Fin n)} (hp : atom p ≤ (target.toCuts : Face n)) (d : Rank n) :
    d ∉ free target.toCuts ↔ target.blockOf (p (leftPos d)) < target.blockOf (p d.val) := by
  have hm := (atom_le_iff_monotone target p).1 hp
  have hle : flag p ≤ target.toCuts := WithBot.coe_le_coe.mp hp
  have hsub : target.toCuts.cuts ⊆ (flag p).cuts := hle
  rw [← prefix_mem_cuts_iff hsub d]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hl : p (leftPos d) ∈ target.cut i := by
      rw [hi, mem_prefix, p.symm_apply_apply]
      exact leftPos_lt d
    have hr : p d.val ∉ target.cut i := by
      rw [hi, mem_prefix, p.symm_apply_apply]
      exact lt_irrefl _
    exact ((partition_mem_cut _ _ _).mp hl).trans_lt
      (lt_of_not_ge (fun h => hr ((partition_mem_cut _ _ _).mpr h)))
  · intro h
    have hlt : (target.blockOf (p (leftPos d))).val < (target.blockOf (p d.val)).val := h
    let i : Fin target.separators := ⟨(target.blockOf (p (leftPos d))).val, by
      have := (target.blockOf (p d.val)).isLt
      omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    ext a
    rw [partition_mem_cut, mem_prefix]
    have hd := d.property
    constructor
    · intro ha
      by_contra! hpos
      have hle := hm (show d.val ≤ p.symm a from hpos)
      have hba : target.blockOf (p d.val) ≤ target.blockOf a := by
        simpa [Function.comp_apply] using hle
      have hc : target.blockOf a ≤ target.blockOf (p (leftPos d)) := ha
      exact h.not_ge (hba.trans hc)
    · intro ha
      have hpos : p.symm a ≤ leftPos d := by
        change (p.symm a).val ≤ d.val.val - 1
        omega
      have he := hm hpos
      simpa [i, Function.comp_apply] using he

private theorem free_iff_same_block {n : ℕ} {target : OrderedPartition n}
    {p : Equiv.Perm (Fin n)} (hp : atom p ≤ (target.toCuts : Face n)) (d : Rank n) :
    d ∈ free target.toCuts ↔ target.blockOf (p (leftPos d)) = target.blockOf (p d.val) := by
  have hle := (atom_le_iff_monotone target p).1 hp (leftPos_lt d).le
  rw [← not_not (a := d ∈ free target.toCuts), not_free_iff_block_lt hp, not_lt]
  exact ⟨fun h => le_antisymm hle h, fun h => h.ge⟩

/-- The first merge at rank `d` deletes the atom's prefix cut at that rank. -/
def firstMerge {n : ℕ} (p : Equiv.Perm (Fin n)) (d : Rank n) : CutChain n :=
  deleteCut (flag p) (prefixSet p d.val.val)

theorem firstMerge_eq_mergeAt {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) (d : Rank n) :
    firstMerge p d = (mergeAt (atomPartition hn p) (atomCutIndex hn p d)).toCuts := by
  rw [mergeAt_toCuts, atomPartition_toCuts, atomPartition_cut]
  unfold firstMerge
  have hd := d.property
  have he : (atomCutIndex hn p d).val + 1 = d.val.val := by
    change d.val.val - 1 + 1 = d.val.val
    omega
  rw [he]

private theorem free_iff_firstMerge {n : ℕ} {p : Equiv.Perm (Fin n)} {y : CutChain n}
    (hp : atom p ≤ (y : Face n)) (d : Rank n) :
    d ∈ free y ↔ atom p ⋖ (firstMerge p d : Face n) ∧ (firstMerge p d : Face n) ≤ (y : Face n) := by
  have hle : flag p ≤ y := WithBot.coe_le_coe.mp hp
  rw [WithBot.coe_le_coe, firstMerge, atom, ← availableCut_iff hle,
    mem_sdiff, and_iff_right (prefix_mem_flag p d), prefix_mem_cuts_iff hle d, not_not]

/-- Each first cover under the target deletes one uniquely determined free cut rank. -/
theorem first_cover_iff_existsUnique_rank {n : ℕ} {p : Equiv.Perm (Fin n)} {y z : CutChain n}
    (hp : atom p ≤ (y : Face n)) :
    atom p ⋖ (z : Face n) ∧ (z : Face n) ≤ (y : Face n) ↔
      ∃! d : Rank n, d ∈ free y ∧ z = firstMerge p d := by
  constructor
  · rintro ⟨hcover, hz⟩
    obtain ⟨c, ⟨hc, hdel⟩, hu⟩ := cover_iff_existsUnique_deleteCut.mp hcover
    obtain ⟨d, _, rfl⟩ := mem_image.mp hc
    change z = firstMerge p d at hdel
    have hd : d ∈ free y := (free_iff_firstMerge hp d).mpr (by rw [← hdel]; exact ⟨hcover, hz⟩)
    refine ⟨d, ⟨hd, hdel⟩, ?_⟩
    rintro e ⟨_, he⟩
    have hprefix := hu _ ⟨prefix_mem_flag p e, he⟩
    apply Subtype.ext
    apply Fin.ext
    simpa only [prefix_card p e.val.isLt, prefix_card p d.val.isLt] using
      congrArg Finset.card hprefix
  · rintro ⟨d, ⟨hd, rfl⟩, _⟩
    exact (free_iff_firstMerge hp d).mp hd

private theorem sortedAtom_good_of_free {n : ℕ} (hn : 1 ≤ n) (target : OrderedPartition n)
    (d : Rank n) (hd : d ∈ free target.toCuts) :
    GoodAtRank (atomPartition hn (sortedAtom target)) d :=
  (atom_goodAtRank_iff_ascent hn _ d).2
    (sortedAtom_increasing target (leftPos_lt d)
      ((free_iff_same_block (sortedAtom_le target) d).mp hd))

private theorem strictMono_of_adjacentRank {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (h : ∀ d : Rank n, f (leftPos d) < f d.val) : StrictMono f := by
  cases n with
  | zero => exact fun a => a.elim0
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    let d : Rank (k + 1) := ⟨i.succ, Nat.succ_pos _⟩
    have hleft : leftPos d = i.castSucc := Fin.ext (by simp [leftPos, d])
    exact hleft ▸ h d

/-- Every other atom below the target has a descent at an available first merge. -/
private theorem exists_free_bad_of_ne_sorted {n : ℕ} (hn : 1 ≤ n) {target : OrderedPartition n}
    {p : Equiv.Perm (Fin n)} (hp : atom p ≤ (target.toCuts : Face n))
    (hne : p ≠ sortedAtom target) :
    ∃ d : Rank n, d ∈ free target.toCuts ∧ BadAtRank (atomPartition hn p) d := by
  by_contra! h
  have hm := (atom_le_iff_monotone target p).1 hp
  let key (i : Fin n) : Fin (target.separators + 1) ×ₗ Fin n :=
    toLex (target.blockOf (p i), p i)
  have hkey : StrictMono key := by
    apply strictMono_of_adjacentRank
    intro d
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (hm (leftPos_lt d).le).eq_or_lt with he | hlt
    · have hd := (free_iff_same_block hp d).mpr he
      have hgood : GoodAtRank (atomPartition hn p) d :=
        ⟨atomPartition_toCuts hn p ▸ atom_occupied hn p d, h d hd⟩
      exact Or.inr ⟨he, (atom_goodAtRank_iff_ascent hn p d).mp hgood⟩
    · exact Or.inl hlt
  apply hne
  apply Tuple.eq_sort_iff.mpr
  refine ⟨hm, fun i j hij he => ?_⟩
  exact ((Prod.Lex.toLex_lt_toLex.mp (hkey hij)).resolve_left he.not_lt).2

/-- Every possible first merge from the sorted atom strictly increases both labels. -/
private theorem sortedAtom_first_merge_increases {n : ℕ} (hn : 1 ≤ n) (target : OrderedPartition n)
    (d : Rank n) (hd : d ∈ free target.toCuts) :
    (inversionCount (sortedAtom target) : ℤ) < strictMergeLabel (atomPartition hn (sortedAtom target)) d ∧
    (inversionCount (sortedAtom target) : ℤ) < weakMergeLabel (atomPartition hn (sortedAtom target)) d := by
  have h := inversionCount_lt_first_good_label hn _ d (sortedAtom_good_of_free hn target d hd)
  exact ⟨h, (atom_weakMergeLabel_eq_strict hn _ d).symm ▸ h⟩

/-- A bad first merge strictly decreases both labels. -/
private theorem bad_first_merge_decreases {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n))
    (d : Rank n) (hbad : BadAtRank (atomPartition hn p) d) :
    strictMergeLabel (atomPartition hn p) d < (inversionCount p : ℤ) ∧
    weakMergeLabel (atomPartition hn p) d < (inversionCount p : ℤ) := by
  have h := first_bad_label_lt_inversionCount hn p d hbad
  exact ⟨h, (atom_weakMergeLabel_eq_strict hn p d).symm ▸ h⟩

/-- The label of a native edge out of the bottom face. -/
noncomputable def bottomLabel {n : ℕ} {a : Face n} (ha : (⊥ : Face n) ⋖ a) : ℕ :=
  inversionCount ((permutationAtomsEquiv n).symm ⟨a, bot_covBy_iff.mp ha⟩)

theorem bottomLabel_atom {n : ℕ} (p : Equiv.Perm (Fin n)) (ha : (⊥ : Face n) ⋖ atom p) :
    bottomLabel ha = inversionCount p := by
  unfold bottomLabel
  have he : (permutationAtomsEquiv n) p = ⟨atom p, bot_covBy_iff.mp ha⟩ :=
    Subtype.ext rfl
  rw [← he, Equiv.symm_apply_apply]

/-- Sort the blocks of the native target and read them from left to right. -/
noncomputable def sortedAtomBelow {n : ℕ} (y : CutChain n) : Equiv.Perm (Fin n) :=
  if hn : 1 ≤ n then sortedAtom ((orderedPartitionsEquiv hn).symm y) else Equiv.refl _

private theorem sortedAtomBelow_of_pos {n : ℕ} (hn : 1 ≤ n) (y : CutChain n) :
    sortedAtomBelow y = sortedAtom ((orderedPartitionsEquiv hn).symm y) := by
  unfold sortedAtomBelow
  rw [dite_eq_left hn]

private theorem partitionOfTarget_toCuts {n : ℕ} (hn : 1 ≤ n) (y : CutChain n) :
    ((orderedPartitionsEquiv hn).symm y).toCuts = y :=
  (orderedPartitionsEquiv hn).apply_symm_apply y

theorem sortedAtomBelow_cover {n : ℕ} (y : CutChain n) :
    (⊥ : Face n) ⋖ atom (sortedAtomBelow y) :=
  (bottom_cover_iff_flag _).mpr ⟨sortedAtomBelow y, rfl⟩

theorem sortedAtomBelow_le {n : ℕ} (y : CutChain n) :
    atom (sortedAtomBelow y) ≤ (y : Face n) := by
  by_cases hn : 1 ≤ n
  · rw [sortedAtomBelow_of_pos hn y]
    simpa only [partitionOfTarget_toCuts] using
      sortedAtom_le ((orderedPartitionsEquiv hn).symm y)
  · have hz : n = 0 := by omega
    subst n
    apply WithBot.coe_le_coe.mpr
    change y.cuts ⊆ (flag (sortedAtomBelow y)).cuts
    intro c hc
    exact (Nat.not_lt_zero _ (y.proper c hc).2).elim

/-- The blockwise increasing permutation gives the unique least bottom edge under the target. -/
theorem bottomLabel_sortedAtomBelow_lt {n : ℕ} (y : CutChain n)
    {a : Face n} (ha : (⊥ : Face n) ⋖ a) (hay : a ≤ (y : Face n))
    (hne : a ≠ atom (sortedAtomBelow y)) :
    bottomLabel (sortedAtomBelow_cover y) < bottomLabel ha := by
  obtain ⟨p, rfl⟩ := (bottom_cover_iff_flag a).mp ha
  rw [bottomLabel_atom, bottomLabel_atom]
  by_cases hn : 1 ≤ n
  · have hperm : p ≠ sortedAtomBelow y := fun h => hne (congrArg atom h)
    rw [sortedAtomBelow_of_pos hn y] at hperm ⊢
    have hle : atom p ≤ (((orderedPartitionsEquiv hn).symm y).toCuts : Face n) := by
      simpa only [partitionOfTarget_toCuts] using hay
    exact (sortedAtom_unique_minimum _).2.2 p hle hperm
  · have hz : n = 0 := by omega
    subst n
    exact (hne (congrArg atom (Equiv.ext (fun i => i.elim0)))).elim

/-- Every actual first cover above the sorted atom increases the strict and weak labels. -/
theorem sortedAtomBelow_first_cover_increases {n : ℕ} (hn : 1 ≤ n)
    {y z : CutChain n} (hz : atom (sortedAtomBelow y) ⋖ (z : Face n))
    (hzy : (z : Face n) ≤ (y : Face n)) :
    ∃ d : Rank n, d ∈ free y ∧ z = firstMerge (sortedAtomBelow y) d ∧
      (bottomLabel (sortedAtomBelow_cover y) : ℤ) <
        strictMergeLabel (atomPartition hn (sortedAtomBelow y)) d ∧
      (bottomLabel (sortedAtomBelow_cover y) : ℤ) <
        weakMergeLabel (atomPartition hn (sortedAtomBelow y)) d := by
  obtain ⟨d, ⟨hd, hdz⟩, _⟩ :=
    (first_cover_iff_existsUnique_rank (sortedAtomBelow_le y)).mp ⟨hz, hzy⟩
  refine ⟨d, hd, hdz, ?_⟩
  rw [bottomLabel_atom, sortedAtomBelow_of_pos hn y]
  exact sortedAtom_first_merge_increases hn ((orderedPartitionsEquiv hn).symm y) d
    (by simpa only [partitionOfTarget_toCuts] using hd)

/-- A different atom under the target admits a bad first cover, and every bad first
cover decreases the strict and weak labels. -/
theorem other_atom_has_bad_first_cover {n : ℕ} (hn : 1 ≤ n)
    {y : CutChain n} {p : Equiv.Perm (Fin n)}
    (hp : atom p ≤ (y : Face n)) (hne : p ≠ sortedAtomBelow y) :
    (∃ d : Rank n, atom p ⋖ (firstMerge p d : Face n) ∧
      (firstMerge p d : Face n) ≤ (y : Face n) ∧ BadAtRank (atomPartition hn p) d) ∧
    ∀ (d : Rank n) (ha : (⊥ : Face n) ⋖ atom p), BadAtRank (atomPartition hn p) d →
      strictMergeLabel (atomPartition hn p) d < (bottomLabel ha : ℤ) ∧
      weakMergeLabel (atomPartition hn p) d < (bottomLabel ha : ℤ) := by
  constructor
  · let target := (orderedPartitionsEquiv hn).symm y
    have hle : atom p ≤ (target.toCuts : Face n) := by
      simpa only [target, partitionOfTarget_toCuts] using hp
    have hne' : p ≠ sortedAtom target := by
      simpa only [target, sortedAtomBelow_of_pos hn y] using hne
    obtain ⟨d, hd, hbad⟩ := exists_free_bad_of_ne_sorted hn hle hne'
    have hfree : d ∈ free y := by simpa only [target, partitionOfTarget_toCuts] using hd
    have hcover := (free_iff_firstMerge hp d).mp hfree
    exact ⟨d, hcover.1, hcover.2, hbad⟩
  · intro d ha hbad
    rw [bottomLabel_atom]
    exact bad_first_merge_decreases hn p d hbad

end Rossi.BottomIntervals
