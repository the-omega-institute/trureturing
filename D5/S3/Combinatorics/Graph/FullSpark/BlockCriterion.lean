/- GID: D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/FullSpark/BlockCriterion
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: none
   digest: Disjoint closed-neighborhood block inequalities characterize admissible row selection. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! The closed-neighborhood surplus criterion for full-spark row selection. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace D5.FullSpark

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The allowed positions in the row at a vertex, including its free diagonal. -/
def closedRow (v : V) : Finset V := insert v (G.neighborFinset v)

/-- The closed neighborhood of a set of vertices. -/
def closedRows (s : Finset V) : Finset V := s.biUnion (closedRow G)

/-- The surplus in the closed neighborhood of each nonempty subset of the chosen rows. -/
def AdmissibleRows (k : ℕ) (I : Finset V) : Prop :=
  ∀ ⦃J : Finset V⦄, J ⊆ I → J.Nonempty → k + J.card ≤ (closedRows G J).card

/-- The neighborhood boundary inequality for every disjoint family of nonempty blocks. -/
def BlockInequalities (k : ℕ) : Prop :=
  ∀ blocks : Finset (Finset V),
    (↑blocks : Set (Finset V)).PairwiseDisjoint id →
    (∀ B ∈ blocks, B.Nonempty) → 2 ≤ blocks.card →
    k * (blocks.card - 1) ≤ ∑ B ∈ blocks, ((closedRows G B).card - B.card)

private theorem self_subset_closedRows (s : Finset V) : s ⊆ closedRows G s :=
  fun v hv => mem_biUnion.mpr ⟨v, hv, mem_insert_self v _⟩

private theorem closedRows_mono : Monotone (closedRows G) := by
  intro s t h v hv
  obtain ⟨x, hx, hxv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨x, h hx, hxv⟩

private theorem closedRows_union (s t : Finset V) :
    closedRows G (s ∪ t) = closedRows G s ∪ closedRows G t := by
  ext v
  simp only [closedRows, mem_biUnion, mem_union]
  constructor
  · rintro ⟨x, hx | hx, hxv⟩
    · exact Or.inl ⟨x, hx, hxv⟩
    · exact Or.inr ⟨x, hx, hxv⟩
  · rintro (⟨x, hx, hxv⟩ | ⟨x, hx, hxv⟩)
    · exact ⟨x, Or.inl hx, hxv⟩
    · exact ⟨x, Or.inr hx, hxv⟩

private theorem closedRows_insert (v : V) (s : Finset V) :
    closedRows G (insert v s) = closedRow G v ∪ closedRows G s := by
  rw [← singleton_union, closedRows_union]
  simp [closedRows]

/-- The closed row contains the neighbors and one additional diagonal position. -/
theorem closedRow_card (v : V) : (closedRow G v).card = G.degree v + 1 := by
  rw [closedRow, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

private theorem block_inequalities_of_rows {k : ℕ} {I : Finset V}
    (hdegree : ∀ v, k ≤ G.degree v) (hI : AdmissibleRows G k I)
    (hcard : I.card = Fintype.card V - k) : BlockInequalities G k := by
  classical
  intro blocks hdisj hnon ht
  have hlocal : ∀ B ∈ blocks, k ≤
      ((closedRows G B).card - B.card) + (B \ I).card := by
    intro B hB
    have hself := card_le_card (self_subset_closedRows G B)
    have hsplit : (B \ I).card + (B ∩ I).card = B.card := by
      rw [card_sdiff_add_card_inter]
    by_cases h : (B ∩ I).Nonempty
    · have hexpand := hI (inter_subset_right : B ∩ I ⊆ I) h
      have hmono := card_le_card (closedRows_mono G (inter_subset_left : B ∩ I ⊆ B))
      omega
    · obtain ⟨v, hv⟩ := hnon B hB
      have hv' : closedRow G v ⊆ closedRows G B :=
        fun _ hx => mem_biUnion.mpr ⟨v, hv, hx⟩
      have hsize := card_le_card hv'
      rw [closedRow_card] at hsize
      have he : (B ∩ I).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have hd := hdegree v
      omega
  have hunselected : (univ \ I : Finset V).card ≤ k := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, hcard]
    omega
  have hsum : (∑ B ∈ blocks, (B \ I).card) ≤ k := by
    have hd : (↑blocks : Set (Finset V)).PairwiseDisjoint (fun B => B \ I) :=
      fun A hA B hB hAB => (hdisj hA hB hAB).mono sdiff_subset sdiff_subset
    rw [← card_biUnion hd]
    apply (card_le_card ?_).trans hunselected
    intro v hv
    obtain ⟨B, _, hvB⟩ := mem_biUnion.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hvB).2⟩
  have h := sum_le_sum hlocal
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  change blocks.card * k ≤ _ at h
  rw [Nat.mul_comm blocks.card k] at h
  omega

private def Tight (k : ℕ) (I T : Finset V) : Prop :=
  T ⊆ I ∧ T.Nonempty ∧ (closedRows G T).card = k + T.card

private theorem tight_union {k : ℕ} {I A B : Finset V}
    (hI : AdmissibleRows G k I) (hA : Tight G k I A) (hB : Tight G k I B)
    (hinter : (A ∩ B).Nonempty) : Tight G k I (A ∪ B) := by
  have hU : A ∪ B ⊆ I := union_subset hA.1 hB.1
  have hn := hA.2.1.mono (subset_union_left (s₁ := A) (s₂ := B))
  refine ⟨hU, hn, ?_⟩
  have hlU := hI hU hn
  have hlI := hI (inter_subset_left.trans hA.1) hinter
  have hs : closedRows G (A ∩ B) ⊆ closedRows G A ∩ closedRows G B :=
    subset_inter (closedRows_mono G inter_subset_left) (closedRows_mono G inter_subset_right)
  have hc := card_le_card hs
  have hsets := card_union_add_card_inter A B
  have hrows := card_union_add_card_inter (closedRows G A) (closedRows G B)
  rw [← closedRows_union, hA.2.2, hB.2.2] at hrows
  omega

private theorem rows_of_block_inequalities {k : ℕ} (hdegree : ∀ v, k ≤ G.degree v)
    (hblocks : BlockInequalities G k) : ∃ I : Finset V,
      I.card = Fintype.card V - k ∧ AdmissibleRows G k I := by
  classical
  let candidates := (univ : Finset V).powerset.filter (AdmissibleRows G k)
  have hempty : (∅ : Finset V) ∈ candidates := by
    simp only [candidates, mem_filter, mem_powerset, subset_univ, true_and]
    intro J hJ hn
    exact (not_nonempty_empty (hn.mono hJ)).elim
  obtain ⟨I, hI, hmax⟩ := exists_max_image candidates card ⟨∅, hempty⟩
  have hIgood : AdmissibleRows G k I := (mem_filter.mp hI).2
  have hupper : I.card ≤ Fintype.card V - k := by
    by_cases hi : I.Nonempty
    · have hbound := hIgood Subset.rfl hi
      have hsize := card_le_univ (closedRows G I)
      omega
    · simp [not_nonempty_iff_eq_empty.mp hi]
  refine ⟨I, le_antisymm hupper ?_, hIgood⟩
  have hblocked : ∀ v ∉ I, ∃ T, Tight G k I T ∧ closedRow G v ⊆ closedRows G T := by
    intro v hv
    have hfail : ¬ AdmissibleRows G k (insert v I) := by
      intro h
      have hm : insert v I ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h⟩
      have hh := hmax _ hm
      rw [card_insert_of_notMem hv] at hh
      omega
    unfold AdmissibleRows at hfail
    push Not at hfail
    obtain ⟨J, hJ, hn, hsmall⟩ := hfail
    have hvJ : v ∈ J := by
      by_contra h
      have hh := hIgood (subset_insert_iff_of_notMem h |>.mp hJ) hn
      omega
    let T := J.erase v
    have hTI : T ⊆ I := by
      intro x hx
      exact (mem_insert.mp (hJ (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    have hJT : insert v T = J := insert_erase hvJ
    have hnT : T.Nonempty := by
      by_contra he
      have hsingle : J = {v} := by simp [← hJT, not_nonempty_iff_eq_empty.mp he]
      have hdeg := hdegree v
      simp [hsingle, closedRows, closedRow_card] at hsmall
      omega
    have hc : J.card = T.card + 1 := by rw [← hJT, card_insert_of_notMem (notMem_erase _ _)]
    have hl := hIgood hTI hnT
    have hs : closedRows G T ⊆ closedRows G J := closedRows_mono G (erase_subset _ _)
    have hle := card_le_card hs
    have heq : closedRows G T = closedRows G J :=
      (subset_iff_eq_of_card_le (by omega)).mp hs
    refine ⟨T, ⟨hTI, hnT, by omega⟩, ?_⟩
    rw [heq, ← hJT, closedRows_insert]
    exact subset_union_left
  let maximalTight := (I.powerset).filter fun T =>
    Tight G k I T ∧ ∀ U, Tight G k I U → T ⊆ U → U = T
  have hextend : ∀ T, Tight G k I T → ∃ U ∈ maximalTight, T ⊆ U := by
    intro T hT
    let supersets := I.powerset.filter fun U => Tight G k I U ∧ T ⊆ U
    have hm : T ∈ supersets := mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT, Subset.rfl⟩
    obtain ⟨U, hU, hlarge⟩ := exists_max_image supersets card ⟨T, hm⟩
    have hu := (mem_filter.mp hU).2
    refine ⟨U, mem_filter.mpr ⟨(mem_filter.mp hU).1, hu.1, ?_⟩, hu.2⟩
    intro W hW hUW
    exact ((subset_iff_eq_of_card_le
      (hlarge W (mem_filter.mpr ⟨mem_powerset.mpr hW.1, hW, hu.2.trans hUW⟩))).mp hUW).symm
  have htight : ∀ T ∈ maximalTight, Tight G k I T := fun _ h => (mem_filter.mp h).2.1
  have hdisj : (↑maximalTight : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    change Disjoint A B
    by_contra h
    have hi : (A ∩ B).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]
      exact h
    have hu := tight_union G hIgood (htight A hA) (htight B hB) hi
    have ha := (mem_filter.mp hA).2.2 (A ∪ B) hu subset_union_left
    have hb := (mem_filter.mp hB).2.2 (A ∪ B) hu subset_union_right
    exact hAB (ha.symm.trans hb)
  have hcover : ∀ v ∉ I, ∃ U ∈ maximalTight, closedRow G v ⊆ closedRows G U := by
    intro v hv
    obtain ⟨T, hT, hc⟩ := hblocked v hv
    obtain ⟨U, hU, hTU⟩ := hextend T hT
    exact ⟨U, hU, hc.trans (closedRows_mono G hTU)⟩
  let owner (v : V) : Finset V := if h : v ∉ I then (hcover v h).choose else ∅
  have howner : ∀ v (hv : v ∉ I), owner v ∈ maximalTight ∧
      closedRow G v ⊆ closedRows G (owner v) := by
    intro v hv
    simpa [owner, hv] using (hcover v hv).choose_spec
  let extra (T : Finset V) := (univ \ I).filter fun v => owner v = T
  let block (T : Finset V) := T ∪ extra T
  have hblockdisj : (↑maximalTight : Set (Finset V)).PairwiseDisjoint block := by
    intro A hA B hB hAB
    apply disjoint_left.mpr
    intro v hvA hvB
    rcases mem_union.mp hvA with hvA | hvA <;> rcases mem_union.mp hvB with hvB | hvB
    · exact disjoint_left.mp (hdisj hA hB hAB) hvA hvB
    · exact (mem_sdiff.mp (mem_filter.mp hvB).1).2 ((htight A hA).1 hvA)
    · exact (mem_sdiff.mp (mem_filter.mp hvA).1).2 ((htight B hB).1 hvB)
    · exact hAB ((mem_filter.mp hvA).2.symm.trans (mem_filter.mp hvB).2)
  have hblockne : ∀ T ∈ maximalTight, (block T).Nonempty :=
    fun T hT => (htight T hT).2.1.mono subset_union_left
  have hinj : (↑maximalTight : Set (Finset V)).InjOn block := by
    intro A hA B hB he
    by_contra hAB
    obtain ⟨v, hv⟩ := hblockne A hA
    exact disjoint_left.mp (hblockdisj hA hB hAB) hv (he ▸ hv)
  have hunion : maximalTight.biUnion extra = univ \ I := by
    ext v
    constructor
    · intro hv
      obtain ⟨T, _, hv⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hv).1
    · intro hv
      have h := howner v (mem_sdiff.mp hv).2
      exact mem_biUnion.mpr ⟨owner v, h.1, mem_filter.mpr ⟨hv, rfl⟩⟩
  have hextradisj : (↑maximalTight : Set (Finset V)).PairwiseDisjoint extra :=
    fun _ hA _ hB hAB => (hblockdisj hA hB hAB).mono subset_union_right subset_union_right
  have hcounts : ∀ T ∈ maximalTight,
      (closedRows G (block T)).card - (block T).card + (extra T).card = k := by
    intro T hT
    have hsubset : closedRows G (extra T) ⊆ closedRows G T := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := mem_biUnion.mp hv
      obtain ⟨hw', he⟩ := mem_filter.mp hw
      have hh := (howner w (mem_sdiff.mp hw').2).2
      rw [he] at hh
      exact hh hwv
    have heq : closedRows G (block T) = closedRows G T := by
      change closedRows G (T ∪ extra T) = closedRows G T
      rw [closedRows_union, union_eq_left.mpr hsubset]
    have hd : Disjoint T (extra T) := disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_filter.mp hb).1).2 ((htight T hT).1 ha)
    have hc : (block T).card = T.card + (extra T).card := card_union_of_disjoint hd
    have hs := card_le_card (self_subset_closedRows G (block T))
    rw [heq, (htight T hT).2.2] at hs ⊢
    omega
  let blocks := maximalTight.image block
  have hbcard : blocks.card = maximalTight.card := card_image_of_injOn hinj
  have hbound : k * (maximalTight.card - 1) ≤
      ∑ T ∈ maximalTight, ((closedRows G (block T)).card - (block T).card) := by
    by_cases h : 2 ≤ maximalTight.card
    · have hd : (↑blocks : Set (Finset V)).PairwiseDisjoint id := by
        intro A ha B hb hab
        obtain ⟨A', ha', rfl⟩ := mem_image.mp ha
        obtain ⟨B', hb', rfl⟩ := mem_image.mp hb
        exact hblockdisj ha' hb' (fun he => hab (congrArg block he))
      have hn : ∀ B ∈ blocks, B.Nonempty := by
        intro B hb
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hb
        exact hblockne T hT
      have hb := hblocks blocks hd hn (hbcard.symm ▸ h)
      rw [hbcard, show blocks = maximalTight.image block from rfl, sum_image hinj] at hb
      exact hb
    · rw [show maximalTight.card - 1 = 0 by omega, Nat.mul_zero]
      exact Nat.zero_le _
  have htotal := sum_congr rfl hcounts
  rw [sum_add_distrib, ← card_biUnion hextradisj, hunion, sum_const, nsmul_eq_mul] at htotal
  change _ = maximalTight.card * k at htotal
  rw [Nat.mul_comm maximalTight.card k] at htotal
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hbound
  have hsize : (univ \ I : Finset V).card = Fintype.card V - I.card := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ]
  rw [hsize] at htotal
  omega

/-- Under the global degree bound, the disjoint block inequalities are equivalent
to the existence of exactly `|V| - k` rows with the required neighborhood surplus. -/
theorem block_inequalities_iff_admissible_rows (k : ℕ) (hdegree : ∀ v, k ≤ G.degree v) :
    BlockInequalities G k ↔
      ∃ I : Finset V, I.card = Fintype.card V - k ∧ AdmissibleRows G k I :=
  ⟨rows_of_block_inequalities G hdegree,
    fun ⟨_, hc, hI⟩ => block_inequalities_of_rows G hdegree hI hc⟩

end D5.FullSpark
