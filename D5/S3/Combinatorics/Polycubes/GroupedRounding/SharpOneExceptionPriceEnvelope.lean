/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpOneExceptionPriceEnvelope
   generality: I
   mirror-B: none(waiver:covered-by-sharp-even-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusion antichains give sharp order bounds for the four one-exception price lines. -/
module

public import Mathlib.Tactic

/-! Choose pair prices on the ordinary supports. For two non-singleton classes, the
only potentially unordered adjacent slopes would force saturated pair cardinalities.
Singleton classes instead have two redundant bounds. -/

@[expose] public section

open Finset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

private theorem singleton_subset_of_intersects {ι : Type*} [DecidableEq ι]
    (a b : Finset ι) (one : a.card = 1) (hit : (a ∩ b).Nonempty) : a ⊆ b := by
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := a) (s₂ := b))
    (by rw [one]; exact card_pos.mpr hit)
  exact eq ▸ inter_subset_right

private theorem disjoint_cross_pair {ι : Type*} [DecidableEq ι] (a₀ a₁ b₀ b₁ : Finset ι)
    (aDistinct : a₀ ≠ a₁) (bDistinct : b₀ ≠ b₁)
    (a₀Size : a₀.card = 1) (a₁Size : a₁.card = 1)
    (b₀Size : b₀.card = 2) (b₁Size : b₁.card = 2) :
    ∃ a b, (a = a₀ ∨ a = a₁) ∧ (b = b₀ ∨ b = b₁) ∧ Disjoint a b := by
  by_contra! impossible
  have sep : Disjoint a₀ a₁ := by
    rw [Finset.disjoint_left]
    intro x h₀ h₁
    have nonempty : (a₀ ∩ a₁).Nonempty := ⟨x, mem_inter.mpr ⟨h₀, h₁⟩⟩
    exact aDistinct (eq_of_subset_of_card_le (singleton_subset_of_intersects a₀ a₁ a₀Size nonempty)
      (by omega))
  have distinctUnion : (a₀ ∪ a₁).card = 2 := by rw [card_union_of_disjoint sep, a₀Size, a₁Size]
  have covers (b : Finset ι) (size : b.card = 2) (inPair : b = b₀ ∨ b = b₁) : a₀ ∪ a₁ = b := by
    apply eq_of_subset_of_card_le _ (by omega)
    apply union_subset
    · apply singleton_subset_of_intersects _ _ a₀Size
      have fail := impossible a₀ b (Or.inl rfl) inPair
      by_contra! absent
      exact fail (by simpa only [← Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty] using absent)
    · apply singleton_subset_of_intersects _ _ a₁Size
      have fail := impossible a₁ b (Or.inr rfl) inPair
      by_contra! absent
      exact fail (by simpa only [← Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty] using absent)
  exact bDistinct ((covers b₀ b₀Size (Or.inl rfl)).symm.trans (covers b₁ b₁Size (Or.inr rfl)))

private theorem shared_singleton_intersection {ι : Type*} [DecidableEq ι]
    (axis row other : Finset ι) (one : axis.card = 1) (two : row.card = 2)
    (rowContains : axis ⊆ row) (otherContains : axis ⊆ other) (notContained : ¬ row ⊆ other) :
    row ∩ other = axis := by
  have interSize : (row ∩ other).card ≤ 1 := by
    by_contra! big
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := row) (s₂ := other)) (by omega)
    apply notContained
    exact eq ▸ inter_subset_right
  exact (eq_of_subset_of_card_le (subset_inter rowContains otherContains) (by omega)).symm

private theorem singleton_avoids_one_of_disjoint_pair {ι : Type*} [DecidableEq ι]
    (axis a b : Finset ι) (one : axis.card = 1) (ab : Disjoint a b) :
    Disjoint axis a ∨ Disjoint axis b := by
  by_contra! both
  have nonempty (x : Finset ι) (h : ¬ Disjoint axis x) : (axis ∩ x).Nonempty := by
    by_contra! hn
    exact h (by simpa only [← Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty] using hn)
  have first := singleton_subset_of_intersects axis a one (nonempty a both.1)
  have second := singleton_subset_of_intersects axis b one (nonempty b both.2)
  have incl := subset_inter first second
  rw [Finset.disjoint_iff_inter_eq_empty.mp ab] at incl
  have eq := Finset.subset_empty.mp incl
  simp [eq] at one


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

section PairCounts

variable {ι : Type*} [DecidableEq ι]

theorem pair_sum (whole a b : Finset ι) (ha : a ⊆ whole) (hb : b ⊆ whole) :
    (a ∩ b).card + (whole \ (a ∪ b)).card + (a \ b).card + (b \ a).card = whole.card := by
  have unionEq := card_union_add_card_inter a b
  have leftEq := card_sdiff_add_card_inter (s := a) (t := b)
  have rightEq := card_sdiff_add_card_inter (s := b) (t := a)
  rw [inter_comm b a] at rightEq
  have wholeEq := card_sdiff_add_card_eq_card (union_subset ha hb)
  omega

private theorem saturated_pair_sizes (whole a b : Finset ι) (ha : a ⊆ whole) (hb : b ⊆ whole)
    (aDiff : ¬ a ⊆ b) (bDiff : ¬ b ⊆ a) (lossA lossB : ℕ)
    (boundA : lossA ≤ 1) (boundB : lossB ≤ 1)
    (saturated : (whole \ (a ∪ b)).card + lossA + lossB + (a ∩ b).card = whole.card) :
    a.card = (a ∩ b).card + 1 ∧ b.card = (a ∩ b).card + 1 ∧ lossA = 1 ∧ lossB = 1 := by
  have sum := pair_sum whole a b ha hb
  have hasA : 0 < (a \ b).card := by
    by_contra! hn
    exact aDiff (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have hasB : 0 < (b \ a).card := by
    by_contra! hn
    exact bDiff (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have left := card_sdiff_add_card_inter (s := a) (t := b)
  have right := card_sdiff_add_card_inter (s := b) (t := a)
  rw [inter_comm b a] at right
  omega

private theorem saturated_mixed_sizes (whole a b : Finset ι) (ha : a ⊆ whole) (hb : b ⊆ whole)
    (aDiff : ¬ a ⊆ b) (lossA lossB : ℕ) (boundA : lossA ≤ 1) (boundB : lossB ≤ 1)
    (overlap : (a ∩ b).card = 1)
    (saturated : (whole \ (a ∪ b)).card + lossA + lossB = whole.card) :
    b ⊆ a ∧ a.card = 2 ∧ b.card = 1 ∧ lossA = 1 ∧ lossB = 1 := by
  have sum := pair_sum whole a b ha hb
  have hasA : 0 < (a \ b).card := by
    by_contra! hn
    exact aDiff (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have left := card_sdiff_add_card_inter (s := a) (t := b)
  have right := card_sdiff_add_card_inter (s := b) (t := a)
  rw [inter_comm b a] at right
  refine ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)), ?_⟩
  omega

private theorem small_cross_deficit (whole a₀ a₁ b₀ b₁ : Finset ι)
    (size : 3 < whole.card) (insideA : a₀ ⊆ whole ∧ a₁ ⊆ whole)
    (insideB : b₀ ⊆ whole ∧ b₁ ⊆ whole)
    (aDistinct : a₀ ≠ a₁) (bDistinct : b₀ ≠ b₁)
    (a₀Size : a₀.card = 1) (a₁Size : a₁.card = 1)
    (b₀Size : b₀.card = 2) (b₁Size : b₁.card = 2) :
    ∃ a b, (a = a₀ ∨ a = a₁) ∧ (b = b₀ ∨ b = b₁) ∧
      (a ∩ b).card = 0 ∧ 0 < (whole \ (a ∪ b)).card := by
  obtain ⟨a, b, memA, memB, sep⟩ :=
    disjoint_cross_pair a₀ a₁ b₀ b₁ aDistinct bDistinct a₀Size a₁Size b₀Size b₁Size
  have aFit : a ⊆ whole ∧ a.card = 1 := by rcases memA with rfl | rfl <;> tauto
  have bFit : b ⊆ whole ∧ b.card = 2 := by rcases memB with rfl | rfl <;> tauto
  have unionEq := card_union_of_disjoint sep
  have restEq := card_sdiff_add_card_eq_card (union_subset aFit.1 bFit.1)
  exact ⟨a, b, memA, memB, card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp sep), by omega⟩

end PairCounts


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

variable {ι : Type*} [DecidableEq ι]

def overlap (a b : Finset ι) : ℕ :=
  (a ∩ b).card

def deficit (whole : Finset ι) (lossA lossB : Finset ι → ℕ) (a b : Finset ι) : ℕ :=
  (whole \ (a ∪ b)).card + lossA a + lossB b

/-- A selected pair attains the minimum overlap and the maximum deficit at that overlap. -/
structure PairMinimum (whole : Finset ι) (left right : Finset (Finset ι))
    (lossL lossR : Finset ι → ℕ) (n d : ℕ) : Prop where
  witness : ∃ a ∈ left, ∃ b ∈ right, overlap a b = n ∧ deficit whole lossL lossR a b = d
  least_overlap : ∀ a ∈ left, ∀ b ∈ right, n ≤ overlap a b
  greatest_deficit : ∀ a ∈ left, ∀ b ∈ right, overlap a b = n → deficit whole lossL lossR a b ≤ d

private theorem exists_other {α : Type*} [DecidableEq α] (rows : Finset α)
    {a : α} (mem : a ∈ rows) (multiple : 2 ≤ rows.card) : ∃ b ∈ rows, b ≠ a := by
  have remaining := card_erase_add_one mem
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (rows.erase a).card by omega)
  exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩

private theorem same_witness_distinct (whole : Finset ι) (rows : Finset (Finset ι))
    (loss : Finset ι → ℕ) (anti : IsAntichain (· ⊆ ·) (rows : Set (Finset ι)))
    (multiple : 2 ≤ rows.card) (n d : ℕ) (head : PairMinimum whole rows rows loss loss n d)
    (a b : Finset ι) (aMem : a ∈ rows) (bMem : b ∈ rows) (smallest : overlap a b = n) :
    a ≠ b := by
  intro eq
  subst b
  obtain ⟨b, bMem, ba⟩ := exists_other rows aMem multiple
  have proper : a ∩ b ⊂ a := by
    apply ssubset_of_subset_of_ne inter_subset_left
    intro e
    exact anti aMem bMem ba.symm (e ▸ inter_subset_right)
  have less := card_lt_card proper
  have bound := head.least_overlap a aMem b bMem
  simp [overlap] at smallest
  exact (not_lt_of_ge (smallest.symm ▸ bound)) less

private theorem exclude_first_excess (whole : Finset ι) (low high : Finset (Finset ι))
    (insideLow : ∀ a ∈ low, a ⊆ whole) (insideHigh : ∀ a ∈ high, a ⊆ whole)
    (lowAnti : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (highAnti : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (lowMultiple : 2 ≤ low.card) (highMultiple : 2 ≤ high.card)
    (lossL lossH : Finset ι → ℕ) (lowLoss : ∀ a ∈ low, lossL a ≤ 1)
    (highLoss : ∀ a ∈ high, lossH a ≤ 1)
    (l h dl dh : ℕ) (lowMin : PairMinimum whole low low lossL lossL l dl)
    (midMin : PairMinimum whole low high lossL lossH 0 0)
    (highMin : PairMinimum whole high high lossH lossH h dh)
    (lSat : dl + l = whole.card) (hSat : dh + h = whole.card)
    (slopes : l + h = 1) (big : 3 < whole.card) : False := by
  obtain ⟨a, ha, b, hb, ab, dab⟩ := lowMin.witness
  obtain ⟨c, hc, d, hd, cd, dcd⟩ := highMin.witness
  have diffL := same_witness_distinct whole low lossL lowAnti lowMultiple l dl lowMin a b ha hb ab
  have diffH := same_witness_distinct whole high lossH highAnti highMultiple h dh highMin c d hc hd cd
  have satL : (whole \ (a ∪ b)).card + lossL a + lossL b + (a ∩ b).card = whole.card := by
    simpa only [deficit, overlap] using (congrArg₂ (· + ·) dab ab).trans lSat
  have satH : (whole \ (c ∪ d)).card + lossH c + lossH d + (c ∩ d).card = whole.card := by
    simpa only [deficit, overlap] using (congrArg₂ (· + ·) dcd cd).trans hSat
  obtain ⟨asize, bsize, _, _⟩ := saturated_pair_sizes whole a b (insideLow a ha) (insideLow b hb)
    (lowAnti ha hb diffL) (lowAnti hb ha diffL.symm) _ _ (lowLoss a ha) (lowLoss b hb) satL
  obtain ⟨csize, dsize, _, _⟩ := saturated_pair_sizes whole c d (insideHigh c hc) (insideHigh d hd)
    (highAnti hc hd diffH) (highAnti hd hc diffH.symm) _ _ (highLoss c hc) (highLoss d hd) satH
  change (a ∩ b).card = l at ab
  change (c ∩ d).card = h at cd
  have orientation : (l = 0 ∧ h = 1) ∨ (l = 1 ∧ h = 0) := by omega
  rcases orientation with ⟨lz, ho⟩ | ⟨lo, hz⟩
  · obtain ⟨x, y, xpair, ypair, noOverlap, missing⟩ := small_cross_deficit whole a b c d
      big ⟨insideLow a ha, insideLow b hb⟩ ⟨insideHigh c hc, insideHigh d hd⟩ diffL diffH
      (by omega) (by omega) (by omega) (by omega)
    have bound := midMin.greatest_deficit x (by rcases xpair with rfl | rfl <;> assumption)
      y (by rcases ypair with rfl | rfl <;> assumption) noOverlap
    unfold deficit at bound
    omega
  · obtain ⟨y, x, ypair, xpair, noOverlap, missing⟩ := small_cross_deficit whole c d a b
      big ⟨insideHigh c hc, insideHigh d hd⟩ ⟨insideLow a ha, insideLow b hb⟩ diffH diffL
      (by omega) (by omega) (by omega) (by omega)
    rw [inter_comm] at noOverlap
    rw [union_comm] at missing
    have bound := midMin.greatest_deficit x (by rcases xpair with rfl | rfl <;> assumption)
      y (by rcases ypair with rfl | rfl <;> assumption) noOverlap
    unfold deficit at bound
    omega

private theorem exclude_second_excess (whole : Finset ι) (low high : Finset (Finset ι))
    (insideLow : ∀ a ∈ low, a ⊆ whole) (insideHigh : ∀ a ∈ high, a ⊆ whole)
    (lowAnti : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (noCrossContainment : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lowMultiple : 2 ≤ low.card)
    (lossL lossH : Finset ι → ℕ) (lowLoss : ∀ a ∈ low, lossL a ≤ 1)
    (highLoss : ∀ a ∈ high, lossH a ≤ 1)
    (l h dl dh : ℕ) (lowMin : PairMinimum whole low low lossL lossL l dl)
    (midMin : PairMinimum whole low high lossL lossH 1 whole.card)
    (highMin : PairMinimum whole high high lossH lossH h dh)
    (slopes : l + h = 1) (small : dl + dh ≤ 1) : False := by
  obtain ⟨a, ha, c, hc, ac, dac⟩ := midMin.witness
  obtain ⟨_, aSize, cSize, aLoss, cLoss⟩ := saturated_mixed_sizes whole a c
    (insideLow a ha) (insideHigh c hc) (noCrossContainment a ha c hc)
    _ _ (lowLoss a ha) (highLoss c hc) ac dac
  have contains (b : Finset ι) (hb : b ∈ low) : c ⊆ b := by
    have hit := midMin.least_overlap b hb c hc
    have nonempty : (c ∩ b).Nonempty := by
      apply card_pos.mp
      rw [inter_comm]
      exact hit
    exact singleton_subset_of_intersects c b cSize nonempty
  obtain ⟨x, hx, y, hy, xy, _⟩ := lowMin.witness
  have atLeast : 1 ≤ l := by
    have bound := card_le_card (subset_inter (contains x hx) (contains y hy))
    change (x ∩ y).card = l at xy
    omega
  have lOne : l = 1 := by omega
  have hZero : h = 0 := by omega
  obtain ⟨b, hb, ba⟩ := exists_other low ha lowMultiple
  have ab := shared_singleton_intersection c a b cSize aSize (contains a ha) (contains b hb) (lowAnti ha hb ba.symm)
  have dlPos : 1 ≤ dl := by
    have bound := lowMin.greatest_deficit a ha b hb (by simp [overlap, ab, cSize, lOne])
    unfold deficit at bound
    omega
  obtain ⟨u, hu, v, hv, uv, _⟩ := highMin.witness
  have uvSep : Disjoint u v := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (uv.trans hZero))
  rcases singleton_avoids_one_of_disjoint_pair c u v cSize uvSep with uSep | vSep
  · have bound := highMin.greatest_deficit c hc u hu
      ((card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp uSep)).trans hZero.symm)
    unfold deficit at bound
    omega
  · have bound := highMin.greatest_deficit c hc v hv
      ((card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp vSep)).trans hZero.symm)
    unfold deficit at bound
    omega


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

variable {ι : Type*} [DecidableEq ι]

theorem pairMinimum_exists (whole : Finset ι) (left right : Finset (Finset ι))
    (lossL lossR : Finset ι → ℕ) (hl : left.Nonempty) (hr : right.Nonempty) :
    ∃ n d, PairMinimum whole left right lossL lossR n d := by
  let pairs := left ×ˢ right
  let nKey (p : Finset ι × Finset ι) := overlap p.1 p.2
  let dKey (p : Finset ι × Finset ι) := deficit whole lossL lossR p.1 p.2
  have inhabited : pairs.Nonempty := hl.product hr
  obtain ⟨p, pMem, minimum⟩ := Finset.exists_min_image pairs nKey inhabited
  let tied := pairs.filter (fun q => nKey q = nKey p)
  obtain ⟨q, qMem, maximum⟩ := Finset.exists_max_image tied dKey
    (show tied.Nonempty from ⟨p, mem_filter.mpr ⟨pMem, rfl⟩⟩)
  have hp := Finset.mem_filter.mp qMem
  have hq := Finset.mem_product.mp hp.1
  refine ⟨nKey p, dKey q, ⟨⟨q.1, hq.1, q.2, hq.2, hp.2, rfl⟩, ?_, ?_⟩⟩
  · intro a ha b hb
    exact minimum (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  · intro a ha b hb eq
    exact maximum (a, b) (mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, eq⟩)

private theorem difference_pos (a b : Finset ι) (h : ¬ a ⊆ b) :
    1 ≤ (a \ b).card := by
  exact card_pos.mpr (sdiff_nonempty.mpr h)

private theorem min_bounds {whole : Finset ι} {left right : Finset (Finset ι)}
    {lossL lossR : Finset ι → ℕ} {n d : ℕ} (minimum : PairMinimum whole left right lossL lossR n d)
    (insideL : ∀ a ∈ left, a ⊆ whole) (insideR : ∀ a ∈ right, a ⊆ whole)
    (lossBound : ℕ) (l : ∀ a ∈ left, lossL a ≤ lossBound)
    (r : ∀ a ∈ right, lossR a ≤ lossBound)
    (miss : ℕ) (missed : ∀ a ∈ left, ∀ b ∈ right, overlap a b = n →
      miss ≤ (a \ b).card + (b \ a).card) :
    n + miss ≤ whole.card ∧ n + d + miss ≤ whole.card + 2 * lossBound := by
  obtain ⟨a, ha, b, hb, hn, hd⟩ := minimum.witness
  have total := pair_sum whole a b (insideL a ha) (insideR b hb)
  have lack := missed a ha b hb hn
  have la := l a ha
  have lb := r b hb
  unfold overlap at hn
  unfold deficit at hd
  omega

private theorem same_bounds {whole : Finset ι} {rows : Finset (Finset ι)}
    {loss : Finset ι → ℕ} {n d : ℕ} (minimum : PairMinimum whole rows rows loss loss n d)
    (inside : ∀ a ∈ rows, a ⊆ whole)
    (anti : IsAntichain (· ⊆ ·) (rows : Set (Finset ι))) (multiple : 2 ≤ rows.card)
    (lossBound : ℕ) (bound : ∀ a ∈ rows, loss a ≤ lossBound) :
    n + 2 ≤ whole.card ∧ n + d + 2 ≤ whole.card + 2 * lossBound := by
  apply min_bounds minimum inside inside lossBound bound bound 2
  intro a ha b hb hn
  have ne := same_witness_distinct whole rows loss anti multiple n d minimum a b ha hb hn
  have left := difference_pos a b (anti ha hb ne)
  have right := difference_pos b a (anti hb ha ne.symm)
  omega

private theorem mixed_bounds {whole : Finset ι} {low high : Finset (Finset ι)}
    {lossL lossH : Finset ι → ℕ} {n d : ℕ}
    (minimum : PairMinimum whole low high lossL lossH n d)
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lossBound : ℕ) (l : ∀ a ∈ low, lossL a ≤ lossBound)
    (h : ∀ a ∈ high, lossH a ≤ lossBound) :
    n + 1 ≤ whole.card ∧ n + d + 1 ≤ whole.card + 2 * lossBound :=
  min_bounds minimum insideL insideH lossBound l h 1
    (fun a ha b hb _ => le_trans (difference_pos a b (cross a ha b hb)) (Nat.le_add_right ..))

theorem price_attained {whole : Finset ι} {left right : Finset (Finset ι)}
    {lossL lossR : Finset ι → ℕ} {n d : ℕ}
    (minimum : PairMinimum whole left right lossL lossR n d)
    (insideL : ∀ a ∈ left, a ⊆ whole) (insideR : ∀ a ∈ right, a ⊆ whole)
    (l : ∀ a ∈ left, lossL a ≤ 1) (h : ∀ a ∈ right, lossR a ≤ 1)
    (r : ℤ) (large : (whole.card : ℤ) + 1 ≤ r) :
    IsLeast {t : ℤ | ∃ a ∈ left, ∃ b ∈ right,
      t = (overlap a b : ℤ) * r - deficit whole lossL lossR a b}
      ((n : ℤ) * r - d) := by
  constructor
  · obtain ⟨a, ha, b, hb, hn, hd⟩ := minimum.witness
    exact ⟨a, ha, b, hb, by rw [hn, hd]⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have low := minimum.least_overlap a ha b hb
    rcases low.eq_or_lt with tied | smaller
    · have best := minimum.greatest_deficit a ha b hb tied.symm
      have bestInt : (deficit whole lossL lossR a b : ℤ) ≤ d := by exact_mod_cast best
      rw [tied]
      omega
    · have counts := pair_sum whole a b (insideL a ha) (insideR b hb)
      have losses := l a ha
      have losses' := h b hb
      have smallerInt : (n : ℤ) + 1 ≤ overlap a b := by exact_mod_cast smaller
      have dBound : (deficit whole lossL lossR a b : ℤ) ≤ whole.card + 1 := by
        norm_cast
        unfold deficit
        unfold overlap at smaller
        omega
      have comparison := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (overlap a b : ℤ) - n by omega)
        (show 0 ≤ r by omega)
      rw [one_mul, sub_mul] at comparison
      omega


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

structure ClassPrices where
  lowSlope : ℤ
  mixedSlope : ℤ
  highSlope : ℤ
  lowDeficit : ℤ
  mixedDeficit : ℤ
  highDeficit : ℤ

def slopes (p : ClassPrices) (s : ℤ) : Fin 4 → ℤ :=
  ![2 * p.mixedSlope, 2 * p.lowSlope, 2 * (p.highSlope + s), p.lowSlope + p.highSlope]

def deficits (p : ClassPrices) (s : ℤ) : Fin 4 → ℤ :=
  ![2 * p.mixedDeficit, 2 * (p.lowDeficit + s), 2 * p.highDeficit,
    p.lowDeficit + p.highDeficit]

def value (p : ClassPrices) (s radius : ℤ) (i : Fin 4) : ℤ :=
  slopes p s i * radius - deficits p s i

private theorem adjacent_exceptions (p : ClassPrices) (k s : ℤ) (large : 5 ≤ k) (pos : 1 ≤ s)
    (low : 0 ≤ p.lowSlope ∧ p.lowSlope + 2 ≤ k - s ∧
      0 ≤ p.lowDeficit ∧ p.lowDeficit ≤ k - s - p.lowSlope)
    (mixed : 0 ≤ p.mixedSlope ∧ p.mixedSlope + 1 ≤ k - s ∧
      0 ≤ p.mixedDeficit ∧ p.mixedDeficit ≤ k - s - p.mixedSlope + 1)
    (high : 0 ≤ p.highSlope ∧ p.highSlope + 2 ≤ k - s ∧
      0 ≤ p.highDeficit ∧ p.highDeficit ≤ k - s - p.highSlope)
    (i j : Fin 4) (one : slopes p s j = slopes p s i + 1)
    (bad : 2 * k - 4 < deficits p s j - deficits p s i) :
    (s = 1 ∧ p.mixedSlope = 0 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.lowDeficit + p.highDeficit = 2 * k - 3 ∧ p.mixedDeficit = 0) ∨
    (s = 1 ∧ p.mixedSlope = 1 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.mixedDeficit = k - 1 ∧ p.lowDeficit + p.highDeficit ≤ 1) := by
  fin_cases i <;> fin_cases j <;> dsimp [slopes, deficits] at one bad <;> omega

private theorem grid_order_at_odd_radii (p : ClassPrices) (k s : ℤ) (large : 5 ≤ k) (pos : 1 ≤ s)
    (low : 0 ≤ p.lowSlope ∧ p.lowSlope + 2 ≤ k - s ∧
      0 ≤ p.lowDeficit ∧ p.lowDeficit ≤ k - s - p.lowSlope)
    (mixed : 0 ≤ p.mixedSlope ∧ p.mixedSlope + 1 ≤ k - s ∧
      0 ≤ p.mixedDeficit ∧ p.mixedDeficit ≤ k - s - p.mixedSlope + 1)
    (high : 0 ≤ p.highSlope ∧ p.highSlope + 2 ≤ k - s ∧
      0 ≤ p.highDeficit ∧ p.highDeficit ≤ k - s - p.highSlope)
    (notFirst : ¬ (s = 1 ∧ p.mixedSlope = 0 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.lowDeficit + p.highDeficit = 2 * k - 3 ∧ p.mixedDeficit = 0))
    (notSecond : ¬ (s = 1 ∧ p.mixedSlope = 1 ∧ p.lowSlope + p.highSlope = 1 ∧
      p.mixedDeficit = k - 1 ∧ p.lowDeficit + p.highDeficit ≤ 1))
    (r : ℤ) (enough : 2 * k - 5 ≤ r)
    (parity : ∀ i, value p s r i % 2 = 0)
    (i j : Fin 4) (slope : slopes p s i < slopes p s j) :
    value p s r i ≤ value p s r j := by
  have diff : 0 ≤ deficits p s i ∧ deficits p s j ≤ 2 * k := by
    constructor
    · fin_cases i <;> dsimp [deficits] <;> omega
    · fin_cases j <;> dsimp [deficits] <;> omega
  have bound :
      (deficits p s j - deficits p s i) ≤ (slopes p s j - slopes p s i) * r + 1 := by
    by_cases one : slopes p s j = slopes p s i + 1
    · have ok : deficits p s j - deficits p s i ≤ 2 * k - 4 := by
        by_contra! bad
        exact (adjacent_exceptions p k s large pos low mixed high i j one bad).elim notFirst notSecond
      rw [one, add_sub_cancel_left, one_mul]
      omega
    · have ge : 2 ≤ slopes p s j - slopes p s i := by omega
      have ge' := mul_le_mul_of_nonneg_right ge (show 0 ≤ r by omega)
      omega
  rw [sub_mul] at bound
  have pi := parity i
  have pj := parity j
  unfold value at pi pj ⊢
  omega

private theorem real_order (p : ClassPrices) (k s : ℤ) (_large : 5 ≤ k) (pos : 1 ≤ s)
    (low : 0 ≤ p.lowSlope ∧ p.lowSlope + 2 ≤ k - s ∧
      0 ≤ p.lowDeficit ∧ p.lowDeficit ≤ k - s - p.lowSlope - 2)
    (mixed : 0 ≤ p.mixedSlope ∧ p.mixedSlope + 1 ≤ k - s ∧
      0 ≤ p.mixedDeficit ∧ p.mixedDeficit ≤ k - s - p.mixedSlope - 1)
    (high : 0 ≤ p.highSlope ∧ p.highSlope + 2 ≤ k - s ∧
      0 ≤ p.highDeficit ∧ p.highDeficit ≤ k - s - p.highSlope - 2)
    (r : ℤ) (enough : 2 * k - 5 ≤ r)
    (i j : Fin 4) (slope : slopes p s i < slopes p s j) :
    value p s r i ≤ value p s r j := by
  have posSlope : 0 < slopes p s j := by
    have small : 0 ≤ slopes p s i := by fin_cases i <;> dsimp [slopes] <;> omega
    omega
  have lower : 0 ≤ deficits p s i := by fin_cases i <;> dsimp [deficits] <;> omega
  have upper : deficits p s j ≤ 2 * k - 6 := by
    fin_cases j <;> dsimp [slopes, deficits] at posSlope ⊢ <;> omega
  have diff : 1 ≤ slopes p s j - slopes p s i := by omega
  have cross := mul_le_mul_of_nonneg_right diff (show 0 ≤ r by omega)
  rw [one_mul, sub_mul] at cross
  unfold value
  omega


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

theorem minimum_is_value (f : Fin 4 → ℤ) (i : Fin 4) (best : ∀ j, f i ≤ f j) :
    min (f 0) (min (f 1) (min (f 2) (f 3))) = f i := by
  apply le_antisymm
  · fin_cases i <;> simp
  · exact le_min (best 0) (le_min (best 1) (le_min (best 2) (best 3)))

def affineMin (p : ClassPrices) (s r : ℤ) : ℤ :=
  min (value p s r 0) (min (value p s r 1) (min (value p s r 2) (value p s r 3)))

variable {ι : Type*} [DecidableEq ι]

private theorem multiple_order {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (multipleL : 2 ≤ low.card) (multipleH : 2 ≤ high.card)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s k : ℕ) (blocks : whole.card + s = k) (pos : 1 ≤ s) (large : 5 ≤ k)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (r : ℤ) (rLarge : 2 * (k : ℤ) - 5 ≤ r)
    (parity : ∀ i, value ⟨a, b, c, da, db, dc⟩ s r i % 2 = 0)
    (i j : Fin 4) (slope : slopes ⟨a, b, c, da, db, dc⟩ s i <
      slopes ⟨a, b, c, da, db, dc⟩ s j) :
    value ⟨a, b, c, da, db, dc⟩ s r i ≤ value ⟨a, b, c, da, db, dc⟩ s r j := by
  have l := same_bounds lowMin insideL antiL multipleL 1 bL
  have m := mixed_bounds midMin insideL insideH cross 1 bL bH
  have h := same_bounds highMin insideH antiH multipleH 1 bH
  let p : ClassPrices := ⟨a, b, c, da, db, dc⟩
  apply grid_order_at_odd_radii p k s (by exact_mod_cast large) (by exact_mod_cast pos)
  · dsimp [p]; omega
  · dsimp [p]; omega
  · dsimp [p]; omega
  · rintro ⟨hs, hb, hsum, hsat, hd⟩
    dsimp [p] at hb hsum hsat hd
    have eb : b = 0 := by exact_mod_cast hb
    have ed : db = 0 := by exact_mod_cast hd
    subst b db
    exact exclude_first_excess whole low high insideL insideH antiL antiH multipleL multipleH
      lossL lossH bL bH a c da dc lowMin midMin highMin
      (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨hs, hb, hsum, hd, hsmall⟩
    dsimp [p] at hb hsum hd hsmall
    have eb : b = 1 := by exact_mod_cast hb
    have ed : db = whole.card := by omega
    subst b db
    exact exclude_second_excess whole low high insideL insideH antiL cross multipleL
      lossL lossH bL bH a c da dc lowMin midMin highMin (by omega) (by omega)
  · exact rLarge
  · exact parity
  · exact slope

private theorem multiple_real_order {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (multipleL : 2 ≤ low.card) (multipleH : 2 ≤ high.card)
    (a b c da db dc s k : ℕ) (blocks : whole.card + s = k) (pos : 1 ≤ s) (large : 5 ≤ k)
    (lowMin : PairMinimum whole low low (fun _ => 0) (fun _ => 0) a da)
    (midMin : PairMinimum whole low high (fun _ => 0) (fun _ => 0) b db)
    (highMin : PairMinimum whole high high (fun _ => 0) (fun _ => 0) c dc)
    (r : ℤ) (rLarge : 2 * (k : ℤ) - 5 ≤ r)
    (i j : Fin 4) (slope : slopes ⟨a, b, c, da, db, dc⟩ s i <
      slopes ⟨a, b, c, da, db, dc⟩ s j) :
    value ⟨a, b, c, da, db, dc⟩ s r i ≤ value ⟨a, b, c, da, db, dc⟩ s r j := by
  have l := same_bounds lowMin insideL antiL multipleL 0 (by simp)
  have m := mixed_bounds midMin insideL insideH cross 0 (by simp) (by simp)
  have h := same_bounds highMin insideH antiH multipleH 0 (by simp)
  let p : ClassPrices := ⟨a, b, c, da, db, dc⟩
  apply real_order p k s (by exact_mod_cast large) (by exact_mod_cast pos)
  · dsimp [p]; omega
  · dsimp [p]; omega
  · dsimp [p]; omega
  · exact rLarge
  · exact slope


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

variable {ι : Type*} [DecidableEq ι]

def pairPrice (whole : Finset ι) (lossL lossR : Finset ι → ℕ)
    (r : ℤ) (a b : Finset ι) : ℤ :=
  (overlap a b : ℤ) * r - deficit whole lossL lossR a b

private theorem swap_price (whole : Finset ι) (lossL lossR : Finset ι → ℕ)
    (r : ℤ) (a b : Finset ι) :
    pairPrice whole lossL lossR r a b = pairPrice whole lossR lossL r b a := by
  unfold pairPrice overlap deficit
  rw [inter_comm a b, union_comm a b]
  push_cast
  ring

private theorem diagonal_price (whole a b : Finset ι) (ha : a ⊆ whole) (hb : b ⊆ whole)
    (lossA lossB : Finset ι → ℕ) (_boundA : lossA a ≤ 1) (_boundB : lossB b ≤ 1) (r : ℤ) :
    pairPrice whole lossA lossA r a a - pairPrice whole lossA lossB r a b =
      ((a \ b).card : ℤ) * r - (b \ a).card - lossA a + lossB b := by
  have splitA := card_sdiff_add_card_inter (s := a) (t := b)
  have splitW := pair_sum whole a b ha hb
  have splitB := card_sdiff_add_card_inter (s := b) (t := a)
  have splitWa := card_sdiff_add_card_inter (s := whole) (t := a)
  rw [inter_comm b a] at splitB
  rw [inter_eq_right.mpr ha] at splitWa
  have overlapA : (a.card : ℤ) = (a \ b).card + (a ∩ b).card := by exact_mod_cast splitA.symm
  have absentB : ((whole \ a).card : ℤ) =
      (whole \ (a ∪ b)).card + (b \ a).card := by
    norm_cast
    omega
  unfold pairPrice overlap deficit
  simp only [inter_self, union_self]
  push_cast
  rw [overlapA, absentB]
  ring

private def supportValue (r : ℤ) (a b : Bool) : ℤ :=
  if a && b then r else if !a && !b then -1 else 0

private theorem support_sum (whole a b : Finset ι) (ha : a ⊆ whole) (_hb : b ⊆ whole) (r : ℤ) :
    (∑ i ∈ whole, supportValue r (decide (i ∈ a)) (decide (i ∈ b))) =
      (overlap a b : ℤ) * r - (whole \ (a ∪ b)).card := by
  have overlap_eq : a ∩ b = whole.filter (fun i => i ∈ a ∧ i ∈ b) := by
    ext i
    simp
    exact fun ia _ => ha ia
  have absent_eq : whole \ (a ∪ b) = whole.filter (fun i => i ∉ a ∧ i ∉ b) := by
    ext i
    simp
  unfold overlap
  rw [overlap_eq, absent_eq]
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ma : i ∈ a <;> by_cases mb : i ∈ b <;> simp [supportValue, ma, mb]

private theorem diagonal_combined (whole a b c : Finset ι) (ha : a ⊆ whole)
    (hb : b ⊆ whole) (hc : c ⊆ whole) (lossA lossB : Finset ι → ℕ)
    (r : ℤ) (positive : 1 ≤ r) :
    pairPrice whole lossA lossB r a b + pairPrice whole lossA lossB r a c ≤
      pairPrice whole lossA lossA r a a + pairPrice whole lossB lossB r b c := by
  have slack : 0 ≤ ∑ i ∈ whole,
      (supportValue r (decide (i ∈ a)) (decide (i ∈ a)) +
       supportValue r (decide (i ∈ b)) (decide (i ∈ c)) -
       supportValue r (decide (i ∈ a)) (decide (i ∈ b)) -
       supportValue r (decide (i ∈ a)) (decide (i ∈ c))) := by
    apply sum_nonneg
    intro i _
    by_cases ma : i ∈ a <;> by_cases mb : i ∈ b <;> by_cases mc : i ∈ c <;>
      simp [supportValue, ma, mb, mc] <;> omega
  simp only [sum_sub_distrib, sum_add_distrib] at slack
  rw [support_sum whole a a ha ha, support_sum whole b c hb hc,
    support_sum whole a b ha hb, support_sum whole a c ha hc] at slack
  unfold pairPrice deficit
  push_cast
  omega

private theorem min_price_le {whole : Finset ι} {left right : Finset (Finset ι)}
    {lossL lossR : Finset ι → ℕ} {n d : ℕ}
    (minimum : PairMinimum whole left right lossL lossR n d)
    (insideL : ∀ a ∈ left, a ⊆ whole) (insideR : ∀ a ∈ right, a ⊆ whole)
    (boundL : ∀ a ∈ left, lossL a ≤ 1) (boundR : ∀ a ∈ right, lossR a ≤ 1)
    (r : ℤ) (large : (whole.card : ℤ) + 1 ≤ r)
    (a b : Finset ι) (ha : a ∈ left) (hb : b ∈ right) :
    n * r - (d : ℤ) ≤ pairPrice whole lossL lossR r a b :=
  (price_attained minimum insideL insideR boundL boundR r large).2
    ⟨a, ha, b, hb, rfl⟩

private theorem singleton_low_redundant (whole a : Finset ι) (high : Finset (Finset ι))
    (ha : a ⊆ whole) (insideH : ∀ b ∈ high, b ⊆ whole)
    (cross : ∀ b ∈ high, ¬ a ⊆ b)
    (lossL lossH : Finset ι → ℕ) (boundL : lossL a ≤ 1) (boundH : ∀ b ∈ high, lossH b ≤ 1)
    (l n h dl dn dh s : ℕ)
    (lowMin : PairMinimum whole {a} {a} lossL lossL l dl)
    (midMin : PairMinimum whole {a} high lossL lossH n dn)
    (highMin : PairMinimum whole high high lossH lossH h dh)
    (r : ℤ) (large : (whole.card : ℤ) + s ≤ r) (pos : 1 ≤ s) :
    let p : ClassPrices := ⟨l, n, h, dl, dn, dh⟩
    value p s r 0 ≤ value p s r 1 ∧ value p s r 0 ≤ value p s r 3 := by
  intro p
  obtain ⟨a₁, ha₁, a₂, ha₂, hna, hda⟩ := lowMin.witness
  simp only [mem_singleton] at ha₁ ha₂
  subst a₁ a₂
  obtain ⟨a₁, ha₁, b, hb, hnb, hdb⟩ := midMin.witness
  simp only [mem_singleton] at ha₁
  subst a₁
  obtain ⟨b₁, hb₁, b₂, hb₂, hnh, hdh⟩ := highMin.witness
  have lowEq : pairPrice whole lossL lossL r a a = l * r - (dl : ℤ) := by
    simp only [pairPrice, hna, hda]
  have hiEq : pairPrice whole lossH lossH r b₁ b₂ = h * r - (dh : ℤ) := by
    simp only [pairPrice, hnh, hdh]
  have midEq : pairPrice whole lossL lossH r a b = n * r - (dn : ℤ) := by
    simp only [pairPrice, hnb, hdb]
  have loss := boundH b hb
  have diff := difference_pos a b (cross b hb)
  have cardRight : (b \ a).card + (a \ b).card ≤ whole.card := by
    have sum := pair_sum whole a b ha (insideH b hb)
    omega
  have prod := mul_le_mul_of_nonneg_right
    (show (1 : ℤ) ≤ (a \ b).card by exact_mod_cast diff) (show 0 ≤ r by omega)
  rw [one_mul] at prod
  have diag := diagonal_price whole a b ha (insideH b hb) lossL lossH boundL loss r
  rw [lowEq, midEq] at diag
  have lower := min_price_le midMin (by simpa) insideH (by simpa) boundH r (by omega)
  have comb := diagonal_combined whole a b₁ b₂ ha (insideH b₁ hb₁) (insideH b₂ hb₂)
    lossL lossH r (by omega)
  rw [lowEq, hiEq] at comb
  have m1 := lower a b₁ (by simp) hb₁
  have m2 := lower a b₂ (by simp) hb₂
  constructor <;> dsimp [value, p, slopes, deficits] <;> nlinarith

private theorem singleton_high_redundant (whole b : Finset ι) (low : Finset (Finset ι))
    (hb : b ⊆ whole) (insideL : ∀ a ∈ low, a ⊆ whole)
    (lossL lossH : Finset ι → ℕ) (boundL : ∀ a ∈ low, lossL a ≤ 1) (boundH : lossH b ≤ 1)
    (l n h dl dn dh s : ℕ)
    (lowMin : PairMinimum whole low low lossL lossL l dl)
    (midMin : PairMinimum whole low {b} lossL lossH n dn)
    (highMin : PairMinimum whole {b} {b} lossH lossH h dh)
    (r : ℤ) (large : (whole.card : ℤ) + s ≤ r) (pos : 1 ≤ s) :
    let p : ClassPrices := ⟨l, n, h, dl, dn, dh⟩
    value p s r 0 ≤ value p s r 2 ∧ value p s r 0 ≤ value p s r 3 := by
  intro p
  obtain ⟨b₁, hb₁, b₂, hb₂, hnb, hdb⟩ := highMin.witness
  simp only [mem_singleton] at hb₁ hb₂
  subst b₁ b₂
  obtain ⟨a, ha, b₁, hb₁, hnm, hdm⟩ := midMin.witness
  simp only [mem_singleton] at hb₁
  subst b₁
  obtain ⟨a₁, ha₁, a₂, ha₂, hna, hda⟩ := lowMin.witness
  have lowEq : pairPrice whole lossL lossL r a₁ a₂ = l * r - (dl : ℤ) := by
    simp only [pairPrice, hna, hda]
  have hiEq : pairPrice whole lossH lossH r b b = h * r - (dh : ℤ) := by
    simp only [pairPrice, hnb, hdb]
  have midEq : pairPrice whole lossL lossH r a b = n * r - (dn : ℤ) := by
    simp only [pairPrice, hnm, hdm]
  have diag := diagonal_price whole b a hb (insideL a ha) lossH lossL boundH (boundL a ha) r
  rw [swap_price whole lossH lossL r b a, hiEq, midEq] at diag
  have aDiff := card_le_card (sdiff_subset.trans (insideL a ha) : a \ b ⊆ whole)
  have prod := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ s by exact_mod_cast pos)
    (show 0 ≤ r by omega)
  have prod' : 0 ≤ ((b \ a).card : ℤ) * r := mul_nonneg (by positivity) (by omega)
  have lower := min_price_le midMin insideL (by simpa) boundL (by simpa) r (by omega)
  have comb := diagonal_combined whole b a₁ a₂ hb (insideL a₁ ha₁) (insideL a₂ ha₂)
    lossH lossL r (by omega)
  rw [swap_price whole lossH lossL r b a₁, swap_price whole lossH lossL r b a₂, lowEq, hiEq] at comb
  have m1 := lower a₁ b ha₁ (by simp)
  have m2 := lower a₂ b ha₂ (by simp)
  have haLoss := boundL a ha
  constructor <;> dsimp [value, p, slopes, deficits] <;> nlinarith


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope

variable {ι : Type*} [DecidableEq ι]

def active (low high : Finset (Finset ι)) : Fin 4 → Prop :=
  ![True, 2 ≤ low.card, 2 ≤ high.card, 2 ≤ low.card ∧ 2 ≤ high.card]

private theorem active_deficit {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s k : ℕ) (blocks : whole.card + s = k) (pos : 1 ≤ s)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (i : Fin 4) (used : active low high i) :
    0 ≤ deficits ⟨a, b, c, da, db, dc⟩ s i ∧ deficits ⟨a, b, c, da, db, dc⟩ s i ≤ 2 * k := by
  fin_cases i <;> dsimp [active, deficits] at used ⊢
  · have mid := mixed_bounds midMin insideL insideH cross 1 bL bH
    omega
  · have lo := same_bounds lowMin insideL antiL used 1 bL
    omega
  · have hi := same_bounds highMin insideH antiH used 1 bH
    omega
  · have lo := same_bounds lowMin insideL antiL used.1 1 bL
    have hi := same_bounds highMin insideH antiH used.2 1 bH
    omega

theorem order_active {whole : Finset ι} {low high : Finset (Finset ι)}
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (antiL : IsAntichain (· ⊆ ·) (low : Set (Finset ι)))
    (antiH : IsAntichain (· ⊆ ·) (high : Set (Finset ι)))
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s k : ℕ) (blocks : whole.card + s = k) (pos : 1 ≤ s) (large : 5 ≤ k)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (r : ℤ) (rLarge : 2 * (k : ℤ) - 5 ≤ r)
    (kind : (lossL = (fun _ => 0) ∧ lossH = (fun _ => 0)) ∨
      (∀ i, value ⟨a, b, c, da, db, dc⟩ s r i % 2 = 0))
    (i j : Fin 4) (hi : active low high i) (hj : active low high j)
    (slope : slopes ⟨a, b, c, da, db, dc⟩ s i < slopes ⟨a, b, c, da, db, dc⟩ s j) :
    value ⟨a, b, c, da, db, dc⟩ s r i ≤ value ⟨a, b, c, da, db, dc⟩ s r j := by
  by_cases many : 2 ≤ low.card ∧ 2 ≤ high.card
  · rcases kind with ⟨l, h⟩ | parity
    · subst lossL lossH
      exact multiple_real_order insideL insideH antiL antiH cross many.1 many.2
        a b c da db dc s k blocks pos large lowMin midMin highMin r rLarge i j slope
    · exact multiple_order insideL insideH antiL antiH cross many.1 many.2 lossL lossH bL bH
        a b c da db dc s k blocks pos large lowMin midMin highMin r rLarge parity i j slope
  · let p : ClassPrices := ⟨a,b,c,da,db,dc⟩
    have even (t : Fin 4) (ht : active low high t) : slopes p s t % 2 = 0 := by
      fin_cases t <;> dsimp [p, slopes, active] at ht ⊢
      · omega
      · omega
      · omega
      · exact (many ht).elim
    change slopes p s i < slopes p s j at slope
    have le : 2 ≤ slopes p s j - slopes p s i := by
      have ei := even i hi
      have ej := even j hj
      omega
    have d₁ := active_deficit insideL insideH antiL antiH cross lossL lossH bL bH
      a b c da db dc s k blocks pos lowMin midMin highMin i hi
    have d₂ := active_deficit insideL insideH antiL antiH cross lossL lossH bL bH
      a b c da db dc s k blocks pos lowMin midMin highMin j hj
    have step := mul_le_mul_of_nonneg_right le (show 0 ≤ r by omega)
    rw [sub_mul] at step
    change value p s r i ≤ value p s r j
    unfold value
    change 0 ≤ deficits p s i ∧ deficits p s i ≤ 2 * k at d₁
    change 0 ≤ deficits p s j ∧ deficits p s j ≤ 2 * k at d₂
    omega

theorem inactive_dominated {whole : Finset ι} {low high : Finset (Finset ι)}
    (lowOcc : low.Nonempty) (highOcc : high.Nonempty)
    (insideL : ∀ a ∈ low, a ⊆ whole) (insideH : ∀ a ∈ high, a ⊆ whole)
    (cross : ∀ a ∈ low, ∀ b ∈ high, ¬ a ⊆ b)
    (lossL lossH : Finset ι → ℕ) (bL : ∀ a ∈ low, lossL a ≤ 1)
    (bH : ∀ a ∈ high, lossH a ≤ 1)
    (a b c da db dc s : ℕ) (pos : 1 ≤ s)
    (lowMin : PairMinimum whole low low lossL lossL a da)
    (midMin : PairMinimum whole low high lossL lossH b db)
    (highMin : PairMinimum whole high high lossH lossH c dc)
    (r : ℤ) (large : (whole.card : ℤ) + s ≤ r)
    (i : Fin 4) (unused : ¬ active low high i) :
    value ⟨a,b,c,da,db,dc⟩ s r 0 ≤ value ⟨a,b,c,da,db,dc⟩ s r i := by
  have lo (hl : ¬ 2 ≤ low.card) :
      value ⟨a,b,c,da,db,dc⟩ s r 0 ≤ value ⟨a,b,c,da,db,dc⟩ s r 1 ∧
      value ⟨a,b,c,da,db,dc⟩ s r 0 ≤ value ⟨a,b,c,da,db,dc⟩ s r 3 := by
    obtain ⟨x, hx⟩ := card_eq_one.mp (show low.card = 1 by have := card_pos.mpr lowOcc; omega)
    subst low
    exact singleton_low_redundant whole x high (insideL x (by simp)) insideH
      (cross x (by simp)) lossL lossH (bL x (by simp)) bH a b c da db dc s
      lowMin midMin highMin r large pos
  have hi (hh : ¬ 2 ≤ high.card) :
      value ⟨a,b,c,da,db,dc⟩ s r 0 ≤ value ⟨a,b,c,da,db,dc⟩ s r 2 ∧
      value ⟨a,b,c,da,db,dc⟩ s r 0 ≤ value ⟨a,b,c,da,db,dc⟩ s r 3 := by
    obtain ⟨x, hx⟩ := card_eq_one.mp (show high.card = 1 by have := card_pos.mpr highOcc; omega)
    subst high
    exact singleton_high_redundant whole x low (insideH x (by simp)) insideL
      lossL lossH bL (bH x (by simp)) a b c da db dc s lowMin midMin highMin r large pos
  fin_cases i <;> dsimp [active] at unused
  · exact (unused trivial).elim
  · exact (lo unused).1
  · exact (hi unused).1
  · by_cases hl : 2 ≤ low.card
    · exact (hi (fun hh => unused ⟨hl, hh⟩)).2
    · exact (lo hl).2

theorem active_affine_minimum (p : ClassPrices) (s cut : ℤ) (keep : Fin 4 → Prop)
    (zero : keep 0)
    (ordered : ∀ r : ℤ, cut ≤ r → r % 2 = 1 →
      ∀ i j : Fin 4, keep i → keep j → slopes p s i < slopes p s j → value p s r i ≤ value p s r j)
    (dominated : ∀ r : ℤ, cut ≤ r → r % 2 = 1 →
      ∀ i : Fin 4, ¬ keep i → value p s r 0 ≤ value p s r i) :
    ∃ i : Fin 4, keep i ∧ (∀ j, keep j → slopes p s i ≤ slopes p s j) ∧
      ∀ r, cut ≤ r → r % 2 = 1 →
        affineMin p s r = slopes p s i * r - deficits p s i := by
  classical
  let live := (Finset.univ : Finset (Fin 4)).filter keep
  have nonempty : live.Nonempty := ⟨0, by simp [live, zero]⟩
  obtain ⟨q, qMem, qLeast⟩ := Finset.exists_min_image live (slopes p s) nonempty
  let ties := live.filter (fun j => slopes p s j = slopes p s q)
  have occupied : ties.Nonempty := ⟨q, mem_filter.mpr ⟨qMem, rfl⟩⟩
  obtain ⟨i, iMem, iBest⟩ := Finset.exists_max_image ties (deficits p s) occupied
  have eq := (Finset.mem_filter.mp iMem).2
  have liveI : keep i := (mem_filter.mp (mem_filter.mp iMem).1).2
  have minSlope (j : Fin 4) (hj : keep j) : slopes p s i ≤ slopes p s j :=
    eq ▸ qLeast j (by simp [live, hj])
  refine ⟨i, liveI, minSlope, ?_⟩
  intro r hr odd
  apply minimum_is_value
  have smaller (j : Fin 4) (hj : keep j) : value p s r i ≤ value p s r j := by
    rcases (minSlope j hj).eq_or_lt with tied | separated
    · have mem : j ∈ ties := by simp [ties, live, hj, ← tied, eq]
      have tieBest := iBest j mem
      simp only [value, tied]
      omega
    · exact ordered r hr odd i j liveI hj separated
  intro j
  by_cases hj : keep j
  · exact smaller j hj
  · exact (smaller 0 zero).trans (dominated r hr odd j hj)


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope
