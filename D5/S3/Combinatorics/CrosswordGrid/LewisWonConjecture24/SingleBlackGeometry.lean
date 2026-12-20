/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/SingleBlackGeometry
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compute nested capacities for rows with one interior black cell. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PlacementUpper
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.NestedChoices
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlack

open scoped BigOperators

open private card_choices_eq_prod from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.NestedChoices

open private mem_ordinaryCols from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open private card_intersectionEdges from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PlacementUpper

open private single_black_pair_upper from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlack

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
open D5.S3.Combinatorics.CrosswordRookCounts

variable {n : ℕ} {W : Finset (Cell n)}

/-- The black cell is the only one in the row, and there are white cells on both sides. -/
def SingleInteriorBlackRow (W : Finset (Cell n)) (i j : Fin n) : Prop :=
  (∀ s : Fin n, (i, s) ∈ W ↔ s ≠ j) ∧ 0 < j.val ∧ j.val + 1 < n

noncomputable def leftOrdinaryCols (W : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  (ordinaryCols W).filter fun s => s < j

noncomputable def rightOrdinaryCols (W : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  (ordinaryCols W).filter fun s => j < s

/-- Increasing black columns order the left-word allowed sets by inclusion. -/
private theorem leftOrdinaryCols_mono (W : Finset (Cell n)) : Monotone (leftOrdinaryCols W) := by
  intro j j' hj s hs
  obtain ⟨ho, hl⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨ho, hl.trans_le hj⟩

/-- Decreasing black columns order the right-word allowed sets by inclusion. -/
private theorem rightOrdinaryCols_anti (W : Finset (Cell n)) : Antitone (rightOrdinaryCols W) := by
  intro j j' hj s hs
  obtain ⟨ho, hr⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨ho, hj.trans_lt hr⟩

noncomputable def leftSpecialCols (W : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  (ordinaryCols W)ᶜ.filter fun s => s < j

noncomputable def rightSpecialCols (W : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  (ordinaryCols W)ᶜ.filter fun s => j < s

/-- The two maximal words in a single-interior-black row are exactly the two open
sides of the black column. -/
private theorem sameAcross_single_black_iff {i j l r : Fin n} (h : SingleInteriorBlackRow W i j) :
    SameAcross W (i, l) (i, r) ↔ (l < j ∧ r < j) ∨ (j < l ∧ j < r) := by
  simp only [SameAcross, true_and, h.1]
  constructor
  · intro hs
    by_cases hl : l < j
    · left
      refine ⟨hl, lt_of_not_ge ?_⟩
      intro hr
      exact hs j ((min_le_left _ _).trans hl.le) (hr.trans (le_max_right _ _)) rfl
    · right
      have hjl : j ≤ l := le_of_not_gt hl
      refine ⟨lt_of_le_of_ne hjl ?_, lt_of_not_ge ?_⟩
      · intro eq
        exact hs l (min_le_left _ _) (le_max_left _ _) eq.symm
      · intro hr
        exact hs j ((min_le_right _ _).trans hr) (hjl.trans (le_max_left _ _)) rfl
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) s hmin hmax
    · exact (hmax.trans_lt (max_lt hl hr)).ne
    · exact (lt_of_lt_of_le (lt_min hl hr) hmin).ne'

private theorem card_left_add_right {j : Fin n} (T : Finset (Fin n)) (hj : j ∉ T) :
    (T.filter (· < j)).card + (T.filter (j < ·)).card = T.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hs
      rcases lt_or_gt_of_ne (show s ≠ j from fun eq => hj (eq ▸ hs)) with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
  · exact Finset.disjoint_left.mpr fun s hl hr =>
      ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hr).2).false

private theorem single_black_ordinary_col_sum {i j : Fin n} (h : SingleInteriorBlackRow W i j) :
    (leftOrdinaryCols W j).card + (rightOrdinaryCols W j).card = (ordinaryCols W).card := by
  apply card_left_add_right
  exact fun hj => (h.1 j).mp ((mem_ordinaryCols j).mp hj i) rfl

/-- The degree sum is the number of special columns less one. Every special
column other than the row's own black column meets exactly one of its words. -/
private theorem single_black_special_col_sum {i j : Fin n} (h : SingleInteriorBlackRow W i j) :
    (leftSpecialCols W j).card + (rightSpecialCols W j).card + 1 =
      ((ordinaryCols W)ᶜ).card := by
  classical
  have hj : j ∈ (ordinaryCols W)ᶜ := by
    simpa using (show ¬ OrdinaryCol W j from fun hj => (h.1 j).mp (hj i) rfl)
  have hL : (((ordinaryCols W)ᶜ.erase j).filter (· < j)) = leftSpecialCols W j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_erase, leftSpecialCols]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  have hR : (((ordinaryCols W)ᶜ.erase j).filter (j < ·)) = rightSpecialCols W j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_erase, rightSpecialCols]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  rw [← hL, ← hR, card_left_add_right _ (Finset.notMem_erase _ _), Finset.card_erase_add_one hj]

/-- The signed capacities subtract the original ranks before taking the floor.
The left rank is k and the right rank is the reverse rank a - 1 - k. -/
private theorem single_black_ranked_capacity_sum {i j : Fin n} {a : ℕ} (k : Fin a)
    (h : SingleInteriorBlackRow W i j) :
    ((leftOrdinaryCols W j).card : ℝ) - (k.val : ℝ) +
        (((rightOrdinaryCols W j).card : ℝ) - (k.rev.val : ℝ)) =
      (n : ℝ) - (((ordinaryCols W)ᶜ).card : ℝ) - (a : ℝ) + 1 := by
  have ho := single_black_ordinary_col_sum h
  have hc : (ordinaryCols W).card + ((ordinaryCols W)ᶜ).card = n := by
    simp
  have hk : k.val + k.rev.val + 1 = a := by
    rw [Fin.val_rev]
    have := k.isLt
    omega
  have htotal : (leftOrdinaryCols W j).card + (rightOrdinaryCols W j).card +
      ((ordinaryCols W)ᶜ).card = n := by omega
  have hsum : ((leftOrdinaryCols W j).card : ℝ) + (rightOrdinaryCols W j).card +
      ((ordinaryCols W)ᶜ).card = n := by exact_mod_cast htotal
  have hr : (k.val : ℝ) + (k.rev.val : ℝ) + 1 = a := by exact_mod_cast hk
  linarith

/-- Nested eligible sets after deleting matched words obey the signed-rank
capacity bound, including when an original signed capacity is negative. -/
private theorem card_nested_choices_le_floored {α : Type*} [Fintype α] [DecidableEq α]
    {a b : ℕ} (A : Fin a → Finset α) (hA : Monotone A) (kept : Fin b → Fin a)
    (hkept : Monotone kept) (t : ℕ) (hrank : ∀ j, (kept j).val ≤ j.val + t)
    (floor : ℝ) (hf : 0 ≤ floor) :
    (Fintype.card (Choices (A ∘ kept)) : ℝ) ≤
      ∏ j : Fin b, (max floor (((A (kept j)).card : ℝ) - (kept j).val) + t) := by
  rw [card_choices_eq_prod _ (hA.comp hkept), Nat.cast_prod]
  apply Finset.prod_le_prod₀
  · intro j _
    positivity
  · intro j _
    have hr : ((kept j).val : ℝ) ≤ (j.val : ℝ) + t := by exact_mod_cast hrank j
    change (↑((A (kept j)).card - j.val) : ℝ) ≤ _
    by_cases hj : j.val ≤ (A (kept j)).card
    · rw [Nat.cast_sub hj]
      linarith [le_max_right floor (((A (kept j)).card : ℝ) - (kept j).val)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj), Nat.cast_zero]
      exact add_nonneg (hf.trans (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem orderEmb_rank_shift {a b : ℕ} (f : Fin b ↪o Fin a) (i : Fin b) :
    (f i).val + b ≤ i.val + a := by
  have h := Finset.card_le_card_of_injOn f
    (s := Finset.Ici i) (t := Finset.Ici (f i))
    (fun j hj => Finset.mem_Ici.mpr (f.monotone (Finset.mem_Ici.mp hj)))
    f.injective.injOn
  simp only [Fin.card_Ici] at h
  omega

/-- The cardinality of a nested family after deleting matched endpoints. Each
deleted rank maps to a distinct matched vertex, so the rank shift is at most
the number of edges in the partial matching. -/
private theorem card_nested_choices_delete_endpoints {α β ε : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε] {a : ℕ}
    (A : Fin a → Finset β) (hA : Monotone A) (word : Fin a ↪ α)
    (endpoint : ε → α) (E : Finset ε) (floor : ℝ) (hf : 0 ≤ floor) :
    let kept := Finset.univ.filter fun i => word i ∉ E.image endpoint
    let retain := kept.orderEmbOfFin rfl
    (Fintype.card (Choices (A ∘ retain)) : ℝ) ≤
      ∏ i ∈ kept, (max floor (((A i).card : ℝ) - i.val) + E.card) := by
  classical
  let kept : Finset (Fin a) := Finset.univ.filter fun i => word i ∉ E.image endpoint
  let retain : Fin kept.card ↪o Fin a := kept.orderEmbOfFin rfl
  have hremoved : keptᶜ.card ≤ E.card := by
    calc
      keptᶜ.card ≤ (E.image endpoint).card := by
        apply Finset.card_le_card_of_injOn word _ word.injective.injOn
        intro i hi
        simpa [kept] using hi
      _ ≤ _ := Finset.card_image_le
  have hcard : kept.card + keptᶜ.card = a := by simp
  have hrank (i : Fin kept.card) : (retain i).val ≤ i.val + E.card := by
    have hs := orderEmb_rank_shift retain i
    omega
  change (Fintype.card (Choices (A ∘ retain)) : ℝ) ≤ _
  refine (card_nested_choices_le_floored A hA retain retain.monotone E.card hrank floor hf).trans_eq ?_
  let cap (i : Fin a) := max floor (((A i).card : ℝ) - i.val) + E.card
  change (∏ i, cap (retain i)) = ∏ i ∈ kept, cap i
  calc
    _ = ∏ i ∈ Finset.univ.map retain.toEmbedding, cap i := (Finset.prod_map ..).symm
    _ = _ := by dsimp only [retain]; rw [Finset.map_orderEmbOfFin_univ]

private theorem single_black_degree_of_side {i j s : Fin n}
    (h : SingleInteriorBlackRow W i j) (hs : s ≠ j)
    (side : Fin n → Prop) [DecidablePred side]
    (hside : ∀ l, SameAcross W (i, l) (i, s) ↔ side l)
    (hwhite : ∀ l, side l → l ≠ j) :
    intersectionDegree Finset.univ (acrossEndpoint (W := W))
        (Quotient.mk (acrossWordSetoid W) ⟨(i, s), (h.1 s).mpr hs,
          fun ho => (h.1 j).mp (ho j) rfl⟩) =
      ((ordinaryCols W)ᶜ.filter side).card := by
  classical
  let w : AcrossWords W := Quotient.mk (acrossWordSetoid W)
    ⟨(i, s), (h.1 s).mpr hs, fun ho => (h.1 j).mp (ho j) rfl⟩
  let S : Finset (IntersectionCells W) :=
    Finset.univ.filter (fun c => acrossEndpoint c = w)
  have hS {c : IntersectionCells W} (hc : c ∈ S) : SameAcross W c.val (i, s) :=
    Quotient.exact (Finset.mem_filter.mp hc).2
  let f (c : IntersectionCells W) := c.val.2
  have hi : Set.InjOn f (↑S : Set (IntersectionCells W)) := by
    intro c hc d hd hcd
    apply Subtype.ext
    exact Prod.ext ((hS hc).1.trans (hS hd).1.symm) hcd
  change S.card = _
  rw [← Finset.card_image_of_injOn hi]
  congr 1
  ext l
  constructor
  · intro hl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
    apply Finset.mem_filter.mpr
    refine ⟨by simpa [f] using c.property.2.2, (hside _).mp ?_⟩
    have hrow : c.val.1 = i := (hS hc).1
    exact ⟨rfl, by simpa only [hrow] using (hS hc).2⟩
  · intro hl
    obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hl
    let c : IntersectionCells W := ⟨(i, l), (h.1 l).mpr (hwhite l hp),
      fun ho => (h.1 j).mp (ho j) rfl, by simpa using hc⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Quotient.sound ((hside l).mpr hp)

/-- The correction bound for the actual two horizontal word vertices of a row.
The ranks are those in the increasing and decreasing black-column orders. -/
private theorem single_black_row_degree_product_upper {i j l r : Fin n} {a k : ℕ}
    (h : SingleInteriorBlackRow W i j) (hl : l < j) (hr : j < r) (rank : Fin a)
    (hsparse : 256 * k ≤ n) (ha : a ≤ k) (hc : ((ordinaryCols W)ᶜ).card ≤ k) :
    let Q := (n : ℝ) * Real.exp (64 * (k : ℝ) / n)
    let leftWord : AcrossWords W := Quotient.mk (acrossWordSetoid W)
      ⟨(i, l), (h.1 l).mpr hl.ne, fun ho => (h.1 j).mp (ho j) rfl⟩
    let rightWord : AcrossWords W := Quotient.mk (acrossWordSetoid W)
      ⟨(i, r), (h.1 r).mpr hr.ne', fun ho => (h.1 j).mp (ho j) rfl⟩
    let x := max ((n : ℝ) / 16) (((leftOrdinaryCols W j).card : ℝ) - rank.val)
    let y := max ((n : ℝ) / 16) (((rightOrdinaryCols W j).card : ℝ) - rank.rev.val)
    Real.sqrt (x ^ 2 + Q * intersectionDegree Finset.univ acrossEndpoint leftWord) *
        Real.sqrt (y ^ 2 + Q * intersectionDegree Finset.univ acrossEndpoint rightWord) ≤
      ((n : ℝ) / 2) ^ 2 * Real.exp (-2 * (a : ℝ) / n + 452 * ((k : ℝ) / n) ^ 2) := by
  dsimp only
  rw [single_black_degree_of_side h hl.ne (· < j)
      (fun c => by rw [sameAcross_single_black_iff h]; grind)
      (fun _ hc' => hc'.ne),
    single_black_degree_of_side h hr.ne' (j < ·)
      (fun c => by rw [sameAcross_single_black_iff h]; grind)
      (fun _ hc' => hc'.ne')]
  change Real.sqrt (max ((n : ℝ) / 16)
      (((leftOrdinaryCols W j).card : ℝ) - rank.val) ^ 2 +
        ((n : ℝ) * Real.exp (64 * (k : ℝ) / n)) * (leftSpecialCols W j).card) *
    Real.sqrt (max ((n : ℝ) / 16)
      (((rightOrdinaryCols W j).card : ℝ) - rank.rev.val) ^ 2 +
        ((n : ℝ) * Real.exp (64 * (k : ℝ) / n)) * (rightSpecialCols W j).card) ≤ _
  have hdeg := single_black_special_col_sum h
  have hc₀ : 1 ≤ ((ordinaryCols W)ᶜ).card := by omega
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hdeg' : ((leftSpecialCols W j).card : ℝ) + (rightSpecialCols W j).card =
      ((ordinaryCols W)ᶜ).card - 1 := by
    have hdeg'' : ((leftSpecialCols W j).card : ℝ) + (rightSpecialCols W j).card + 1 =
        ((ordinaryCols W)ᶜ).card := by exact_mod_cast hdeg
    linarith
  have hcapL : (leftOrdinaryCols W j).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (leftOrdinaryCols W j))
  have hcapR : (rightOrdinaryCols W j).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (rightOrdinaryCols W j))
  have hcapL' : ((leftOrdinaryCols W j).card : ℝ) - rank.val ≤ n :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hcapL)
  have hcapR' : ((rightOrdinaryCols W j).card : ℝ) - rank.rev.val ≤ n :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hcapR)
  refine (single_black_pair_upper hn (Nat.cast_nonneg k) (by exact_mod_cast hsparse)
    (Nat.cast_nonneg a) (by exact_mod_cast ha) (by exact_mod_cast hc₀) (by exact_mod_cast hc)
    hcapL' hcapR' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (single_black_ranked_capacity_sum rank h) hdeg').trans ?_
  calc
    ((n : ℝ) / 2) ^ 2 - n * (a : ℝ) / 2 + 113 * (k : ℝ) ^ 2 =
        ((n : ℝ) / 2) ^ 2 * (1 + (-2 * (a : ℝ) / n + 452 * ((k : ℝ) / n) ^ 2)) := by
          field_simp
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using
        Real.add_one_le_exp (-2 * (a : ℝ) / n + 452 * ((k : ℝ) / n) ^ 2))
      (sq_nonneg _)

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
