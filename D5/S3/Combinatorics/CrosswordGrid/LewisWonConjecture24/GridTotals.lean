/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/GridTotals
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate the across and down word totals to the size of a board. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.LineProducts

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

open private rookCount_eq_sum_mixedChoices from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open private card_acrossChoices_add_intersections card_downChoices_add_intersections from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.PlacementUpper

open private acrossLine_special mem_acrossLineWords from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open private mem_rowBlacks blackCount_transpose card_goodRows card_acrossLineWords_le
    goodRows_subset_special from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n : ℕ} {W : Finset (Cell n)}

private theorem sum_special_row_blacks (W : Finset (Cell n)) :
    ∑ i ∈ (ordinaryRows W)ᶜ, (rowBlacks W i).card = blackCount W := by
  classical
  unfold blackCount
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (ordinaryRows W)ᶜ)
    (fun c hc => by simpa using (show ¬ OrdinaryRow W c.1 from
      fun ho => (Finset.mem_compl.mp hc) (ho c.2)))]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.card_bij' (s := Wᶜ.filter fun c => c.1 = i) (t := rowBlacks W i)
    (fun c _ => c.2) (fun j _ => (i,j))
  · intro c hc
    obtain ⟨hc, he⟩ := Finset.mem_filter.mp hc
    have heq : (i, c.2) = c := Prod.ext he.symm rfl
    rw [mem_rowBlacks, heq]
    exact Finset.mem_compl.mp hc
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (mem_rowBlacks.mp hj), rfl⟩
  · intro c hc
    exact Prod.ext (Finset.mem_filter.mp hc).2.symm rfl
  · intros
    rfl

private theorem sum_special_row_words (W : Finset (Cell n)) :
    ∑ i ∈ (ordinaryRows W)ᶜ, (acrossLineWords W i).card = Fintype.card (AcrossWords W) := by
  classical
  rw [← Finset.card_univ (α := AcrossWords W),
    Finset.card_eq_sum_card_fiberwise (f := acrossLine) (t := (ordinaryRows W)ᶜ)
      (fun w _ => by simpa using acrossLine_special w)]
  rfl

private theorem special_rows_le_blackCount (W : Finset (Cell n)) :
    ((ordinaryRows W)ᶜ).card ≤ blackCount W := by
  rw [← sum_special_row_blacks W]
  calc
    _ = ∑ _i ∈ (ordinaryRows W)ᶜ, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      have h : ¬ OrdinaryRow W i := by simpa using hi
      rw [OrdinaryRow, not_forall] at h
      obtain ⟨j, hj⟩ := h
      exact Finset.card_pos.mpr ⟨j, mem_rowBlacks.mpr hj⟩

private theorem special_cols_le_blackCount (W : Finset (Cell n)) :
    ((ordinaryCols W)ᶜ).card ≤ blackCount W := by
  have hr : ordinaryRows (transposeGrid W) = ordinaryCols W := by ext i; simp
  simpa only [hr, blackCount_transpose] using special_rows_le_blackCount (transposeGrid W)

private theorem single_rows_le_blackCount (W : Finset (Cell n)) :
    (singleRows W).card ≤ blackCount W := by
  rw [← card_goodRows]
  exact (Finset.card_le_card (goodRows_subset_special W)).trans (special_rows_le_blackCount W)

private theorem across_words_le_blackCount_add_special (W : Finset (Cell n)) :
    Fintype.card (AcrossWords W) ≤ blackCount W + ((ordinaryRows W)ᶜ).card := by
  rw [← sum_special_row_words W]
  calc
    _ ≤ ∑ i ∈ (ordinaryRows W)ᶜ, ((rowBlacks W i).card + 1) :=
      Finset.sum_le_sum fun i _ => card_acrossLineWords_le W i
    _ = _ := by rw [Finset.sum_add_distrib, sum_special_row_blacks]; simp

private theorem special_row_words_pos (W : Finset (Cell n)) (hs : blackCount W < n)
    {i : Fin n} (hi : i ∈ (ordinaryRows W)ᶜ) :
    0 < (acrossLineWords W i).card := by
  classical
  have hblack : (rowBlacks W i).card ≤ blackCount W := by
    rw [← sum_special_row_blacks W]
    exact Finset.single_le_sum (f := fun j => (rowBlacks W j).card) (fun _ _ => Nat.zero_le _) hi
  have hwhite : ∃ j : Fin n, (i,j) ∈ W := by
    by_contra h
    push Not at h
    have he : rowBlacks W i = Finset.univ := by ext j; simp [h]
    rw [he, Finset.card_univ, Fintype.card_fin] at hblack
    omega
  obtain ⟨j, hj⟩ := hwhite
  exact Finset.card_pos.mpr
    ⟨Quotient.mk (acrossWordSetoid W) ⟨(i,j), hj, by simpa using hi⟩, mem_acrossLineWords.mpr rfl⟩

private theorem total_across_words_ge_size (W : Finset (Cell n)) (hs : blackCount W < n) :
    n ≤ (ordinaryRows W).card + Fintype.card (AcrossWords W) := by
  have h : ((ordinaryRows W)ᶜ).card ≤ Fintype.card (AcrossWords W) := by
    rw [← sum_special_row_words W]
    calc
      _ = ∑ _i ∈ (ordinaryRows W)ᶜ, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ hi => special_row_words_pos W hs hi
  have hr : (ordinaryRows W).card + ((ordinaryRows W)ᶜ).card = n := by simp
  omega

/-- Any nonzero term of the exact finite count has equal total word counts. -/
private theorem word_totals_eq_of_rookCount_pos (W : Finset (Cell n)) (h : 0 < rookCount W) :
    (ordinaryRows W).card + Fintype.card (AcrossWords W) =
      (ordinaryCols W).card + Fintype.card (DownWords W) := by
  classical
  by_contra hneq
  rw [rookCount_eq_sum_mixedChoices] at h
  have hz : ∀ (E : SpecialMatchings W) (X : AcrossChoices E) (Y : DownChoices E),
      (ordinaryRows W).card - Y.val.card ≠ (ordinaryCols W).card - X.val.card := by
    intro E X Y hm
    have hx : X.val.card ≤ (ordinaryCols W).card :=
      Finset.card_le_card_of_injOn Prod.snd
        (fun c hc => by simpa using (X.property.lines c hc).2)
        (fun c hc d hd he => X.property.injectiveCol c hc d hd he)
    have hy : Y.val.card ≤ (ordinaryRows W).card :=
      Finset.card_le_card_of_injOn Prod.fst
        (fun c hc => by simpa using (Y.property.lines c hc).1)
        (fun c hc d hd he => Y.property.injectiveRow c hc d hd he)
    have hA := card_acrossChoices_add_intersections X
    have hD := card_downChoices_add_intersections Y
    exact hneq (by omega)
  simp only [ite_eq_right (hz _ _ _), Finset.sum_const_zero, lt_irrefl] at h

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
