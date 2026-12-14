/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/Defect
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Count the word deficit and relate exceptional lines to black cells. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

open private acrossLine_special mem_acrossWordCols_iff acrossWordCols_disjoint mem_acrossLineWords from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
variable {n : ℕ} {W : Finset (Cell n)}

noncomputable def rowBlacks (W : Finset (Cell n)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => (i,j) ∉ W

@[simp] private theorem mem_rowBlacks {i j : Fin n} : j ∈ rowBlacks W i ↔ (i,j) ∉ W := by
  classical
  simp [rowBlacks]

private theorem blackCount_transpose (W : Finset (Cell n)) :
    blackCount (transposeGrid W) = blackCount W := by
  have h (S : Finset (Cell n)) : S.card + Sᶜ.card = Fintype.card (Cell n) :=
    Finset.card_add_card_compl S
  have ht : (transposeGrid W).card = W.card := Finset.card_map _
  have hW := h W
  have hT := h (transposeGrid W)
  unfold blackCount
  omega

noncomputable def goodRows (W : Finset (Cell n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, SingleInteriorBlackRow W i j

@[simp] private theorem mem_goodRows {i : Fin n} : i ∈ goodRows W ↔ ∃ j, SingleInteriorBlackRow W i j := by
  classical
  simp [goodRows]

private theorem single_black_unique {i j l : Fin n} (h : SingleInteriorBlackRow W i j)
    (hl : SingleInteriorBlackRow W i l) : j = l := by
  by_contra he
  exact (h.1 j).mp ((hl.1 j).mpr he) rfl

private theorem card_goodRows (W : Finset (Cell n)) : (goodRows W).card = (singleRows W).card := by
  classical
  let f (q : Fin n ×ₗ Fin n) := (ofLex q).2
  have he : (singleRows W).image f = goodRows W := by
    ext i
    simp only [Finset.mem_image, mem_goodRows]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(ofLex q).1, (Finset.mem_filter.mp hq).2⟩
    · rintro ⟨j, hj⟩
      exact ⟨toLex (j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [← he]
  apply Finset.card_image_of_injOn
  intro q hq r hr h
  have hq' := (Finset.mem_filter.mp hq).2
  have hr' := (Finset.mem_filter.mp hr).2
  change (ofLex q).2 = (ofLex r).2 at h
  rw [← h] at hr'
  exact Prod.ext (single_black_unique hq' hr') h

private theorem acrossWordCols_nonempty (w : AcrossWords W) : (acrossWordCols w).Nonempty := by
  refine Quotient.inductionOn w fun c => ⟨c.val.2, ?_⟩
  exact (mem_acrossWordCols_iff _ _).mpr ⟨by simpa using c.property.1, rfl⟩

private noncomputable def wordStart (w : AcrossWords W) : Fin n :=
  (acrossWordCols w).min' (acrossWordCols_nonempty w)

private theorem wordStart_mem (w : AcrossWords W) : wordStart w ∈ acrossWordCols w :=
  Finset.min'_mem _ _

private theorem start_pred_black (w : AcrossWords W) (h : 0 < (wordStart w).val) :
    (acrossLine w, (⟨(wordStart w).val - 1, by omega⟩ : Fin n)) ∉ W := by
  let j := wordStart w
  let l : Fin n := ⟨j.val - 1, by omega⟩
  have hlt : l < j := by
    change j.val - 1 < j.val
    exact Nat.sub_lt h (by decide)
  obtain ⟨hw, he⟩ := (mem_acrossWordCols_iff w j).mp (wordStart_mem w)
  intro hl
  have hsame : SameAcross W (acrossLine w, l) (acrossLine w, j) := by
    refine ⟨rfl, ?_⟩
    change ∀ s, min l j ≤ s → s ≤ max l j → (acrossLine w, s) ∈ W
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    intro s ha hb
    have hs : s = l ∨ s = j := by
      have ha' : l.val ≤ s.val := ha
      have hb' : s.val ≤ j.val := hb
      change j.val - 1 ≤ s.val at ha'
      rcases (show s.val = l.val ∨ s.val = j.val by change _ = j.val - 1 ∨ _; omega) with e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    exact hs.elim (fun e => e.symm ▸ hl) (fun e => e.symm ▸ hw)
  have hl' : l ∈ acrossWordCols w := (mem_acrossWordCols_iff w l).mpr
    ⟨hl, (Quotient.sound hsame).trans he⟩
  exact (not_le_of_gt hlt) (Finset.min'_le _ _ hl')

private theorem card_acrossLineWords_le (W : Finset (Cell n)) (i : Fin n) :
    (acrossLineWords W i).card ≤ (rowBlacks W i).card + 1 := by
  classical
  let f (j : Fin n) := j.val + 1
  let target := insert 0 ((rowBlacks W i).image f)
  have ht : ∀ w ∈ acrossLineWords W i, (wordStart w).val ∈ target := by
    intro w hw
    by_cases h : 0 < (wordStart w).val
    · let j : Fin n := ⟨(wordStart w).val - 1, by omega⟩
      have hj : j ∈ rowBlacks W i := by
        rw [mem_rowBlacks, ← mem_acrossLineWords.mp hw]
        exact start_pred_black w h
      have he : f j = (wordStart w).val := by dsimp [f,j]; omega
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, he⟩)
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
  have hi : Set.InjOn (fun w => (wordStart w).val) (↑(acrossLineWords W i) : Set (AcrossWords W)) := by
    intro v hv w hw he
    by_contra hn
    have hd := acrossWordCols_disjoint
      ((mem_acrossLineWords.mp hv).trans (mem_acrossLineWords.mp hw).symm) hn
    exact Finset.disjoint_left.mp hd (wordStart_mem v) ((Fin.ext he).symm ▸ wordStart_mem w)
  exact (Finset.card_le_card_of_injOn _ ht hi).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))

private theorem one_black_row {i : Fin n} (h : (rowBlacks W i).card = 1) :
    ∃ j : Fin n, ∀ s : Fin n, (i,s) ∈ W ↔ s ≠ j := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  refine ⟨j, fun s => ?_⟩
  have hs : (i,s) ∉ W ↔ s = j := by rw [← mem_rowBlacks, hj, Finset.mem_singleton]
  tauto

private theorem good_of_one_black_two_words {i : Fin n}
    (hs : (rowBlacks W i).card = 1) (hp : 2 ≤ (acrossLineWords W i).card) :
    i ∈ goodRows W := by
  classical
  obtain ⟨j, hj⟩ := one_black_row hs
  apply mem_goodRows.mpr
  refine ⟨j, hj, ?_⟩
  by_contra h
  have hside : (∀ s : Fin n, s ≠ j → s < j) ∨ (∀ s : Fin n, s ≠ j → j < s) := by
    by_cases hzero : 0 < j.val
    · left
      have hn := j.isLt
      have hmax : j.val + 1 = n := by omega
      exact fun s he => lt_of_le_of_ne (by
        change s.val ≤ j.val
        have := s.isLt
        omega) he
    · right
      exact fun s he => lt_of_le_of_ne (by
        change j.val ≤ s.val
        omega) (Ne.symm he)
  have hsame : ∀ w ∈ acrossLineWords W i, ∀ v ∈ acrossLineWords W i, w = v := by
    intro w
    refine Quotient.inductionOn w fun c hc v => ?_
    refine Quotient.inductionOn v fun d hd => ?_
    have hc' : c.val.1 = i := mem_acrossLineWords.mp hc
    have hd' : d.val.1 = i := mem_acrossLineWords.mp hd
    have cwhite : (i,c.val.2) ∈ W := by rw [← hc']; exact c.property.1
    have dwhite : (i,d.val.2) ∈ W := by rw [← hd']; exact d.property.1
    apply Quotient.sound
    change SameAcross W c.val d.val
    refine ⟨hc'.trans hd'.symm, ?_⟩
    rw [hc']
    intro s ha hb
    apply (hj _).mpr
    rcases hside with hl | hr
    · exact (hb.trans_lt (max_lt (hl _ ((hj _).mp cwhite)) (hl _ ((hj _).mp dwhite)))).ne
    · exact ((lt_min (hr _ ((hj _).mp cwhite)) (hr _ ((hj _).mp dwhite))).trans_le ha).ne'
  have hc : (acrossLineWords W i).card ≤ 1 := Finset.card_le_one.mpr hsame
  omega

noncomputable def rowExcess (W : Finset (Cell n)) : ℕ :=
  ∑ i ∈ (ordinaryRows W)ᶜ, ((acrossLineWords W i).card - 2)

private theorem row_black_sum (W : Finset (Cell n)) :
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
    apply mem_rowBlacks.mpr
    have hp : (i, c.2) = c := Prod.ext he.symm rfl
    rw [hp]
    exact Finset.mem_compl.mp hc
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (mem_rowBlacks.mp hj), rfl⟩
  · intro c hc
    exact Prod.ext (Finset.mem_filter.mp hc).2.symm rfl
  · intros
    rfl

private theorem row_word_sum (W : Finset (Cell n)) :
    ∑ i ∈ (ordinaryRows W)ᶜ, (acrossLineWords W i).card = Fintype.card (AcrossWords W) := by
  classical
  rw [← Finset.card_univ (α := AcrossWords W),
    Finset.card_eq_sum_card_fiberwise (f := acrossLine) (t := (ordinaryRows W)ᶜ)
      (fun w _ => by simpa using acrossLine_special w)]
  rfl

private theorem goodRows_subset_special (W : Finset (Cell n)) :
    goodRows W ⊆ (ordinaryRows W)ᶜ := by
  intro i hi
  obtain ⟨j, h⟩ := mem_goodRows.mp hi
  simpa using (show ¬ OrdinaryRow W i from fun ho => (h.1 j).mp (ho j) rfl)

private theorem row_black_positive {i : Fin n} (hi : i ∈ (ordinaryRows W)ᶜ) :
    0 < (rowBlacks W i).card := by
  classical
  have h : ¬ OrdinaryRow W i := by simpa using hi
  rw [OrdinaryRow, not_forall] at h
  obtain ⟨j, hj⟩ := h
  exact Finset.card_pos.mpr ⟨j, mem_rowBlacks.mpr hj⟩

private theorem row_defect_pointwise {i : Fin n} (hi : i ∈ (ordinaryRows W)ᶜ) :
    (rowBlacks W i).card ≤ (if i ∈ goodRows W then 1 else 0) +
      2 * ((acrossLineWords W i).card - 2) +
      2 * ((rowBlacks W i).card + 1 - (acrossLineWords W i).card) ∧
    (if i ∈ goodRows W then 0 else (acrossLineWords W i).card) ≤
      3 * ((acrossLineWords W i).card - 2) +
      2 * ((rowBlacks W i).card + 1 - (acrossLineWords W i).card) := by
  have hs := row_black_positive hi
  have hp := card_acrossLineWords_le W i
  by_cases hg : i ∈ goodRows W
  · obtain ⟨j, hj⟩ := mem_goodRows.mp hg
    have he : rowBlacks W i = {j} := by
      ext s
      simp [hj.1 s]
    simp only [ite_eq_left hg, he, Finset.card_singleton]
    omega
  · have hd : (rowBlacks W i).card ≠ 1 ∨ (acrossLineWords W i).card < 2 := by
      by_contra he
      push Not at he
      exact hg (good_of_one_black_two_words he.1 he.2)
    simp only [ite_eq_right hg]
    omega

private theorem row_defect_sum (W : Finset (Cell n)) (d : ℕ)
    (h : (ordinaryRows W).card + Fintype.card (AcrossWords W) = n + d) :
    let k := blackCount W
    let a := (singleRows W).card
    let J := rowExcess W
    d ≤ k ∧ k ≤ a + 2 * J + 2 * (k - d) ∧
      (∑ i ∈ (ordinaryRows W)ᶜ, if i ∈ goodRows W then 0 else (acrossLineWords W i).card)
        ≤ 3 * J + 2 * (k - d) := by
  classical
  let S := (ordinaryRows W)ᶜ
  let v (i : Fin n) := (rowBlacks W i).card + 1 - (acrossLineWords W i).card
  have hv : ∑ i ∈ S, (v i + (acrossLineWords W i).card) =
      ∑ i ∈ S, ((rowBlacks W i).card + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (card_acrossLineWords_le W i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, row_word_sum, row_black_sum] at hv
  rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one] at hv
  have hs : (ordinaryRows W).card + S.card = n := by simp [S]
  have hv' : (∑ i ∈ S, v i) = blackCount W - d := by omega
  have ha : (∑ i ∈ S, if i ∈ goodRows W then 1 else 0) = (singleRows W).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
      (goodRows_subset_special W)]
    simp [card_goodRows]
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · have hh := Finset.sum_le_sum (s := S) (fun i hi => (row_defect_pointwise hi).1)
    rw [row_black_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ha, hv'] at hh
    exact hh
  · have hh := Finset.sum_le_sum (s := S) (fun i hi => (row_defect_pointwise hi).2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv'] at hh
    exact hh

/-- Global defect and exceptional-word budget for the exact interval words. -/
private theorem interval_word_defect (W : Finset (Cell n)) (d : ℕ)
    (hA : (ordinaryRows W).card + Fintype.card (AcrossWords W) = n + d)
    (hD : (ordinaryCols W).card + Fintype.card (DownWords W) = n + d) :
    let k := blackCount W
    let a := (singleRows W).card
    let b := (singleRows (transposeGrid W)).card
    let J := rowExcess W + rowExcess (transposeGrid W)
    d ≤ k ∧ 2 * k - a - b ≤ 2 * J + 4 * (k - d) ∧
      ((∑ i ∈ (ordinaryRows W)ᶜ, if i ∈ goodRows W then 0 else (acrossLineWords W i).card) +
       (∑ i ∈ (ordinaryRows (transposeGrid W))ᶜ,
        if i ∈ goodRows (transposeGrid W) then 0 else
          (acrossLineWords (transposeGrid W) i).card)) ≤ 3 * J + 4 * (k - d) := by
  have hT : (ordinaryRows (transposeGrid W)).card +
      Fintype.card (AcrossWords (transposeGrid W)) = n + d := by
    rw [← Fintype.card_congr (downWordTranspose W)]
    have hr : ordinaryRows (transposeGrid W) = ordinaryCols W := by ext i; simp
    rwa [hr]
  obtain ⟨hd, ha, hA'⟩ := row_defect_sum W d hA
  have hb := row_defect_sum (transposeGrid W) d hT
  dsimp only at hb
  rw [blackCount_transpose] at hb
  dsimp only
  exact ⟨hd, by omega, by omega⟩

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
