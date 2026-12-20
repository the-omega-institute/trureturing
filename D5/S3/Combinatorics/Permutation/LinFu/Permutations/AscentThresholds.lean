/- GID: D5/S3/Combinatorics/Permutation/LinFu/Permutations/AscentThresholds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Permutations/AscentThresholds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ascent-top thresholds constrain the two factors across the minimum split. -/

import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics

/-! Ascent-top thresholds constrain the two factors across the minimum split. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu

/-- Number of letters of an alphabet at or below a global threshold. -/
def cutRank (s : Finset ℕ) (t : ℕ) : ℕ := (s.filter (· ≤ t)).card

private theorem card_below_rank {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.filter (· < x)).card + 1 = rank s x := by
  have hc : (s.filter (· < x)).card = (Finset.range (rank s x - 1)).card := by
    apply Finset.card_bij (fun y _ => rank s y - 1)
    · intro y hy
      rw [Finset.mem_filter] at hy
      have h := (rank_lt hy.1 hx).mpr hy.2
      have := (rank_bounds hy.1).1
      exact Finset.mem_range.mpr (by omega)
    · intro y hy z hz he
      simp only [Finset.mem_filter] at hy hz
      have h₁ := (rank_bounds hy.1).1
      have h₂ := (rank_bounds hz.1).1
      have hr : rank s y = rank s z := by omega
      rw [← label_rank hy.1, ← label_rank hz.1, hr]
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hr : 0 < i + 1 ∧ i + 1 ≤ s.card := by
        have := (rank_bounds hx).2
        omega
      refine ⟨label s (i + 1), Finset.mem_filter.mpr ⟨label_mem hr, ?_⟩, ?_⟩
      · apply (rank_lt (label_mem hr) hx).mp
        rw [rank_label hr]
        omega
      · rw [rank_label hr]
        omega
  rw [Finset.card_range] at hc
  have := (rank_bounds hx).1
  omega

private theorem rank_gt_cutRank_iff {s : Finset ℕ} (t : ℕ) {x : ℕ} (hx : x ∈ s) :
    cutRank s t < rank s x ↔ t < x := by
  have hc := card_below_rank hx
  constructor
  · intro hh
    by_contra! hxt
    have hs : insert x (s.filter (· < x)) ⊆ s.filter (· ≤ t) := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact Finset.mem_filter.mpr ⟨hx, hxt⟩
      · have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy'.1, hy'.2.le.trans hxt⟩
    have hne : x ∉ s.filter (· < x) := by simp
    have hle := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hne, hc] at hle
    exact (not_lt_of_ge hle) hh
  · intro hh
    have hs : s.filter (· ≤ t) ⊆ s.filter (· < x) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, hy'.2.trans_lt hh⟩
    have := Finset.card_le_card hs
    unfold cutRank
    omega

theorem label_gt_iff {s : Finset ℕ} {r : ℕ} (hr : 0 < r ∧ r ≤ s.card) (t : ℕ) :
    t < label s r ↔ cutRank s t < r := by
  rw [← rank_gt_cutRank_iff t (label_mem hr), rank_label hr]

theorem standard_mem {n x : ℕ} (w : Standard n) : x ∈ w.val ↔ 0 < x ∧ x ≤ n :=
  w.property.mem_iff.trans mem_alphabet

theorem standard_length {n : ℕ} (w : Standard n) : w.val.length = n := by
  simpa [alphabet] using w.property.length_eq

theorem ascentsAbove_restore_iff {s : Finset ℕ} (w : Standard s.card) (t : ℕ) :
    AscentsAbove t (restore s w).val ↔ AscentsAbove (cutRank s t) w.val := by
  change AscentsAbove t (w.val.map (label s)) ↔ _
  simp only [AscentsAbove, List.length_map]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  have h₁ := (standard_mem w).mp (read_mem (w := w.val) (i := i) (by omega))
  have h₂ := (standard_mem w).mp (read_mem (w := w.val) hi)
  rw [read_map _ hi, read_map _ (show i < w.val.length by omega),
    label_lt h₁ h₂, label_gt_iff h₂]

theorem read_restore_first {s : Finset ℕ} (w : Standard s.card) (hw : w.val ≠ []) :
    read (restore s w).val 0 = label s (read w.val 0) := by
  exact read_map _ (List.length_pos_iff.mpr hw)

theorem shuffleBound_restore_iff {sL sR : Finset ℕ} (L : Standard sL.card) (R : Standard sR.card)
    (hR : R.val ≠ []) :
    ShuffleBound (restore sL L).val (restore sR R).val ↔
      AscentsAbove (cutRank sL (maxLabel (restore sR R).val)) L.val := by
  have hr : (restore sR R).val ≠ [] := by
    change R.val.map (label sR) ≠ []
    simpa using hR
  rw [shuffleBound_iff_maxLabel hr, ascentsAbove_restore_iff]

theorem shuffleCut_eq_card_lt {sL sR : Finset ℕ} (R : Standard sR.card)
    (hd : Disjoint sL sR) (hR : R.val ≠ []) :
    cutRank sL (maxLabel (restore sR R).val) =
      (sL.filter (· < maxLabel (restore sR R).val)).card := by
  have hr : (restore sR R).val ≠ [] := by
    change R.val.map (label sR) ≠ []
    simpa using hR
  have hm := (onLabels_mem (restore sR R)).mp (maxLabel_mem hr)
  unfold cutRank
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hle⟩
    exact ⟨hx, lt_of_le_of_ne hle (fun he => Finset.disjoint_left.mp hd (he ▸ hx) hm)⟩
  · exact fun ⟨hx, hlt⟩ => ⟨hx, hlt.le⟩

end D5.S3.Combinatorics.Permutation.LinFu
