/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.Tuple.Sort]
   utility: none
   digest: Sorted natural weights suffice for the finite odd-radius cutoff test. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff
import Mathlib.Data.Fin.Tuple.Sort

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick CompactGroupedFillTick IntervalGroupedScore IntervalRowFiber
open IntervalThresholdObstruction MembershipParityFill ParityScoreRounding
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.FourAxisOddRadiusOnset
open GroupedRounding.RealAxisScores GroupedRounding.MinimalCoverCutoff

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff

set_option autoImplicit false

private abbrev Row (k : ℕ) := Finset (Fin k)
private abbrev Cover (k : ℕ) := Finset (Row k)

private abbrev relabel {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k) : Cover k :=
  e.finsetCongr.finsetCongr M

private theorem mask_relabel {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k) (i : Fin k) :
    mask (relabel e M) (e i) = relabel e (mask M i) := by
  unfold mask relabel
  rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, filter_map]
  congr 1
  ext S
  simp [Function.comp_def]

private theorem groups_relabel {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k) :
    groups (relabel e M) = (groups M).map e.finsetCongr.finsetCongr.toEmbedding := by
  ext W
  rw [groups, mem_image, mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨mask M j, mem_image_of_mem _ (mem_univ j), (mask_relabel e M j).symm⟩
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hV
    exact ⟨e i, mem_univ _, mask_relabel e M i⟩

private theorem axes_relabel {k : ℕ} (e : Equiv.Perm (Fin k)) (M W : Cover k) :
    axesAt (relabel e M) (relabel e W) = (axesAt M W).map e.toEmbedding := by
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [show e j ∈ (axesAt M W).map e.toEmbedding ↔ j ∈ axesAt M W from
    mem_map' e.toEmbedding]
  simp only [axesAt, mem_filter, mem_univ, true_and, mask_relabel]
  exact e.finsetCongr.finsetCongr.injective.eq_iff

private noncomputable abbrev rowEquiv {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k) :
    ↥M ≃ ↥(relabel e M) :=
  Finset.equivMap e.finsetCongr.toEmbedding M

private noncomputable def groupEquiv {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k) :
    ↥(groups M) ≃ ↥(groups (relabel e M)) :=
  e.finsetCongr.finsetCongr.subtypeEquiv (by
    intro W
    rw [groups_relabel]
    exact (mem_map' e.finsetCongr.finsetCongr.toEmbedding).symm)

private theorem member_relabel {k m : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k)
    (rows : Fin (m + 1) → ↥M) (j : Fin (m + 1)) (g : ↥(groups M)) :
    groupMember (rowEquiv e M ∘ rows) j (groupEquiv e M g) = groupMember rows j g := by
  unfold groupMember
  change decide (e.finsetCongr (rows j).val ∈ relabel e g.val) =
    decide ((rows j).val ∈ g.val)
  exact Bool.decide_congr (mem_map' e.finsetCongr.toEmbedding)

private theorem grid_relabel {k m : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (r : ℕ) :
    groupedBest (relabel e M) r (rowEquiv e M ∘ rows) = groupedBest M r rows := by
  apply option_eq_of_achieves
  intro z
  rw [groupedBest_correct _ _ _ ((rowEquiv e M).surjective.comp complete),
    groupedBest_correct _ _ _ complete]
  have bound (y : Cover k → ℤ) :
      (∀ W ∈ groups (relabel e M), low (relabel e M) r W ≤ y W ∧
        y W ≤ high (relabel e M) r W ∧ (y W - low (relabel e M) r W) % 2 = 0) ↔
      (∀ W ∈ groups M, low M r W ≤ y (relabel e W) ∧
        y (relabel e W) ≤ high M r W ∧ (y (relabel e W) - low M r W) % 2 = 0) := by
    rw [groups_relabel]
    simp only [forall_mem_map, Equiv.toEmbedding_apply, low, high, axes_relabel, card_map]
  have score (y : Cover k → ℤ) :
      (∀ S ∈ relabel e M, z ≤ ∑ W ∈ groups (relabel e M), (if S ∈ W then 1 else -1) * y W) ↔
      (∀ S ∈ M, z ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y (relabel e W)) := by
    change (∀ S ∈ M.map e.finsetCongr.toEmbedding, _) ↔ _
    simp only [groups_relabel, forall_mem_map, sum_map, Equiv.toEmbedding_apply]
    simp only [show ∀ S W, e.finsetCongr S ∈ relabel e W ↔ S ∈ W from
      fun _ _ => mem_map' e.finsetCongr.toEmbedding]
  simp only [bound, score]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y ∘ e.finsetCongr.finsetCongr, h⟩
  · rintro ⟨y, box, scores⟩
    refine ⟨y ∘ e.finsetCongr.finsetCongr.symm, ?_, ?_⟩
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using box
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using scores

private theorem real_relabel {k m : ℕ} (e : Equiv.Perm (Fin k)) (M : Cover k)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (r : ℕ) :
    realScores (relabel e M) r (rowEquiv e M ∘ rows) = realScores M r rows := by
  ext z
  rw [real_score_iff_axis_labels _ _ _ ((rowEquiv e M).surjective.comp complete),
    real_score_iff_axis_labels _ _ _ complete]
  have score (x : Fin k → ℝ) (S : Row k) :
      signedAxisScore (e.finsetCongr S) x = signedAxisScore S (x ∘ e) := by
    unfold signedAxisScore
    rw [← Equiv.sum_comp e]
    simp
  change (∃ x : Fin k → ℝ, _ ∧ ∀ S ∈ M.map e.finsetCongr.toEmbedding,
    z ≤ signedAxisScore S x) ↔ _
  simp only [forall_mem_map, Equiv.toEmbedding_apply, score]
  constructor
  · rintro ⟨x, box, scores⟩
    exact ⟨x ∘ e, fun i => box (e i), scores⟩
  · rintro ⟨x, box, scores⟩
    exact ⟨x ∘ e.symm, fun i => box (e.symm i), by simpa [Function.comp_def] using scores⟩

private theorem winning_relabel {k : ℕ} (e : Equiv.Perm (Fin k)) (w : Fin k → ℕ)
    (q : ℕ) (S : Row k) :
    winning (w ∘ e.symm) q (e.finsetCongr S) ↔ winning w q S := by
  simp [winning, Finset.sum_map]

/-- The exact finite cutoff test can be restricted to antichains represented
by decreasing natural weights. Axis relabeling preserves the listed order. -/
theorem cutoff_window_sorted_weights (k cut : ℕ) :
    PhysicalCutoff k cut ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)) (w : Fin k → ℕ) (q : ℕ),
      IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
      Antitone w →
      (∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) →
      m + 1 = M.card → M.card ≤ 4 * k - 2 → Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r) := by
  rw [cutoff_window_minimal_rows]
  constructor
  · intro test M m rows exception w q anti _ represents len size bij regular varies
    exact test M m rows exception anti ⟨w, q, represents⟩ len size bij regular varies
  · intro test M m rows exception anti threshold len size bij regular varies r lower upper odd
    obtain ⟨w, q, represents⟩ := threshold
    let sort := (Fin.revPerm : Equiv.Perm (Fin k)).trans (Tuple.sort w)
    let e := sort.symm
    have sorted : Antitone (w ∘ e.symm) := (Tuple.monotone_sort w).comp_antitone Fin.rev_anti
    have anti' : IsAntichain (· ⊆ ·) (↑(relabel e M) : Set (Row k)) := by
      intro A hA B hB different included
      obtain ⟨S, hS, rfl⟩ := mem_map.mp hA
      obtain ⟨T, hT, rfl⟩ := mem_map.mp hB
      exact anti hS hT (fun h => different (congrArg _ h)) (map_subset_map.mp included)
    have represents' (S : Row k) : (∃ U ∈ relabel e M, U ⊆ S) ↔ winning (w ∘ e.symm) q S := by
      obtain ⟨T, rfl⟩ := e.finsetCongr.surjective S
      rw [winning_relabel, ← represents]
      constructor
      · rintro ⟨U, hU, sub⟩
        obtain ⟨V, hv, rfl⟩ := mem_map.mp hU
        exact ⟨V, hv, map_subset_map.mp sub⟩
      · rintro ⟨U, hU, sub⟩
        exact ⟨e.finsetCongr U, mem_map_of_mem _ hU, map_subset_map.mpr sub⟩
    have count : (relabel e M).card = M.card := card_map _
    have regular' (g) (hg : g ≠ groupEquiv e M exception) :
        (changes (groupMember (rowEquiv e M ∘ rows)) g).card ≤ 2 := by
      obtain ⟨g, rfl⟩ := (groupEquiv e M).surjective g
      simpa only [changes, member_relabel] using regular g (fun h => hg (congrArg _ h))
    have varies' : ∃ i, groupMember (rowEquiv e M ∘ rows) i (groupEquiv e M exception) ≠
        groupMember (rowEquiv e M ∘ rows) 0 (groupEquiv e M exception) := by
      simpa only [member_relabel] using varies
    have same (t : ℕ) :
        floorGap (relabel e M) (rowEquiv e M ∘ rows) t = floorGap M rows t := by
      simp only [floorGap, real_relabel e M rows bij.surjective, grid_relabel e M rows bij.surjective]
    have compared := test (relabel e M) m (rowEquiv e M ∘ rows) (groupEquiv e M exception)
      (w ∘ e.symm) q anti' sorted represents' (count.symm ▸ len) (count.symm ▸ size)
      ((rowEquiv e M).bijective.comp bij) regular' varies' r lower upper odd
    rwa [same, same] at compared

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
