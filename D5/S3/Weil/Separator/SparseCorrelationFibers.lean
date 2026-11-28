/- GID: D5/S3/Weil/Separator/SparseCorrelationFibers
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/SparseCorrelationFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Realize all lattice correlations on the same five source profiles. -/

import D5.S3.Weil.Separator.SparsePrimeLocalization
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Common source profiles for the dyadic correlations of a five-cell test. -/

namespace D5.S3.Weil.Separator.SparseCorrelationFibers

open MeasureTheory Set
open D5.S3.Weil.TestFunctions
open D5.S3.Weil.Separator.SparsePrimeLocalization
open scoped ComplexConjugate BigOperators

noncomputable section

private def center (i : Fin 5) : ℝ := ((i.val : ℝ) - 2) * Real.log 2

private theorem cells_disjoint (ε : ℝ) (hε : 2 * ε < Real.log 2) :
    Pairwise (Disjoint on (fun i : Fin 5 => Icc (center i - ε) (center i + ε))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hi with ⟨hi₁, hi₂⟩
  rcases hj with ⟨hj₁, hj₂⟩
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcast : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (by omega : i.val + 1 ≤ j.val)
    have hm := mul_le_mul_of_nonneg_right hcast hlog.le
    dsimp [center] at *
    linarith
  · have hcast : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (by omega : j.val + 1 ≤ i.val)
    have hm := mul_le_mul_of_nonneg_right hcast hlog.le
    dsimp [center] at *
    linarith

private theorem integral_cell_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G : ℝ → E) (c ε : ℝ) :
    (∫ x in Icc (c - ε) (c + ε), G x) =
      ∫ t in Icc (-ε) ε, G (t + c) := by
  rw [← integral_indicator measurableSet_Icc,
    ← integral_add_right_eq_self ((Icc (c - ε) (c + ε)).indicator G) c,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  have hm : t + c ∈ Icc (c - ε) (c + ε) ↔ t ∈ Icc (-ε) ε := by
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  by_cases ht : t ∈ Icc (-ε) ε
  · rw [indicator_of_mem (hm.mpr ht), indicator_of_mem ht]
  · rw [indicator_of_notMem (fun h => ht (hm.mp h)), indicator_of_notMem ht]

private theorem integral_five_cells {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G : ℝ → E)
    (hG : Continuous G) (hGi : Integrable G) (ε : ℝ)
    (hε : 2 * ε < Real.log 2)
    (hz : ∀ x, x ∉ fiveClusterSupport ε → G x = 0) :
    (∫ x, G x) = ∫ t in Icc (-ε) ε, ∑ i : Fin 5, G (t + center i) := by
  calc
    (∫ x, G x) = ∫ x in fiveClusterSupport ε, G x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∑ i : Fin 5, ∫ x in Icc (center i - ε) (center i + ε), G x := by
      exact integral_iUnion_fintype (fun _ => measurableSet_Icc)
        (cells_disjoint ε hε) (fun _ => hGi.integrableOn)
    _ = ∑ i : Fin 5, ∫ t in Icc (-ε) ε, G (t + center i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_cell_translate G (center i) ε
    _ = _ := by
      symm
      apply integral_finsetSum
      intro i _
      exact (hG.comp (continuous_id.add continuous_const)).integrableOn_Icc

private theorem lattice_match (ε t : ℝ) (hε : 2 * ε < Real.log 2)
    (ht : t ∈ Icc (-ε) ε) (i j : Fin 5) (k : ℤ)
    (hy : t + center i - (k : ℝ) * Real.log 2 ∈
      Icc (center j - ε) (center j + ε)) :
    (i.val : ℤ) - j.val = k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (((i.val : ℤ) - j.val - k : ℤ) : ℝ) =
      (i.val : ℝ) - j.val - k := by norm_cast
  have hzero : (i.val : ℤ) - j.val - k = 0 := by
    rcases lt_trichotomy ((i.val : ℤ) - j.val - k) 0 with hlt | heq | hgt
    · have hcast : (((i.val : ℤ) - j.val - k : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast (by omega : (i.val : ℤ) - j.val - k ≤ -1)
      rw [hc] at hcast
      have hm := mul_le_mul_of_nonneg_right hcast hlog.le
      dsimp [center] at hy
      linarith [ht.1, ht.2, hy.1, hy.2]
    · exact heq
    · have hcast : (1 : ℝ) ≤ (((i.val : ℤ) - j.val - k : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (i.val : ℤ) - j.val - k)
      rw [hc] at hcast
      have hm := mul_le_mul_of_nonneg_right hcast hlog.le
      dsimp [center] at hy
      linarith [ht.1, ht.2, hy.1, hy.2]
  omega

private theorem lattice_value (f : WeilTestFunction) (ε : ℝ)
    (hε : 2 * ε < Real.log 2)
    (hs : tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε)
    (t : ℝ) (ht : t ∈ Icc (-ε) ε) (i : Fin 5) (k : ℤ) :
    f (t + center i - (k : ℝ) * Real.log 2) =
      ∑ j : Fin 5, if (i.val : ℤ) - j.val = k then f (t + center j) else 0 := by
  classical
  by_cases hex : ∃ j : Fin 5, (i.val : ℤ) - j.val = k
  · obtain ⟨j, hj⟩ := hex
    rw [Finset.sum_eq_single j]
    · rw [if_pos hj]
      congr 1
      have hc : (i.val : ℝ) - j.val = k := by exact_mod_cast hj
      dsimp [center]
      rw [← hc]
      ring
    · intro b _ hbj
      rw [if_neg]
      intro hb
      apply hbj
      apply Fin.ext
      omega
    · simp
  · have hz : f (t + center i - (k : ℝ) * Real.log 2) = 0 := by
      by_contra hn
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hs (subset_tsupport _ hn))
      exact hex ⟨j, lattice_match ε t hε ht i j k hj⟩
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun hj => hex ⟨j, hj⟩)

/-- Every integer lattice correlation is the integral of pairs from the same five profiles. -/
theorem correlation_eq_five_fiber_pairs (f : WeilTestFunction) (ε : ℝ)
    (hε : 2 * ε < Real.log 2)
    (hs : tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε) (k : ℤ) :
    convolutionSquare f ((k : ℝ) * Real.log 2) =
      ∫ t in Icc (-ε) ε, ∑ i : Fin 5, ∑ j : Fin 5,
        if (i.val : ℤ) - j.val = k then
          f (t + ((i.val : ℝ) - 2) * Real.log 2) *
            conj (f (t + ((j.val : ℝ) - 2) * Real.log 2)) else 0 := by
  classical
  rw [convolutionSquare_apply]
  let G : ℝ → ℂ := fun x => f x * conj (f (x - (k : ℝ) * Real.log 2))
  have hf : Continuous (f : ℝ → ℂ) := f.continuous
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hi : Integrable G := hG.integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hz : ∀ x, x ∉ fiveClusterSupport ε → G x = 0 := by
    intro x hx
    have hf : f x = 0 := by
      by_contra hn
      exact hx (hs (subset_tsupport _ hn))
    simp [G, hf]
  change (∫ x, G x) = _
  rw [integral_five_cells G hG hi ε hε hz]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [G]
  rw [lattice_value f ε hε hs t ht i k, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (i.val : ℤ) - j.val = k <;> simp [hj, center]

#print axioms correlation_eq_five_fiber_pairs

end
end D5.S3.Weil.Separator.SparseCorrelationFibers
