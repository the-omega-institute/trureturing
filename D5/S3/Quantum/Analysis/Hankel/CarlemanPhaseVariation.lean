/- GID: D5/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CarlemanPhaseVariation
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The variation of all scalar aliases over one phase period is at most one half. -/

import D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The scalar variation estimate used in phase quadrature for finite Hankel sections. -/

open Set Real Finset
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel

/-- Variation spent on ordered intervals is bounded by variation on their union. -/
private theorem sum_variation_ordered_intervals_le [LinearOrder ι] (g : ℝ → ℝ)
    (a b : ι → ℝ) (ordered : ∀ i j, i < j → b i ≤ a j) (s : Finset ι) :
    ∑ i ∈ s, eVariationOn g (Icc (a i) (b i)) ≤
      eVariationOn g (⋃ i ∈ s, Icc (a i) (b i)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hlt ih =>
    have hj : j ∉ s := fun hj => (lt_irrefl j) (hlt j hj)
    rw [Finset.sum_insert hj, add_comm]
    have hunion :
        ⋃ i ∈ insert j s, Icc (a i) (b i) =
          (⋃ i ∈ s, Icc (a i) (b i)) ∪ Icc (a j) (b j) := by
      ext x
      simp only [mem_iUnion, mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Or.inr hi, hx⟩
        · exact ⟨j, Or.inl rfl, hx⟩
    rw [hunion]
    refine (add_le_add ih (le_refl (eVariationOn g (Icc (a j) (b j))))).trans
      (eVariationOn.add_le_union g ?_)
    intro x hx y hy
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact hx.2.trans ((ordered i j (hlt i hi)).trans hy.1)

/-- Add the changes of the scalar alias modes along the given phase samples. -/
noncomputable def phasePartitionScalarVariation (ell : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' j : ℤ, ∑ k ∈ range n,
    edist (carlemanSpectrum ((t (k + 1) + 2 * π * j) / ell))
      (carlemanSpectrum ((t k + 2 * π * j) / ell))

/-- The scalar mode increments along a nondecreasing finite prefix of phase samples
with span at most one period sum to at most one half. -/
theorem carlemanSpectrum_phasePartitionVariation_le
    (ell : ℝ) (t : ℕ → ℝ) (n : ℕ) (ht : MonotoneOn t (Set.Iic n))
    (hspan : t n ≤ t 0 + 2 * π) :
    phasePartitionScalarVariation ell t n ≤ ENNReal.ofReal (1 / 2) := by
  unfold phasePartitionScalarVariation
  by_cases hzero : ell = 0
  · simp [hzero]
  have hscale : 0 < |ell| := abs_pos.mpr hzero
  have hsymm (x : ℝ) : carlemanSpectrum (x / ell) = carlemanSpectrum (x / |ell|) := by
    rcases le_or_gt 0 ell with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_neg hneg, div_neg]
      simp only [carlemanSpectrum, mul_neg, cosh_neg]
  simp_rw [hsymm]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro modes
  let a (j : ℤ) := (t 0 + 2 * π * j) / |ell|
  let b (j : ℤ) := (t n + 2 * π * j) / |ell|
  have ordered (i j : ℤ) (hij : i < j) : b i ≤ a j := by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) :=
      by exact_mod_cast (show i + 1 ≤ j by omega)
    unfold a b
    apply (div_le_div_iff_of_pos_right hscale).2
    nlinarith [mul_le_mul_of_nonneg_left hij' (show 0 ≤ 2 * π by positivity)]
  have hfinite : ∑ j ∈ modes, eVariationOn carlemanSpectrum (Icc (a j) (b j)) ≤
      ENNReal.ofReal (1 / 2) :=
    (sum_variation_ordered_intervals_le carlemanSpectrum a b ordered modes).trans
      (carlemanSpectrum_variation _).1
  refine (Finset.sum_le_sum fun j _ => ?_).trans hfinite
  let phase (k : ℕ) := (t k + 2 * π * j) / |ell|
  have hphase : MonotoneOn phase (Set.Iic n) :=
    fun _ hi _ hj hij => div_le_div_of_nonneg_right (add_le_add (ht hi hj hij) le_rfl) hscale.le
  have hphaseI (k : ℕ) (hk : k ≤ n) : phase k ∈ Icc (a j) (b j) :=
    ⟨hphase (Nat.zero_le n) hk (Nat.zero_le k), hphase hk (Set.mem_Iic.mpr le_rfl) hk⟩
  exact eVariationOn.sum_le_of_monotoneOn_Iic hphase hphaseI

end D5.S3.Quantum.Analysis.Hankel
