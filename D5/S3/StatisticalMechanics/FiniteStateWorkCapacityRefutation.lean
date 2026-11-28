/- GID: D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: The physical path sum of a finite fixed-energy cascade has a strict work bound. -/

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Finite path sums for Merhav's segment-first cascade, arXiv:2611.33984v1,
Section 3 and Appendix D. Energies and extracted work are in units of kT. -/

namespace D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

open scoped BigOperators Matrix

noncomputable section

variable {B R X : Type*}

/-- Restrict the source block and sum over the outgoing block. -/
def blockRestriction [Fintype B] (K : Matrix (B × R) (B × R) ℝ) (b : B) :
    Matrix R R ℝ :=
  fun u v => ∑ c : B, K (b, u) (c, v)

/-- Each other source block excludes the corresponding diagonal entry from the column sum. -/
theorem blockRestriction_colSum_le [Fintype B] [Fintype R] [DecidableEq B]
    [DecidableEq R] {K : Matrix (B × R) (B × R) ℝ}
    (hK : K ∈ Matrix.colStochastic ℝ (B × R)) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hdiag : ∀ z, δ ≤ K z z) (b : B) (v : R) :
    (∑ u : R, ∑ c : B, K (b, u) (c, v)) ≤
      (Fintype.card B : ℝ) - ((Fintype.card B : ℝ) - 1) * δ := by
  have ⟨hnonneg, hsum⟩ := Matrix.mem_colStochastic_iff_sum.mp hK
  let f (c a : B) := ∑ u : R, K (a, u) (c, v)
  have htotal (c : B) : (∑ a : B, f c a) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact hsum (c, v)
  have hsplit (c : B) : (∑ a ∈ Finset.univ.erase b, f c a) + f c b = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ b)).trans (htotal c)
  have hnonneg' (c a : B) : 0 ≤ f c a := Finset.sum_nonneg fun u _ => hnonneg _ _
  have hb : f b b ≤ 1 := by
    have h := Finset.sum_nonneg (s := Finset.univ.erase b) (fun a _ => hnonneg' b a)
    linarith [hsplit b]
  have hother (c : B) (hc : c ∈ Finset.univ.erase b) : f c b ≤ 1 - δ := by
    have hstay : K (c, v) (c, v) ≤ f c c :=
      Finset.single_le_sum (fun u _ => hnonneg (c, u) (c, v)) (Finset.mem_univ v)
    have homitted : f c c ≤ ∑ a ∈ Finset.univ.erase b, f c a :=
      Finset.single_le_sum (fun a _ => hnonneg' c a) hc
    linarith [hsplit c, hdiag (c, v)]
  have hcard : ((Finset.univ.erase b).card : ℝ) = (Fintype.card B : ℝ) - 1 := by
    have h := Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ b)
    rw [Finset.card_univ] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  rw [Finset.sum_comm]
  change (∑ c : B, f c b) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  calc
    _ ≤ (∑ _c ∈ Finset.univ.erase b, (1 - δ)) + 1 :=
      add_le_add (Finset.sum_le_sum hother) hb
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring

end

end D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
