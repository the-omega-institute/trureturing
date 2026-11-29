/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Motzkin–Straus controls the ordered mass of a band graph by its maximum clique size. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.BandSelection
import Mathlib.Combinatorics.SimpleGraph.Clique

compile_only_with_mathlib

/-! # Weighted clique bound

Moving mass onto a clique and applying Cauchy–Schwarz gives the
Motzkin–Straus bound for arbitrary nonnegative real weights.
-/

namespace KLLChordalGap

open scoped BigOperators
open Finset

/-- Sum over both orientations of each edge, allowing arbitrary vertex masses. -/
noncomputable def orderedAdjWeight {I : Type*} [Fintype I] (G : SimpleGraph I)
    (ν : I → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if G.Adj i j then ν i * ν j else 0

private theorem normalized_adj_weight_le {I : Type*} [Fintype I]
    (G : SimpleGraph I) (w : I → ℝ) (hw : w ∈ stdSimplex ℝ I)
    {m : ℕ} (hm : 0 < m) (hcl : G.cliqueNum ≤ m) :
    orderedAdjWeight G w ≤ 1 - 1 / (m : ℝ) := by
  classical
  let F (i j : I) : ℝ := if G.Adj i j then 1 else 0
  have hsymm (i j : I) : F i j = F j i := by simp [F, G.adj_comm]
  have hdiag (i : I) : F i i = 0 := by simp [F]
  obtain ⟨v, hv, hmove, hsupport⟩ := band_objective_clique_support F 0 w hsymm hdiag hw
  have henergy (p : I → ℝ) : bandObjective F 0 p = 1 - orderedAdjWeight G p := by
    unfold bandObjective orderedAdjWeight
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, F, mul_ite, mul_one]
  rw [henergy, henergy] at hmove
  let s := positiveSupport v
  have hclique : G.IsClique (s : Set I) := by
    intro i hi j hj hij
    by_contra hn
    exact hsupport i hi j hj hij (by simp [F, hn])
  have hcard : (s.card : ℝ) ≤ m := by
    exact_mod_cast hclique.card_le_cliqueNum.trans hcl
  have hsum : ∑ i ∈ s, v i = 1 := by
    rw [← hv.2]
    exact sum_subset (subset_univ s) fun i _ hi =>
      le_antisymm (le_of_not_gt (by simpa [s, positiveSupport] using hi)) (hv.1 i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
  simp only [one_mul, hsum, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 1 / (m : ℝ) ≤ ∑ i, v i ^ 2 := by
    apply (div_le_iff₀ hmR).2
    rw [mul_comm]
    exact hcs.trans ((mul_le_mul_of_nonneg_right hcard
      (sum_nonneg fun i _ => sq_nonneg (v i))).trans
        (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => sq_nonneg (v i))
          hmR.le))
  have hpartition (i : I) : (∑ j, if G.Adj i j then v i * v j else 0) + v i ^ 2 ≤
      ∑ j, v i * v j := by
    rw [show v i ^ 2 = ∑ j : I, if j = i then v i * v j else 0 by simp [pow_two],
      ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases heq : j = i
    · subst j
      simp
    · by_cases ha : G.Adj i j <;> simp [heq, ha, mul_nonneg (hv.1 i) (hv.1 j)]
  have hupper := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => hpartition i
  rw [sum_add_distrib] at hupper
  change orderedAdjWeight G v + (∑ i, v i ^ 2) ≤ _ at hupper
  simp only [← mul_sum, hv.2, mul_one] at hupper
  linarith only [hmove, hsq, hupper]

/-- Any finite graph with clique number at most `m` has ordered adjacent
weight at most `(1 - 1/m)` times the squared total nonnegative mass. -/
theorem orderedAdjWeight_le_clique {I : Type*} [Fintype I]
    (G : SimpleGraph I) (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i)
    {m : ℕ} (hm : 0 < m) (hcl : G.cliqueNum ≤ m) :
    orderedAdjWeight G ν ≤ (1 - 1 / (m : ℝ)) * (∑ i, ν i) ^ 2 := by
  classical
  let S : ℝ := ∑ i, ν i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hν i
  by_cases hS0 : S = 0
  · have hz (i : I) : ν i = 0 := by
      refine le_antisymm ?_ (hν i)
      have h := Finset.single_le_sum (f := ν) (fun i _ => hν i)
        (Finset.mem_univ i)
      change ν i ≤ S at h
      simpa [hS0] using h
    simp [orderedAdjWeight, hz]
  let w (i : I) : ℝ := ν i / S
  have hw : w ∈ stdSimplex ℝ I := by
    refine ⟨fun i => div_nonneg (hν i) hS, ?_⟩
    change (∑ i, ν i / S) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hS0
  have hscale : orderedAdjWeight G ν = S ^ 2 * orderedAdjWeight G w := by
    unfold orderedAdjWeight
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj i j
    · simp only [ite_eq_left h, w]
      field_simp
    · simp [h]
  rw [hscale]
  change S ^ 2 * orderedAdjWeight G w ≤ (1 - 1 / (m : ℝ)) * S ^ 2
  rw [mul_comm (1 - 1 / (m : ℝ))]
  exact mul_le_mul_of_nonneg_left (normalized_adj_weight_le G w hw hm hcl) (sq_nonneg S)

#print axioms orderedAdjWeight_le_clique

end KLLChordalGap
