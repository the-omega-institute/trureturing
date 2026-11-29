/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Motzkin–Straus controls the ordered mass of a band graph by its maximum clique size. -/

import OmegaBuild.Commands
import D5.S3.Quantum.Semigroups.WuQuarticGraph

compile_only_with_mathlib

/-! # Weighted clique bound

The frozen quartic simplex minimum on the complementary graph yields the
Motzkin–Straus bound for arbitrary nonnegative real weights.
-/

namespace KLLChordalGap

open scoped BigOperators
open _root_.D5.S3.Quantum.Semigroups.WuQuarticGraph

/-- Sum over both orientations of each edge, allowing arbitrary vertex masses. -/
noncomputable def orderedAdjWeight {I : Type*} [Fintype I] (G : SimpleGraph I)
    (ν : I → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if G.Adj i j then ν i * ν j else 0

private theorem normalized_adj_weight_le {I : Type*} [Fintype I] [Nonempty I]
    (G : SimpleGraph I) (w : I → ℝ) (hw : w ∈ simplex I)
    {m : ℕ} (_hm : 0 < m) (hcl : G.cliqueNum ≤ m) :
    orderedAdjWeight G w ≤ 1 - 1 / (m : ℝ) := by
  classical
  have hpartition (i : I) : w i ^ 2 +
      (∑ j, @ite ℝ (Gᶜ.Adj i j) (Classical.propDecidable _) (w i * w j) 0) +
      (∑ j, if G.Adj i j then w i * w j else 0) =
      ∑ j, w i * w j := by
    have hdiag : w i ^ 2 = ∑ j : I, if j = i then w i * w j else 0 := by
      simp [pow_two]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      simp
    · by_cases h' : G.Adj i j <;> simp [SimpleGraph.compl_adj, h, Ne.symm h, h']
  have hidentity : objective Gᶜ 0 1 w + orderedAdjWeight G w = 1 := by
    unfold objective orderedAdjWeight
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i, ∑ j, w i * w j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact hpartition i
      _ = 1 := by simp only [← Finset.mul_sum, hw.2, mul_one]
  obtain ⟨s, _, _, _, hmin⟩ := unpenalized_minimum Gᶜ (κ := 1) zero_lt_one
  have hleast := hmin.2 ⟨w, hw, rfl⟩
  rw [SimpleGraph.indepNum_compl] at hleast
  have hcpos : 0 < (G.cliqueNum : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hrecip : (1 : ℝ) / (m : ℝ) ≤ 1 / (G.cliqueNum : ℝ) :=
    one_div_le_one_div_of_le hcpos (by exact_mod_cast hcl)
  linarith only [hleast, hidentity, hrecip]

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
  have : Nonempty I := by
    by_contra h
    have : IsEmpty I := not_nonempty_iff.mp h
    exact hS0 (by simp [S])
  let w (i : I) : ℝ := ν i / S
  have hw : w ∈ simplex I := by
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
