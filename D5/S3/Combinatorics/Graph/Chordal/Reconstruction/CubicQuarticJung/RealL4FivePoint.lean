/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/RealL4FivePoint
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp five-site real quartic Jung bound and its twenty-coordinate witness. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper

/-! # The exact five-point real quartic Jung constant -/

namespace SimpleGraph.CubicQuarticJung

open LpHullGap (CoordinateSpace)
open QuarticJung (quarticDistance quarticDistance_eq_norm_pow real_l4_five_upper_of_pairwise)
open scoped BigOperators SimpleGraph.QuarticJung

/-- Every five-point list in a finite real coordinate space has fourth-power
radius at most two elevenths of its fourth-power diameter. -/
theorem real_l4_five_point_upper {d : ℕ} (X : Fin 5 → CoordinateSpace 4 d) :
    ∃ z : CoordinateSpace 4 d, ∀ i,
      ‖X i - z‖ ^ 4 ≤ (2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X := by
  let raw : Fin 5 → Fin d → ℝ := fun i t => X i t
  let cost (x y : CoordinateSpace 4 d) : ℝ := ‖x - y‖ ^ 4
  obtain ⟨z, hz⟩ := real_l4_five_upper_of_pairwise raw (D := finiteDiameter cost X)
    (fun i j => by
      rw [show quarticDistance (raw i) (raw j) = cost (X i) (X j) from
        quarticDistance_eq_norm_pow (X i) (X j)]
      exact pair_le_finiteDiameter cost X i j)
  refine ⟨WithLp.toLp _ z, fun i => ?_⟩
  rw [← quarticDistance_eq_norm_pow]
  exact hz i

private theorem quartic_tangent (x z : ℝ) :
    x ^ 4 - 4 * x ^ 3 * z ≤ (x - z) ^ 4 := by
  have h : 0 ≤ z ^ 2 * ((z - 2 * x) ^ 2 + 2 * x ^ 2) := by positivity
  nlinarith only [h]

/-- The twenty ordered-pair coordinates attain the five-site quartic bound
against every ambient center. -/
theorem real_l4_five_point_attainment :
    ∃ X : Fin 5 → CoordinateSpace 4 20,
      (∀ i, ‖X i‖ ^ 4 = 8) ∧
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 44) ∧
      (∀ t : Fin 20, (∑ i, (X i t) ^ 3) = 0) ∧
      ∀ z : CoordinateSpace 4 20,
        (2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X ≤
          finiteRadius (fun x y => ‖x - y‖ ^ 4) X z := by
  letI : Fact (1 ≤ ENNReal.ofReal ((4 : ℕ) : ℝ)) := ⟨by norm_num⟩
  let X : Fin 5 → CoordinateSpace 4 20 := orderedPairWitness 4 5
  have hrows (i : Fin 5) : ‖X i‖ ^ 4 = 8 := by
    have h := orderedPairWitness_norm_pow (p := 4) (by decide) i
    norm_num [X] at h ⊢
    exact h
  have hpairs (i j : Fin 5) (hij : i ≠ j) : ‖X i - X j‖ ^ 4 = 44 := by
    have h := orderedPairWitness_pair_pow (p := 4) (by decide) hij
    norm_num [X] at h ⊢
    exact h
  have hbalance (t : Fin 20) : (∑ i, (X i t) ^ 3) = 0 := by
    have h := orderedPairWitness_sum_apply 4 5 t (fun a => a ^ 3) (by norm_num)
    norm_num [X] at h ⊢
    exact h
  let cost (x y : CoordinateSpace 4 20) : ℝ := ‖x - y‖ ^ 4
  have hdiam : finiteDiameter cost X = 44 :=
    finiteDiameter_eq_of_equidistant (by decide) (by norm_num)
      (fun x => by simp [cost]) hpairs
  refine ⟨X, hrows, hpairs, hbalance, fun z => ?_⟩
  change (2 / 11 : ℝ) * finiteDiameter cost X ≤ finiteRadius cost X z
  rw [hdiam, show (2 / 11 : ℝ) * 44 = 8 by norm_num]
  have hraw (i : Fin 5) (z' : CoordinateSpace 4 20) :
      cost (X i) z' = ∑ t, (X i t - z' t) ^ 4 := by
    simp only [cost, ← quarticDistance_eq_norm_pow, quarticDistance]
  have hsite (i : Fin 5) :
      8 - ∑ t : Fin 20, 4 * (X i t) ^ 3 * z t ≤ cost (X i) z := by
    have hrow : (∑ t : Fin 20, (X i t) ^ 4) = 8 := by
      simpa only [PiLp.zero_apply, sub_zero] using (hraw i 0).symm.trans (by
        simpa only [cost, sub_zero] using hrows i)
    rw [hraw, ← hrow, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t _ => quartic_tangent _ _
  have hsum : (40 : ℝ) ≤ ∑ i : Fin 5, cost (X i) z := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsite i
    have hswap : (∑ i : Fin 5, ∑ t : Fin 20, 4 * (X i t) ^ 3 * z t) =
        ∑ t : Fin 20, ∑ i : Fin 5, 4 * (X i t) ^ 3 * z t := Finset.sum_comm
    rw [Finset.sum_sub_distrib, hswap] at h
    have hzero (t : Fin 20) : (∑ i, 4 * (X i t) ^ 3 * z t) = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hbalance]
      ring
    norm_num [hzero] at h
    exact h
  have hbound := Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) => site_le_finiteRadius cost X z i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    at hbound
  linarith only [hsum, hbound]

end SimpleGraph.CubicQuarticJung
