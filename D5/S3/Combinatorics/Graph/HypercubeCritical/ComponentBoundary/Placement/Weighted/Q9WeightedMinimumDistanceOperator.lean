/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Weighted/Q9WeightedMinimumDistanceOperator
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Weighted/Q9WeightedMinimumDistanceOperator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Independent weights with distinct squares on one axis force cellwise contact cancellation. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
import Batteries.Tactic.OpenPrivate

/-! Minimum-distance contact cancellation for arbitrary real coordinate weights. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

open scoped BigOperators Matrix
open BalancedCriticalSpectrum (Q flip flip_apply_same gamma gamma_apply)
open TwentyPointEightWord (wordGamma)
open Q9IsotropicHuang (parity weightedLinear)
open private weighted_sum weighted_selfAdjoint from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9SignedContactCells
open private wordGamma_sum gamma_wordGamma_of_not_mem wordGamma_cancel_axis
  wordGamma_pairing_eq_zero contact_product_ne_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private theorem wordGamma_smul {n : ℕ} (word : List (Fin n)) (c : ℝ) (v : Q n → ℝ) :
    wordGamma word (c • v) = c • wordGamma word v := by
  induction word with
  | nil => rfl
  | cons a word ih =>
      change gamma a (wordGamma word (c • v)) = c • gamma a (wordGamma word v)
      rw [ih, map_smul]

open Classical in
/-- The signed contact contributions for an arbitrary ridge cancel on each contact cell. -/
theorem minimum_distance_contact_cell_cancels_of_weights
    {C D : Finset (Q 9)} {b : Bool} {ridge : List (Fin 9)} {i : Fin 9}
    (w w' : Fin 9 → ℝ)
    (hagrees : ∀ k ≠ i, RidgeActiveAxis C D b ridge k → w k = w' k)
    (hdistinct : w i ^ 2 ≠ w' i ^ 2)
    (hnd : ridge.Nodup)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ridge.length + 1 ≤ hammingDist u v)
    (f g : Q 9 → ℝ)
    (hf : ∀ z, f z ≠ 0 ↔ z ∈ C ∧ parity z = b)
    (hg : ∀ z, g z ≠ 0 ↔ z ∈ D ∧ parity z = !(wordParity ridge b))
    (hAf : ∀ z ∉ C, weightedLinear w f z = 0)
    (hAg : ∀ z ∉ D, weightedLinear w' g z = 0)
    (p : Q 9) :
    (∑ z, if SameContactCell C D b ridge i p z then
      f z * wordGamma ridge (gamma i g) z else 0) = 0 := by
  classical
  let Frozen (k : Fin 9) : Prop := ¬ (RidgeActiveAxis C D b ridge k ∧ k ≠ i)
  let Matches (p z : Q 9) : Prop := SameContactCell C D b ridge i p z
  let proj (p : Q 9) (u : Q 9 → ℝ) : Q 9 → ℝ :=
    fun z => if Matches p z then u z else 0
  let B (p : Q 9) (k : Fin 9) : ℝ := proj p f ⬝ᵥ wordGamma ridge (gamma k g)
  have f_support : ∀ z ∉ C, f z = 0 := by
    intro z hz
    by_contra hn
    exact hz ((hf z).mp hn).1
  have g_support : ∀ z ∉ D, g z = 0 := by
    intro z hz
    by_contra hn
    exact hz ((hg z).mp hn).1
  have proj_support (p : Q 9) (u : Q 9 → ℝ) (hu : ∀ z ∉ C, u z = 0) :
      ∀ z ∉ C, proj p u z = 0 := by
    intro z hz
    simp [proj, hu z hz]
  have proj_dot (p : Q 9) (u v : Q 9 → ℝ) : u ⬝ᵥ proj p v = proj p u ⬝ᵥ v := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Matches p z <;> simp [proj, hz]
  have flip_matches (p z : Q 9) (k : Fin 9) :
      Matches (flip p k) z ↔ Matches p (flip z k) := by
    have bit (l : Fin 9) : z l = flip p k l ↔ flip z k l = p l := by
      by_cases hlk : l = k
      · subst l
        cases hp : p k <;> cases hz : z k <;> simp [flip_apply_same, hp, hz]
      · simp [BalancedCriticalSpectrum.flip, hlk]
    change (∀ l, Frozen l → z l = flip p k l) ↔
      (∀ l, Frozen l → flip z k l = p l)
    exact ⟨fun h l hl => (bit l).mp (h l hl), fun h l hl => (bit l).mpr (h l hl)⟩
  have flip_proj (p : Q 9) (k : Fin 9) (u : Q 9 → ℝ) :
      gamma k (proj p u) = proj (flip p k) (gamma k u) := by
    funext z
    by_cases hz : Matches (flip p k) z
    · simp only [gamma_apply, proj, ite_eq_left hz, ite_eq_left ((flip_matches p z k).mp hz)]
    · have hn : ¬ Matches p (flip z k) := fun h => hz ((flip_matches p z k).mpr h)
      simp only [gamma_apply, proj, ite_eq_right hz, ite_eq_right hn, mul_zero]
  have same_proj (p : Q 9) {k : Fin 9} (hk : RidgeActiveAxis C D b ridge k ∧ k ≠ i) :
      proj (flip p k) = proj p := by
    funext u z
    have bit (l : Fin 9) (hl : Frozen l) : flip p k l = p l := by
      have hlk : l ≠ k := fun he => hl (he.symm ▸ hk)
      simp [BalancedCriticalSpectrum.flip, hlk]
    have hm : Matches (flip p k) z ↔ Matches p z := by
      change (∀ l, Frozen l → z l = flip p k l) ↔ (∀ l, Frozen l → z l = p l)
      exact ⟨fun h l hl => (h l hl).trans (bit l hl),
        fun h l hl => (h l hl).trans (bit l hl).symm⟩
    simp [proj, hm]
  have contact_sum (p : Q 9) (k : Fin 9) :
      B p k = ∑ z, if Matches p z then f z * wordGamma ridge (gamma k g) z else 0 := by
    unfold B dotProduct
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Matches p z <;> simp [proj, hz]
  have ridge_short : ∀ u ∈ C, ∀ v ∈ D, ridge.length < hammingDist u v :=
    fun u hu v hv => Nat.lt_of_succ_le (hsep u hu v hv)
  have repeated (p : Q 9) (k : Fin 9) (hk : k ∈ ridge) :
      B p k = 0 ∧ proj p f ⬝ᵥ gamma k (wordGamma ridge g) = 0 := by
    obtain ⟨short, hlen, l, r, hleft, hright⟩ := wordGamma_cancel_axis k ridge hnd hk g
    have hs : ∀ u ∈ C, ∀ v ∈ D, short.length < hammingDist u v := by
      intro u hu v hv
      have h := ridge_short u hu v hv
      omega
    have h := wordGamma_pairing_eq_zero short (proj_support p f f_support) g_support hs
    constructor
    · change proj p f ⬝ᵥ wordGamma ridge (gamma k g) = 0
      rw [hright, dotProduct_smul, h, smul_zero]
    · rw [hleft, dotProduct_smul, h, smul_zero]
  have inactive (p : Q 9) (k : Fin 9) (hk : ¬ RidgeActiveAxis C D b ridge k) :
      B p k = 0 := by
    by_cases hkr : k ∈ ridge
    · exact (repeated p k hkr).1
    · rw [contact_sum]
      apply Finset.sum_eq_zero
      intro z _
      have hz : f z * wordGamma ridge (gamma k g) z = 0 := by
        by_contra hn
        exact hk ⟨z, (contact_product_ne_zero f g hf hg hkr z).mp hn⟩
      simp only [hz, ite_self]
  have right_sum (p : Q 9) : (∑ k, w' k * B p k) = 0 := by
    have h := wordGamma_pairing_eq_zero ridge (proj_support p f f_support) hAg ridge_short
    simpa only [weighted_sum, wordGamma_sum, wordGamma_smul, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, B] using h
  have move_flip (p : Q 9) (k : Fin 9) :
      f ⬝ᵥ gamma k (proj p (wordGamma ridge g)) =
        (-1 : ℝ) ^ ridge.length * B (flip p k) k := by
    rw [flip_proj, proj_dot]
    by_cases hk : k ∈ ridge
    · obtain ⟨hr, hl⟩ := repeated (flip p k) k hk
      rw [hl, hr, mul_zero]
    · simp only [gamma_wordGamma_of_not_mem k ridge hk, dotProduct_smul, smul_eq_mul, B]
  have weighted_sum_zero (p : Q 9) : (∑ k, w k * B (flip p k) k) = 0 := by
    have h := wordGamma_pairing_eq_zero ridge (proj_support p (weightedLinear w f) hAf)
      g_support ridge_short
    rw [← proj_dot p, weighted_selfAdjoint] at h
    simp only [weighted_sum, dotProduct_sum, dotProduct_smul, smul_eq_mul, move_flip] at h
    have hfactor :
        (∑ k, w k * ((-1 : ℝ) ^ ridge.length * B (flip p k) k)) =
          (-1 : ℝ) ^ ridge.length * ∑ k, w k * B (flip p k) k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
  have relation (p : Q 9) : w' i * B p i = w i * B (flip p i) i := by
    have h₁ := right_sum p
    have h₂ := weighted_sum_zero p
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h₁ h₂
    have hrest : (∑ k ∈ Finset.univ.erase i, w k * B (flip p k) k) =
        ∑ k ∈ Finset.univ.erase i, w' k * B p k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hki := Finset.ne_of_mem_erase hk
      by_cases ha : RidgeActiveAxis C D b ridge k
      · have heq : B (flip p k) k = B p k := by
          simp only [B, same_proj p ⟨ha, hki⟩]
        rw [heq, hagrees k hki ha]
      · rw [inactive (flip p k) k ha, inactive p k ha, mul_zero, mul_zero]
    rw [hrest] at h₂
    exact add_left_cancel (h₁.trans h₂.symm)
  have hB : B p i = 0 := by
    have h₁ := relation p
    have h₂ := relation (flip p i)
    rw [BalancedCriticalSpectrum.flip_flip] at h₂
    have hsq : w' i ^ 2 * B p i = w i ^ 2 * B p i := calc
      _ = w' i * (w' i * B p i) := by ring
      _ = w' i * (w i * B (flip p i) i) := by rw [h₁]
      _ = w i * (w' i * B (flip p i) i) := by ring
      _ = w i * (w i * B p i) := by rw [h₂]
      _ = _ := by ring
    have hzero : (w i ^ 2 - w' i ^ 2) * B p i = 0 := by
      rw [sub_mul, hsq, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hdistinct)
  exact (contact_sum p i).symm.trans hB

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
