/- GID: D5/S3/Combinatorics/SquareTilings/TargetReduction
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop target reduction for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LayerPartition
import D5.S3.Combinatorics.SquareTilings.FourLayerEstimate

/-! Develop target reduction for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)

def squareTilingLimitProp : Prop :=
  Tendsto (fun d : ℕ => Real.log (gkwF 2 d {2}) / gkwN d - Real.log d)
    atTop (𝓝 (-(3 + Real.log 2) / 2))

theorem gkw_combined_four_layer_bound {d : ℕ}
    (holeSets : Finset (Set (GKWPoint 2 d)))
    (families : Set (Set (Set (GKWPoint 2 d))))
    (hFamily : ∀ P ∈ families, ∃ U ∈ holeSets, P ∈ gkwPartitions 2 d {2} Uᶜ) :
    (families.ncard : ℝ)^4 ≤ (holeSets.card : ℝ)^3 * gkwF 2 (d + 2) {2} := by
  have hCard : ∑ U ∈ holeSets, ((gkwPartialFamily families U).ncard : ℝ)^4 ≤
      gkwF 2 (d + 2) {2} := by
    unfold gkwF
    exact_mod_cast gkw_four_layer_card holeSets families
  calc
    _ = (∑ U ∈ holeSets, ((gkwPartialFamily families U).ncard : ℝ))^4 := by
      rw [gkw_partial_family_sum holeSets families hFamily, Nat.cast_sum]
    _ ≤ (holeSets.card : ℝ)^3 *
        ∑ U ∈ holeSets, ((gkwPartialFamily families U).ncard : ℝ)^4 :=
      gkw_fourth_power_sum_bound holeSets _
    _ ≤ _ := by gcongr

theorem gkw_square_constant_of_sparse_packings
    {families : (d : ℕ) → Set (Set (Set (GKWPoint 2 d)))}
    {holes : (d : ℕ) → Finset (Set (GKWPoint 2 d))}
    (hFamilies : ∀ᶠ d : ℕ in atTop, ∀ P ∈ families d,
      ∃ U ∈ holes d, P ∈ gkwPartitions 2 d {2} Uᶜ)
    (hPositive : ∀ᶠ d : ℕ in atTop, 0 < (families d).ncard ∧ 0 < (holes d).card)
    {lower upper : ℕ → ℝ}
    (hLower : Tendsto lower atTop (𝓝 (-(3 + Real.log 2) / 2)))
    (hLowerBound : ∀ᶠ d : ℕ in atTop,
      lower d ≤ Real.log (families d).ncard / gkwN d - Real.log d)
    (hHoles : Tendsto (fun d : ℕ => Real.log (holes d).card / gkwN d) atTop (𝓝 0))
    (hUpper : Tendsto upper atTop (𝓝 (-(3 + Real.log 2) / 2)))
    (hUpperBound : ∀ᶠ d : ℕ in atTop, Real.log (gkwF 2 d {2}) / gkwN d - Real.log d ≤ upper d) :
    squareTilingLimitProp := by
  unfold squareTilingLimitProp
  apply (tendsto_add_atTop_iff_nat 2).mp
  have hPenalty :
      Tendsto (fun d : ℕ => (3 / 4 : ℝ) * (Real.log (holes d).card / gkwN d)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hHoles (a := (3 / 4 : ℝ))
  let minorant := fun d : ℕ => lower d -
    (3 / 4) * (Real.log (holes d).card / gkwN d) - (Real.log (d + 2) - Real.log d)
  have hMinorant : Tendsto minorant atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
    simpa [minorant] using (hLower.sub hPenalty).sub gkw_tendsto_log_two_step
  refine hMinorant.squeeze' (hUpper.comp (tendsto_add_atTop_nat 2)) ?_ ?_
  · filter_upwards [hFamilies, hPositive, hLowerBound, eventually_ge_atTop (1 : ℕ)] with d hF hp hb hd
    have hScale : gkwN (d + 2) = 4 * gkwN d := by
      unfold gkwN
      rw [show d + 2 - 1 = (d - 1) + 2 by omega, pow_add]
      ring
    have hSize : 0 < gkwN d := by unfold gkwN; positivity
    have hCount := gkw_combined_four_layer_bound (holes d) (families d) hF
    have hlog := gkw_log_four_layer_bound (by exact_mod_cast hp.1) (by exact_mod_cast hp.2) hCount
    have ht := (div_le_div_iff_of_pos_right (show 0 < 4 * gkwN d by positivity)).2 hlog
    dsimp [minorant]
    rw [hScale, Nat.cast_add]
    push_cast
    rw [sub_div, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), mul_div_assoc,
      div_mul_eq_div_div_swap] at ht
    linarith
  · exact (tendsto_add_atTop_nat 2).eventually hUpperBound


theorem gkw_sparse_holes_limit (h : ℕ → ℕ)
    (hSmall : Tendsto (fun d : ℕ => (h d : ℝ) / gkwN d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => Real.log (gkwSmallHoleSets d (h d)).card / gkwN d) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro d
    have hNonempty : (gkwSmallHoleSets d (h d)).Nonempty := by
      classical
      exact ⟨∅, by simp [gkwSmallHoleSets]⟩
    have hOne : (1 : ℝ) ≤ (gkwSmallHoleSets d (h d)).card := by
      exact_mod_cast Finset.one_le_card.mpr hNonempty
    have hn : 0 ≤ gkwN d := by unfold gkwN; positivity
    exact ha.trans_le (div_nonneg (Real.log_nonneg hOne) hn)
  · intro b hb
    let θ : ℝ := min 1 (b / 8)
    have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ₁ : θ ≤ 1 := min_le_left _ _
    have hb₈ : θ ≤ b / 8 := min_le_right _ _
    have hlog : Real.log (1 + θ) ≤ θ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + θ by positivity)]
    have hTerm : Tendsto (fun d : ℕ => -Real.log θ * ((h d : ℝ) / gkwN d)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hSmall (a := -Real.log θ)
    have hSmall' := hTerm.eventually (eventually_lt_nhds (show 0 < b / 2 by positivity))
    filter_upwards [hSmall', eventually_ge_atTop (1 : ℕ)] with d hd hOne
    have hN : 0 < gkwN d := by unfold gkwN; positivity
    have hPower : ((2 ^ d : ℕ) : ℝ) = 2 * gkwN d := by
      unfold gkwN
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hOne]
    rw [gkwSmallHoleSets_card, Nat.cast_sum]
    have hEstimate := (div_le_div_iff_of_pos_right hN).2
      (gkw_sparse_subset_log_le (2 ^ d) (h d) hθ hθ₁)
    rw [hPower, sub_div, mul_assoc, mul_comm (gkwN d) (Real.log (1 + θ)),
      ← mul_assoc, mul_div_cancel_right₀ _ hN.ne'] at hEstimate
    have hEstimate' :
        Real.log (∑ j ∈ Finset.range (h d + 1), ((2 ^ d : ℕ).choose j : ℝ)) / gkwN d ≤
          2 * Real.log (1 + θ) + -Real.log θ * ((h d : ℝ) / gkwN d) := by
      convert hEstimate using 1
      ring
    linarith

end GKW
