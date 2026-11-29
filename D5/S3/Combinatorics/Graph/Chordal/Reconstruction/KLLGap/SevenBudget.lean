/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenBudget
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The radial and angular estimates share one near-extremality budget in dimension seven. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeMoments

/-! # The common trace deficit in dimension seven -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- The spherical loss controls the radial, angular and harmonic losses together. -/
theorem seven_loss_budget {I : Type*} [Fintype I]
    (u : I → Fin 7 → ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ 7)
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hnear : kllBound 7 - 1 / (4800 : ℝ)^2 ≤
      ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) :
    let S := (∑ i, ν i)^2
    let Q := ∑ i, ∑ j, ν i * ν j * kllQ 7 |dot (u i) (u j)|
    let H := ∑ i, ∑ j, ν i * ν j * H4 7 (dot (u i) (u j))
    699 / 100 ≤ S ∧ 0 ≤ Q ∧ 0 ≤ H ∧
      (2 / 11 : ℝ) * (7 - S) + Q + (27 / 32 : ℝ) * H ≤ 1 / 4800^2 := by
  dsimp only
  let S := (∑ i, ν i)^2
  let Q := ∑ i, ∑ j, ν i * ν j * kllQ 7 |dot (u i) (u j)|
  let H := ∑ i, ∑ j, ν i * ν j * H4 7 (dot (u i) (u j))
  have hH : 0 ≤ H := harmonic_nonneg u ν hu
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hν i) (hν j))
      (kllQ_nonneg 7 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j)))
  have hB := mul_nonneg (kllB_pos (by decide : 2 ≤ 7)).le (sub_nonneg.mpr h2)
  have h := spherical_slack_with_harmonic u ν
  have ha : kllA 7 = 2 / 11 := by norm_num [kllA, kllC, kllS]
  have hc : kllC 7 = 27 / 32 := by norm_num [kllC, kllS]
  rw [ha, hc] at h
  change (2 / 11 : ℝ) * (7 - S) + _ + Q + (27 / 32 : ℝ) * H = _ at h
  refine ⟨?_, hQ, hH, ?_⟩ <;> linarith only [h, hQ, hH, hB, hnear]

/-- A shared bound on the radial and angular losses leaves at least half of the
budget unavailable to one of the two losses. -/
theorem seven_split_loss {S Q : ℝ} (hS : S ≤ 7) (hQ : 0 ≤ Q)
    (h : (2/11 : ℝ) * (7 - S) + Q ≤ 1 / 4800^2) :
    ∃ a b : ℝ, (a = 3/4 ∧ b = 1 ∨ a = 1 ∧ b = 3/4) ∧
      (2/11 : ℝ) * (7-S) ≤ a^2 / 4800^2 ∧ Q ≤ b^2 / 4800^2 := by
  by_cases hr : (2/11 : ℝ) * (7 - S) ≤ 1 / (2 * 4800^2)
  · refine ⟨3/4, 1, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;> nlinarith only [hS, hQ, h, hr]
  · refine ⟨1, 3/4, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩ <;> nlinarith only [hS, hQ, h, hr]

private theorem radial_inflation_scalar {γ a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hγ : 0 ≤ γ) (h : (γ-1)^2 ≤ (99 / 100000000 : ℝ) * a^2 * γ) :
    γ ≤ 1 + a / 1000 := by
  by_cases he : a = 0
  · subst a
    nlinarith only [h, sq_nonneg (γ-1)]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm he)
  by_contra! hh
  have hA : (γ - 1)^2 - (a/1000)^2 =
      (γ - 1 - a/1000) * (γ - 1 + a/1000) := by ring
  have h₀ : 0 < γ-1-a/1000 := by linarith
  have h₁ : (99 / 100000000 : ℝ) * a^2 ≤ γ-1+a/1000 := by
    have hs := mul_le_mul_of_nonneg_right ha' ha
    nlinarith only [ha, hs, h₀]
  have hp := mul_le_mul_of_nonneg_left h₁ h₀.le
  have hs : 0 < a^2 := sq_pos_of_pos hap
  have h₂ : (99 / 100 : ℝ) * (1 + a/1000) < 1 := by linarith
  have hz := mul_lt_mul_of_pos_right h₂ hs
  nlinarith only [h, hA, hp, hz]

/-- Radial normalization gives a cluster curl cap. The estimate applies to
every cluster of the indicated minimum directional mass. -/
theorem seven_radial_inflation {I : Type*} [Fintype I] (μ r : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i ≤ 1)
    (hr : ∀ i, 0 ≤ r i) (hr₂ : ∑ i, μ i * (r i)^2 = 7)
    {a σ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hσ : 0 < σ) (hσ' : 699/100 ≤ σ^2)
    (hs : ∑ i, μ i * r i = σ) (hσ₀ : σ^2 ≤ 7)
    (hloss : (2/11 : ℝ) * (7 - σ^2) ≤ a^2 / 4800^2)
    (J : Finset I) (hW : (71 / 2000 : ℝ) ≤ (∑ i ∈ J, μ i * r i / σ)) :
    Real.sqrt 7 * (∑ i ∈ J, μ i) ≤
      (1 + a / 1000) * (σ * (∑ i ∈ J, μ i * r i / σ)) := by
  let c : ℝ := Real.sqrt 7
  let W : ℝ := ∑ i ∈ J, μ i * r i / σ
  let m : ℝ := ∑ i ∈ J, μ i
  let γ : ℝ := c * m / (σ * W)
  have hm : 0 ≤ m := sum_nonneg fun i _ => hμ i
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc₂ : c^2 = 7 := Real.sq_sqrt (by norm_num)
  have hW' : 0 < W := by change 71/2000 ≤ W at hW; linarith
  have hγ : 0 ≤ γ := div_nonneg (mul_nonneg hc.le hm) (mul_nonneg hσ.le hW'.le)
  have hcs : c ≤ (1001 / 1000 : ℝ) * σ := by
    apply (sq_le_sq₀ hc.le (by positivity)).mp
    nlinarith only [hc₂, hσ']
  have h2c : 2 * c ≤ (1001/1000 : ℝ) * (c + σ) := by linarith only [hcs, hσ]
  have hdefect : 0 ≤ 7 - σ^2 := sub_nonneg.mpr hσ₀
  have hvar := radial_variance_bound μ r hμ₁ hr₂ hc₂
  rw [hs] at hvar
  have hvar' : (∑ i, μ i * (1 - r i / c)^2) ≤ (185 / 1000000 : ℝ)^2 * a^2 := by
    have hpoint (i : I) : μ i * (1-r i/c)^2 = μ i * (r i-c)^2 / 7 := by
      field_simp [hc.ne']
      rw [hc₂]
      ring
    simp only [hpoint, ← sum_div]
    have hb := mul_le_mul_of_nonneg_right h2c hdefect
    have hprod : (2 * c * (7 - σ^2)) =
        (2 * 7 - 2*c*σ) * (c + σ) := by
      linear_combination (2 * σ) * hc₂
    rw [hprod] at hb
    have hfrac : 2 * 7 - 2 * c * σ ≤ (1001/1000 : ℝ)*(7-σ^2) := by
      apply le_of_mul_le_mul_right _ (show 0 < c + σ by positivity)
      linear_combination hb
    linarith only [hvar, hfrac, hloss, sq_nonneg a]
  let b (i : I) := Real.sqrt (μ i)
  have he (i : I) : b i * (b i * (1 - r i/c)) = μ i * (1 - r i/c) := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hμ i)]
  have hsq := sum_mul_sq_le_sq_mul_sq J b (fun i => b i * (1-r i/c))
  simp only [he, mul_pow] at hsq
  simp_rw [show ∀ i, b i ^ 2 = μ i from fun i => Real.sq_sqrt (hμ i)] at hsq
  have hsub : (∑ i ∈ J, μ i * (1-r i/c)) = m - σ * W / c := by
    have hterm (i : I) : μ i * (1-r i/c) = μ i - σ * (μ i * r i / σ)/c := by
      field_simp [hσ.ne']
    simp only [hterm, sum_sub_distrib, ← sum_div, ← mul_sum, m, W]
  have hsmall : (∑ i ∈ J, μ i * (1-r i/c)^2) ≤ (185 / 1000000 : ℝ)^2 * a^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => mul_nonneg (hμ i) (sq_nonneg _))).trans hvar'
  have hineq := hsq.trans (mul_le_mul_of_nonneg_left hsmall hm)
  rw [hsub] at hineq
  change _ ≤ m * _ at hineq
  have hpos : 0 < σ * W := mul_pos hσ hW'
  have hgamma_def : γ * (σ * W) = c * m := by
    exact (div_mul_cancel₀ _ hpos.ne')
  have hratio : c / (σ * W) ≤ (1001/1000 : ℝ)/(71/2000) := by
    apply (div_le_div_iff₀ hpos (by norm_num)).mpr
    change 71/2000 ≤ W at hW
    calc
      c * (71/2000 : ℝ) ≤ ((1001/1000 : ℝ)*σ) * (71/2000) :=
        mul_le_mul_of_nonneg_right hcs (by norm_num)
      _ ≤ _ := by
        have he' := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ (1001/1000)*σ)
        nlinarith only [he']
  have hm' : ((c / (σ * W))^2) * m = (c / (σ * W)) * γ := by
    dsimp [γ]
    ring
  have he' : (γ - 1)^2 = ((c / (σ * W))^2) * (m - σ * W / c)^2 := by
    dsimp [γ]
    field_simp [hc.ne', hpos.ne']
  have hγsq : (γ - 1)^2 ≤ (99 / 100000000 : ℝ) * a^2 * γ := by
    rw [he']
    apply (mul_le_mul_of_nonneg_left hineq (sq_nonneg _)).trans
    rw [← mul_assoc, hm']
    have hcoef : (c/(σ*W)) * (185/1000000 : ℝ)^2 ≤ 99/100000000 :=
      (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)).trans (by norm_num)
    have hbound := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg a) hγ)
    nlinarith only [hbound]
  have hγ' := radial_inflation_scalar ha ha' hγ hγsq
  exact (div_le_iff₀ hpos).mp hγ'

/-- The explicit seven-dimensional margin after the radial and angular transfer. -/
theorem seven_transfer_arithmetic {a b : ℝ}
    (hab : a = 3/4 ∧ b = 1 ∨ a = 1 ∧ b = 3/4) :
    0 < 1 - (7/4 : ℝ) * (17/20000 * b) ∧
    ((5/2 : ℝ) * (1 - 1/300)) *
      (1 + (7/4 : ℝ) * (12/25000 * b + 1/10900)) *
      ((1 + a / 1000) / (1 - (7/4 : ℝ) * (17/20000 * b))) ≤
        5/2 - 1 / (4800 : ℝ)^2 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

end KLLChordalGap
