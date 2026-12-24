/- GID: D5/S3/Analytic/Asymptotics/SpectralAffineContrast
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralAffineContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine readouts admit a sharp three-time survival-loss separation. -/

import D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Three-time contrast with an unknown affine readout

A fixed affine readout offset cancels in a three-time contrast. On a suitable
short phase window, a finite closed-system survival loss and an exponential
survival loss have opposite contrast signs, independently of the decay rate.
The affine three-point distance has a sharp lower bound when the gain of the
closed readout admits a corresponding two-frequency loss.
-/

open Set
open scoped BigOperators

namespace SpectralAffineContrast

private theorem exponential_loss_ratio (a s t : ℝ) (ha : 0 < a)
    (hs : 0 < s) (hst : s < t) :
    0 < 1 - Real.exp (-a*t) ∧
      (s/t)*(1 - Real.exp (-a*t)) ≤ 1 - Real.exp (-a*s) := by
  have ht : 0 < t := hs.trans hst
  let r := s/t
  have hr0 : 0 ≤ r := div_nonneg hs.le ht.le
  have hr1 : r ≤ 1 := (div_le_one ht).2 hst.le
  have hrt : r*t=s := div_mul_cancel₀ _ ht.ne'
  have hpos : 0 < 1 - Real.exp (-a*t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) ht))
  have hconv := convexOn_exp.2 (show (-a*t) ∈ (univ : Set ℝ) by simp)
    (show (0 : ℝ) ∈ (univ : Set ℝ) by simp)
    hr0 (sub_nonneg.mpr hr1) (show r + (1-r) = 1 by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.exp_zero] at hconv
  have harg : r * (-a*t) + (1-r)*0 = -a*s := by
    calc
      _ = -a*(r*t) := by ring
      _ = _ := by rw [hrt]
  rw [harg] at hconv
  exact ⟨hpos, by linarith⟩

/-- A three-time contrast separates every finite band-limited survival loss
from positive-rate exponential loss, with independent affine readouts.
The exact lower bound on the three-sample uniform error is attained when
the closed readout gain permits a two-edge spectrum realizing the late loss. -/
theorem spectral_affine_contrast {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv : ∀ i, |v i| ≤ 1)
    (s t a bC bM gainC gainM : ℝ)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ Real.pi / 2) (ha : 0 < a)
    (hshape : (1 - Real.cos (2*s))/(1 - Real.cos (2*t)) < s/t)
    (hgC : 0 ≤ gainC) (hgM : 0 < gainM) :
    let D := fun x : ℝ => 1 - Real.cos (2*x)
    let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
      (∑ i, w i * Real.sin (x*v i))^2)
    let A := fun x : ℝ => 1 - Real.exp (-a*x)
    let c := D s / D t
    let r := s/t
    let fC := fun x : ℝ => bC + gainC * L x
    let fM := fun x : ℝ => bM + gainM * A x
    let contrast := fun (f : ℝ → ℝ) (ρ : ℝ) =>
      f s - ρ * f t - (1-ρ) * f 0
    let G := gainM * (A s - c * A t)
    (0 < gainM * (r-c) * A t ∧ gainM * (r-c) * A t ≤ G) ∧
    (∀ ρ, c ≤ ρ → ρ < r → contrast fC ρ ≤ 0 ∧
      gainM * (r-ρ) * A t ≤ contrast fM ρ ∧ 0 < contrast fM ρ) ∧
    (∀ ε : ℝ, |fM 0-fC 0| ≤ ε → |fM s-fC s| ≤ ε →
      |fM t-fC t| ≤ ε → G ≤ 2*ε) ∧
    (0 < gainC → gainM * A t ≤ gainC * D t / 2 →
      ∃ wEdge vEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧
        (∑ i, wEdge i = 1) ∧ (∀ i, |vEdge i| ≤ 1) ∧
        let bEdge := bM + G/2
        let fEdge := fun x : ℝ => bEdge + gainC *
          (1 - ((∑ i, wEdge i * Real.cos (x*vEdge i))^2 +
            (∑ i, wEdge i * Real.sin (x*vEdge i))^2))
        fM 0-fEdge 0 = -(G/2) ∧ fM s-fEdge s = G/2 ∧
        fM t-fEdge t = -(G/2) ∧
        (0 ≤ bEdge → bEdge + gainC ≤ 1 →
          ∀ x, 0 ≤ fEdge x ∧ fEdge x ≤ 1)) := by
  let D := fun x : ℝ => 1 - Real.cos (2*x)
  let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
    (∑ i, w i * Real.sin (x*v i))^2)
  let A := fun x : ℝ => 1 - Real.exp (-a*x)
  let c := D s / D t
  let r := s/t
  let fC := fun x : ℝ => bC + gainC * L x
  let fM := fun x : ℝ => bM + gainM * A x
  let contrast := fun (f : ℝ → ℝ) (ρ : ℝ) =>
    f s - ρ * f t - (1-ρ) * f 0
  let G := gainM * (A s - c * A t)
  have ht0 := hs.trans hst
  have hDt : 0 < D t := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ (0 : ℝ) by norm_num)
      (show 2*t ≤ Real.pi by linarith) (show 0 < 2*t by linarith)
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  have hDnonneg (x : ℝ) : 0 ≤ D x := sub_nonneg.mpr (Real.cos_le_one _)
  have hc0 : 0 ≤ c := div_nonneg (hDnonneg s) hDt.le
  have hcD : c * D t = D s := div_mul_cancel₀ _ hDt.ne'
  have hr1 : r < 1 := (div_lt_one ht0).2 hst
  have hcr : c < r := hshape
  have hc1 : c ≤ 1 := (hcr.trans hr1).le
  have hL0 : L 0 = 0 := by simp [L, hw1]
  have hA0 : A 0 = 0 := by simp [A]
  obtain ⟨_, hcap, horder, hedge, _⟩ :=
    SpectralProbabilityMinimax.spectral_probability_minimax w v hw hw1 hv
  have hLt : 0 ≤ L t := (hcap t ht0.le ht).1
  have hratio : L s ≤ c * L t := by
    have h := horder s t hs hst.le ht
    change L s * D t ≤ L t * D s at h
    change L s ≤ (D s / D t) * L t
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hDt).2 (by rw [mul_comm (D s) (L t)]; exact h)
  obtain ⟨hAt, hAratio⟩ := exponential_loss_ratio a s t ha hs hst
  change 0 < A t at hAt
  change r * A t ≤ A s at hAratio
  have hCeq (ρ : ℝ) : contrast fC ρ = gainC * (L s - ρ * L t) := by
    dsimp only [contrast,fC]
    rw [hL0]
    ring
  have hMeq (ρ : ℝ) : contrast fM ρ = gainM * (A s - ρ * A t) := by
    dsimp only [contrast,fM]
    rw [hA0]
    ring
  have hGbound : gainM * (r-c) * A t ≤ G := by
    calc
      _ = gainM * (r * A t - c * A t) := by ring
      _ ≤ G := mul_le_mul_of_nonneg_left (sub_le_sub_right hAratio _) hgM.le
  have hGpos : 0 < gainM * (r-c) * A t :=
    mul_pos (mul_pos hgM (sub_pos.mpr hcr)) hAt
  have hsign (ρ : ℝ) (hρ0 : c ≤ ρ) (hρ1 : ρ < r) :
      contrast fC ρ ≤ 0 ∧ gainM * (r-ρ) * A t ≤ contrast fM ρ ∧
        0 < contrast fM ρ := by
    have hCL : L s ≤ ρ * L t :=
      hratio.trans (mul_le_mul_of_nonneg_right hρ0 hLt)
    have hMbound : gainM * (r-ρ) * A t ≤ contrast fM ρ := by
      rw [hMeq]
      calc
        _ = gainM * (r * A t - ρ * A t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hAratio _) hgM.le
    refine ⟨?_,hMbound,?_⟩
    · rw [hCeq]
      exact mul_nonpos_of_nonneg_of_nonpos hgC (sub_nonpos.mpr hCL)
    · exact (mul_pos (mul_pos hgM (sub_pos.mpr hρ1)) hAt).trans_le hMbound
  refine ⟨⟨hGpos,hGbound⟩,hsign,?_,?_⟩
  · intro ε h0 hS hT
    have hclosed := (hsign c le_rfl hcr).1
    have hmarkov : contrast fM c = G := hMeq c
    have hgap : G ≤ contrast fM c - contrast fC c := by linarith
    have hSErr := (abs_le.mp hS).2
    have hTErr := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 hc0
    have h0Err := mul_le_mul_of_nonneg_left (abs_le.mp h0).1 (sub_nonneg.mpr hc1)
    have hupper : contrast fM c - contrast fC c ≤ 2*ε := by
      dsimp only [contrast]
      linarith
    exact hgap.trans hupper
  · intro hgCpos hcapacity
    let k := gainM * A t / (gainC * D t)
    have hden : 0 < gainC * D t := mul_pos hgCpos hDt
    have hk0 : 0 ≤ k := div_nonneg (mul_nonneg hgM.le hAt.le) hden.le
    have hk1 : k ≤ 1/2 := (div_le_iff₀ hden).2 (by linarith)
    have hkt : k * (gainC * D t) = gainM * A t := div_mul_cancel₀ _ hden.ne'
    have hscaleT : gainC * k * D t = gainM * A t := by
      calc
        _ = k * (gainC * D t) := by ring
        _ = _ := hkt
    have hscaleS : gainC * k * D s = gainM * c * A t := by
      calc
        _ = gainC * k * (c * D t) := by rw [hcD]
        _ = c * (gainC * k * D t) := by ring
        _ = _ := by rw [hscaleT]; ring
    obtain ⟨wEdge,vEdge,hwE,hwE1,hvE,hE⟩ := hedge k hk0 hk1
    let bEdge := bM + G/2
    let Ledge := fun x : ℝ => 1 - ((∑ i, wEdge i * Real.cos (x*vEdge i))^2 +
      (∑ i, wEdge i * Real.sin (x*vEdge i))^2)
    let fEdge := fun x : ℝ => bEdge + gainC * Ledge x
    have hEdge (x : ℝ) : Ledge x = k * D x := hE x
    have hD0 : D 0 = 0 := by simp [D]
    refine ⟨wEdge,vEdge,hwE,hwE1,hvE,?_,?_,?_,?_⟩
    · change fM 0 - fEdge 0 = -(G/2)
      dsimp only [fM,fEdge]
      rw [hA0,hEdge,hD0]
      dsimp only [bEdge]
      ring
    · change fM s - fEdge s = G/2
      dsimp only [fM,fEdge]
      rw [hEdge,← mul_assoc,hscaleS]
      dsimp only [bEdge,G]
      ring
    · change fM t - fEdge t = -(G/2)
      dsimp only [fM,fEdge]
      rw [hEdge,← mul_assoc,hscaleT]
      dsimp only [bEdge]
      ring
    · intro hb0 hb1 x
      change 0 ≤ bEdge at hb0
      change bEdge + gainC ≤ 1 at hb1
      change 0 ≤ fEdge x ∧ fEdge x ≤ 1
      have hDx : D x ≤ 2 := by
        dsimp only [D]
        linarith [Real.neg_one_le_cos (2*x)]
      have hx0 : 0 ≤ Ledge x := by rw [hEdge]; exact mul_nonneg hk0 (hDnonneg x)
      have hx1 : Ledge x ≤ 1 := by
        rw [hEdge]
        exact (mul_le_mul_of_nonneg_left hDx hk0).trans (by linarith)
      exact ⟨add_nonneg hb0 (mul_nonneg hgC hx0), by
        dsimp only [fEdge]
        linarith [mul_le_of_le_one_right hgC hx1]⟩

end SpectralAffineContrast
