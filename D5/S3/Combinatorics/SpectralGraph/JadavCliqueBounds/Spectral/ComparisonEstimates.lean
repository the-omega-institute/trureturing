/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEstimates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEstimates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quantitative energy and eigenvalue estimates from normalized moments. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.NormalizedSpectra

/-! Quantitative energy and eigenvalue estimates from normalized moments. -/

open Matrix
namespace Jadav42427
noncomputable section
variable {n : ℕ}

def energyError (N a m2 m4 : ℝ) : ℝ :=
  2 * |a| * Real.sqrt m2 + 3 * a^2 + 2 * Real.sqrt (m4 / N)

theorem energy_scale_normalized (x : Fin (n + 1) → ℝ) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    energy (fun i => scale p (n+1) * x i) / ((n+1 : ℕ) : ℝ)^2 =
      p * (1-p) * (energy x / ((n+1 : ℕ) : ℝ)) := by
  rw [energy_scale _ _ (scale_pos hp hp' (Nat.succ_ne_zero n)).le, scale_sq hp.le hp'.le]
  field_simp

theorem posSq_scale_normalized (x p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    posSq (scale p (n+1) * x) / ((n+1 : ℕ) : ℝ)^2 =
      p * (1-p) * (posSq x / ((n+1 : ℕ) : ℝ)) := by
  rw [posSq_mul_nonneg _ _ (scale_pos hp hp' (Nat.succ_ne_zero n)).le, scale_sq hp.le hp'.le]
  field_simp

theorem adj_energy_error (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let N : ℝ := ((n+1 : ℕ) : ℝ)
    let s := scale p (n+1)
    let e := energyError N (-p/s) (tAdj G p 2) (tAdj G p 4)
    |(adjacencyEnergy G - posSq (adjEigs G 0)) / N^2 -
      p*(1-p)*spectralPositive (centeredAdj G p) (centeredAdj_hermitian G p) s| ≤ p*(1-p)*e := by
  intro N s e
  have hs := scale_pos hp hp' (Nat.succ_ne_zero n)
  have hσ : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  let x := fun i => sortedEig (centeredAdj_hermitian G p) i / s
  let a := -p/s
  have h : adjBulkEigs G p = fun i => s * (x i + a) := by
    funext i
    unfold adjBulkEigs x a
    have hs' : s ≠ 0 := hs.ne'
    rw [← add_div, mul_div_cancel₀ _ hs']
    ring
  have hm k : tAdj G p k = moment x k / N :=
    scaledMoment_eq _ (centeredAdj_hermitian G p) _ hs.le _
  obtain ⟨hlo, hhi⟩ := graphAdj_energy G p hp.le
  have hlo' := div_le_div_of_nonneg_right hlo (sq_nonneg N)
  have hhi' := div_le_div_of_nonneg_right hhi (sq_nonneg N)
  rw [sub_div, h, energy_scale_normalized _ _ hp hp',
    posSq_scale_normalized _ _ hp hp'] at hlo'
  rw [sub_div, h, sub_div, energy_scale_normalized _ _ hp hp',
    posSq_scale_normalized _ _ hp hp'] at hhi'
  obtain ⟨hd, hend⟩ := normalized_shift_and_endpoint x a 0
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hσ
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hσ
  have h3 := mul_le_mul_of_nonneg_left hend hσ
  have h4 : 0 ≤ p*(1-p)*(posSq (x (Fin.last n) + a) / N) :=
    mul_nonneg hσ (div_nonneg (posSq_nonneg _) (Nat.cast_nonneg _))
  have h5 : 0 ≤ p*(1-p)*(2 * Real.sqrt (moment x 4 / N / N) + 2 * a^2) :=
    mul_nonneg hσ (by positivity)
  have hsp : spectralPositive (centeredAdj G p) (centeredAdj_hermitian G p) s = energy x / N := rfl
  rw [hsp]
  dsimp only [e]
  rw [hm 2, hm 4]
  change |(adjacencyEnergy G - posSq (adjEigs G 0)) / N^2 -
      p*(1-p)*(energy x / N)| ≤ p*(1-p)*energyError N a (moment x 2/N) (moment x 4/N)
  unfold energyError
  rw [abs_le, sub_div]
  rw [sub_div] at hlo'
  dsimp only [N] at *
  constructor <;> nlinarith only [hlo', hhi', h1, h2, h3, h4, h5]

theorem lap_energy_error (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let N : ℝ := ((n+1 : ℕ) : ℝ)
    let s := scale p (n+1)
    let a := tLap G p 1 - p/s
    let e := energyError N a (tLap G p 2) (tLap G p 4)
    |(laplacianEnergy G - (avgDegree G)^2) / N^2 -
      p*(1-p)*spectralNegative (centeredLap G p) (centeredLap_hermitian G p) s| ≤ p*(1-p)*e := by
  intro N s a e
  have hs := scale_pos hp hp' (Nat.succ_ne_zero n)
  have hσ : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  let x := fun i => -(sortedEig (centeredLap_hermitian G p) i / s)
  have h : lapShiftEigs G p = fun i => s * (x i + a) := by
    funext i
    have hs' : s ≠ 0 := hs.ne'
    have hshift : a = (avgDegree G - N * p) / s :=
      (lap_shift_eq G p (Nat.succ_ne_zero n) hs.ne').symm
    unfold lapShiftEigs x
    rw [hshift, ← neg_div, ← add_div, mul_div_cancel₀ _ hs']
    change avgDegree G - (sortedEig (centeredLap_hermitian G p) i + N * p) = _
    ring
  have hm₂ : tLap G p 2 = moment x 2 / N := by
    rw [tLap, scaledMoment_eq _ (centeredLap_hermitian G p) _ hs.le]
    simp only [x, moment, neg_sq, s, N]
  have hm₄ : tLap G p 4 = moment x 4 / N := by
    rw [tLap, scaledMoment_eq _ (centeredLap_hermitian G p) _ hs.le]
    simp only [x, moment, Even.neg_pow (by decide : Even (4 : ℕ)), s, N]
  obtain ⟨hlo, hhi⟩ := graphLap_energy G p hp.le
  have hlo' := div_le_div_of_nonneg_right hlo (sq_nonneg N)
  have hhi' := div_le_div_of_nonneg_right hhi (sq_nonneg N)
  rw [sub_div, h, energy_scale_normalized _ _ hp hp',
    posSq_scale_normalized _ _ hp hp'] at hlo'
  rw [sub_div, h, sub_div, energy_scale_normalized _ _ hp hp',
    posSq_scale_normalized _ _ hp hp'] at hhi'
  obtain ⟨hd, hend⟩ := normalized_shift_and_endpoint x a (Fin.last n)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hσ
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hσ
  have h3 := mul_le_mul_of_nonneg_left hend hσ
  have h4 : 0 ≤ p*(1-p)*(posSq (x 0 + a) / N) :=
    mul_nonneg hσ (div_nonneg (posSq_nonneg _) (Nat.cast_nonneg _))
  have h5 : 0 ≤ p*(1-p)*(2 * Real.sqrt (moment x 4 / N / N) + 2 * a^2) :=
    mul_nonneg hσ (by positivity)
  have hsp : spectralNegative (centeredLap G p) (centeredLap_hermitian G p) s = energy x / N := rfl
  rw [hsp]
  dsimp only [e]
  rw [hm₂, hm₄]
  unfold energyError
  rw [abs_le, sub_div]
  rw [sub_div] at hlo'
  dsimp only [N] at *
  constructor <;> nlinarith only [hlo', hhi', h1, h2, h3, h4, h5]

theorem normalized_top_bound (G : SimpleGraph (Fin (n + 1))) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1) :
    let N : ℝ := ((n+1 : ℕ) : ℝ)
    |adjEigs G 0 / N - (1 - N⁻¹) * p| ≤
      Real.sqrt (p * (1-p)) * Real.sqrt (Real.sqrt (tAdj G p 4 / N)) := by
  intro N
  have hN : 0 < N := by positivity
  have hs := scale_pos hp hp' (Nat.succ_ne_zero n)
  have h4 : 0 ≤ tAdj G p 4 := by
    rw [tAdj, scaledMoment_eq _ (centeredAdj_hermitian G p) _ hs.le]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hN.le
  have H := adjacency_top_error G p hp.le
  have hr : Real.sqrt (Real.sqrt (((centeredAdj G p)^4).trace.re)) / N =
      Real.sqrt (p*(1-p)) * Real.sqrt (Real.sqrt (tAdj G p 4 / N)) := by
    have sqN := Real.sq_sqrt hN.le
    rw [scaledMoment_fourth_raw _ _ hs.ne' (Nat.succ_ne_zero n)]
    change Real.sqrt (Real.sqrt (scale p (n+1)^4 * N * tAdj G p 4)) / N = _
    rw [show scale p (n+1)^4 * N * tAdj G p 4 =
        (Real.sqrt (p*(1-p)) * N)^4 * (tAdj G p 4 / N) by
        unfold scale
        rw [mul_pow, mul_pow, show (Real.sqrt N)^4 = N^2 by nlinarith [congrArg (·^2) sqN]]
        field_simp [hN.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt (Real.sqrt ((Real.sqrt (p*(1-p)) * N)^4)) =
        Real.sqrt (p*(1-p)) * N by
        rw [show ∀ x : ℝ, x^4 = (x^2)^2 by intro x; ring, Real.sqrt_sq (by positivity),
          Real.sqrt_sq (by positivity)]]
    field_simp
  have hlin : adjEigs G 0 / N - (1 - N⁻¹)*p = (adjEigs G 0 - (n : ℝ)*p) / N := by
    have : (n : ℝ) = N - 1 := by push_cast [N]; ring
    rw [this]
    field_simp [hN.ne']
  rw [hlin, abs_div, abs_of_nonneg hN.le, ← hr]
  exact div_le_div_of_nonneg_right H hN.le
end

end Jadav42427
