/- GID: D5/S3/Weil/ZeroData/CenteredLi/Approximation
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Approximation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual centered canonical Li differences have exact squared-multiplicity tail energy. -/

import D5.S3.Weil.ZeroData.CenteredLi.ActualDecomposition
import D5.S3.Weil.ZeroData.CenteredLi.Packet
import D5.S3.Weil.ZeroData.CenteredLi.Remainder
import D5.S3.Weil.ZeroData.CenteredLi.Smooth
import D5.S3.Weil.ZeroData.CenteredLi.Centering
import D5.S3.Weil.ZeroData.CenteredLi.Energy
import D5.S3.Weil.ZeroData.CenteredLi.SpectrumEnergy
import D5.S3.Weil.ZeroData.ZetaSpectrumLocalCount
import Mathlib.Tactic

noncomputable section

open Filter
open scoped Topology
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.ZetaSpectrumLocalCount
open D5.S3.Analytic.Oscillation.OrdinateCounting

namespace D5.S3.Weil.ZeroData.CenteredLi

private lemma meanNorm_neg (f : ℕ → ℝ) (N : ℕ) :
    meanNorm (fun n => -f n) N = meanNorm f N := by
  have he : sample (fun n => -f n) N = -sample f N := by ext n; rfl
  simp only [meanNorm, he, norm_neg]

theorem actual_centered_packet_approximation (hRH : RiemannHypothesis) :
    PacketApproximation centered (packet (zetaSpectrum hRH)) := by
  let S := zetaSpectrum hRH
  obtain ⟨C, hC, hpacket⟩ :=
    PacketBounds.packet_difference_meanSquare_le_tail S (zetaSpectrum_localCount hRH)
  obtain ⟨H, hH, hdecomp⟩ := actual_centered_decomposition hRH
  obtain ⟨D, hD, herror⟩ := actual_error_eventually_power_bound hRH
  have hrem := tendsto_remainder_meanNorm_sqrt_of_power S hD herror
  have hhead := tendsto_smoothHead_meanNorm_sqrt
  have hdrift := drift_meanNorm_tendsto_zero
  have hcut : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  have htail : Tendsto (fun K => C * PacketBounds.binEnergyTail K)
      atTop (𝓝 0) := by
    simpa using PacketBounds.binEnergyTail_tendsto_zero.const_mul C
  have hevent : ∀ᶠ K : ℕ in atTop,
      C * PacketBounds.binEnergyTail K < (ε / 4) ^ 2 :=
    htail.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K, hK, hsmall⟩ := ((eventually_ge_atTop 16).and hevent).exists
  refine ⟨max (K : ℝ) H, ?_⟩
  intro T hT
  have hKT : (K : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hTrem : ∀ᶠ N : ℕ in atTop,
      meanNorm (remainder S (Real.sqrt (N : ℝ))) N < ε / 4 :=
    hrem.eventually (gt_mem_nhds hquarter)
  have hThead : ∀ᶠ N : ℕ in atTop,
      meanNorm (smoothHead (Real.sqrt (N : ℝ))) N < ε / 4 :=
    hhead.eventually (gt_mem_nhds hquarter)
  have hTdrift : ∀ᶠ N : ℕ in atTop, meanNorm drift N < ε / 4 :=
    hdrift.eventually (gt_mem_nhds hquarter)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hcut.eventually_ge_atTop (max T H), hTrem, hThead, hTdrift] with
      N hN hNU hRN hHN hDN
  let U := Real.sqrt (N : ℝ)
  have hTU : T ≤ U := (le_max_left _ _).trans hNU
  have hHU : H ≤ U := (le_max_right _ _).trans hNU
  have hUN : U ^ 2 ≤ (N : ℝ) := by
    dsimp [U]
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hb := hpacket K N T U hK hN hKT hTU hUN
  have hpn : meanNorm (fun n => packet S U n - packet S T n) N < ε / 4 := by
    rw [← meanNorm_sq] at hb
    nlinarith only [meanNorm_nonneg (fun n => packet S U n - packet S T n) N,
      hb, hsmall, hquarter]
  have heq : (fun n => centered n - packet S T n) =
      (fun n => ((packet S U n - packet S T n) + (-smoothHead U n)) +
        remainder S U n + drift n) := by
    funext n
    have hd := hdecomp U hHU n
    change centered n = packet S U n - smoothHead U n + remainder S U n + drift n at hd
    linarith
  have h1 := meanNorm_add_le
    (fun n => ((packet S U n - packet S T n) + (-smoothHead U n)) + remainder S U n)
    drift N
  have h2 := meanNorm_add_le
    (fun n => (packet S U n - packet S T n) + (-smoothHead U n))
    (remainder S U) N
  have h3 := meanNorm_add_le
    (fun n => packet S U n - packet S T n) (fun n => -smoothHead U n) N
  rw [meanNorm_neg] at h3
  change meanNorm (fun n => centered n - packet S T n) N < ε
  rw [heq]
  change meanNorm (remainder S U) N < ε / 4 at hRN
  change meanNorm (smoothHead U) N < ε / 4 at hHN
  linarith

theorem actual_centered_li_tail_meanSquare (hRH : RiemannHypothesis) (T : ℝ) :
    Tendsto (fun N : ℕ => meanSquare
      (fun n => centered n - packet (zetaSpectrum hRH) T n) N)
      atTop (𝓝 (tailEnergy (zetaSpectrum hRH) T)) := by
  let S := zetaSpectrum hRH
  have hsum : Summable (energyTerm S) := by
    simpa only [energyTerm, PacketBounds.spectrumDiagonal] using
      PacketBounds.spectrumDiagonal_summable S (zetaSpectrum_localCount hRH)
  have hfinite (V : ℝ) (hTV : T ≤ V) := finite_packet_difference_meanNorm_tendsto S hTV
  have hL : Tendsto (fun V => Real.sqrt (bandEnergy S T V)) atTop
      (𝓝 (Real.sqrt (tailEnergy S T))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (bandEnergy_tendsto_tailEnergy S hsum T)
  have h := packet_square_energy_squeeze centered (packet S) T
    (fun V => Real.sqrt (bandEnergy S T V)) (Real.sqrt (tailEnergy S T))
    (actual_centered_packet_approximation hRH) hfinite hL
  simpa only [Real.sq_sqrt (tailEnergy_nonneg S T)] using h

theorem actual_centered_li_meanSquare (hRH : RiemannHypothesis) :
    Tendsto (meanSquare centered) atTop
      (𝓝 (∑' j : (zetaSpectrum hRH).index, energyTerm (zetaSpectrum hRH) j)) := by
  have h := actual_centered_li_tail_meanSquare hRH 0
  have hcut : (zetaSpectrum hRH).cut 0 = ∅ := by
    classical
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro j hj
    have hj' : (zetaSpectrum hRH).gamma j ≤ 0 := by simpa [Spectrum.cut] using hj
    exact (not_le_of_gt ((zetaSpectrum hRH).gamma_pos j)) hj'
  simpa only [packet, hcut, Finset.sum_empty, sub_zero, tailEnergy,
    if_pos ((zetaSpectrum hRH).gamma_pos _)] using h

end D5.S3.Weil.ZeroData.CenteredLi
