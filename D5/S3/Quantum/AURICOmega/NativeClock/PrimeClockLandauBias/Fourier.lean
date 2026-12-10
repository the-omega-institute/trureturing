/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias/Fourier
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Octant signs, signed waves, and positive Fejér coefficients. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Octant signs, signed waves, and positive Fejér coefficients. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh

private def sign (bin : Fin 8) (coordinate : Fin 3) : ℤ :=
  if bin.val.testBit (2-coordinate.val) then 1 else -1

def walsh (mask bin : Fin 8) : ℤ :=
  ∏ i : Fin 3, if mask.val.testBit i.val then sign bin i else 1

def oddMask (mask : Fin 8) : Bool :=
  mask.val.testBit 0 ^^ mask.val.testBit 1 ^^ mask.val.testBit 2

theorem vals (mask bin : Fin 8) : walsh mask bin = 1 ∨ walsh mask bin = -1 := by
  revert mask bin
  decide +kernel

theorem zero_mask (bin : Fin 8) : walsh 0 bin = 1 := by
  revert bin
  decide +kernel

theorem nonconstant_zero_mean (mask : Fin 8) (nonempty : mask ≠ 0) : (∑ bin, walsh mask bin) = 0 := by
  revert mask
  decide +kernel

theorem walsh_reflection (mask bin : Fin 8) :
    walsh mask bin.rev = if oddMask mask then -walsh mask bin else walsh mask bin := by
  revert mask bin
  decide +kernel

theorem even_nonconstant_masks (mask : Fin 8) :
    mask ≠ 0 ∧ oddMask mask = false ↔ mask = 3 ∨ mask = 5 ∨ mask = 6 := by
  revert mask
  decide +kernel

theorem first_half_patterns (bin : Fin 4) :
    let octant : Fin 8 := Fin.castLE (by decide : 4 ≤ 8) bin
    walsh 3 octant = ![1,1,-1,-1] bin ∧
    walsh 5 octant = ![1,-1,1,-1] bin ∧
    walsh 6 octant = ![1,-1,-1,1] bin := by
  revert bin
  decide +kernel

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier

open scoped Topology
open Filter

/-- A Fourier term on an ordinate. The clock factor of two pi cancels in the exponent. -/
noncomputable def wave (γ ω : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((γ * ω : ℝ) : ℂ))

noncomputable def heightAverage {Z : Type} (cutoff : ℝ → Finset Z)
    (multiplicity : Z → ℕ) (ordinate : Z → ℝ) (f : ℝ → ℂ) (H : ℝ) : ℂ :=
  (∑ z ∈ cutoff H, (multiplicity z : ℂ) * f (ordinate z)) / (H : ℂ)

noncomputable def modeAverage {Z : Type} (cutoff : ℝ → Finset Z)
    (multiplicity : Z → ℕ) (ordinate : Z → ℝ) (ω H : ℝ) : ℂ :=
  heightAverage cutoff multiplicity ordinate (fun γ => wave γ ω) H

private theorem wave_add (γ a b : ℝ) :
    wave γ (a + b) = wave γ a * wave γ b := by
  unfold wave
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem wave_neg (γ ω : ℝ) : wave γ (-ω) = star (wave γ ω) := by
  change wave γ (-ω) = (starRingEnd ℂ) (wave γ ω)
  unfold wave
  rw [← Complex.exp_conj]
  simp

private theorem modeAverage_neg {Z : Type} (cutoff : ℝ → Finset Z)
    (multiplicity : Z → ℕ) (ordinate : Z → ℝ) (ω H : ℝ) :
    modeAverage cutoff multiplicity ordinate (-ω) H =
      star (modeAverage cutoff multiplicity ordinate ω H) := by
  change _ = (starRingEnd ℂ) _
  have real_fixed (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have nat_fixed (n : ℕ) : star (n : ℂ) = (n : ℂ) := Complex.conj_natCast n
  simp only [modeAverage, heightAverage, wave_neg, map_div₀, map_sum, map_mul,
    starRingEnd_apply, real_fixed, nat_fixed]

/-- Negative frequencies have the same real Landau coefficient. -/
theorem tendsto_negative_mode {Z : Type} {cutoff : ℝ → Finset Z}
    {multiplicity : Z → ℕ} {ordinate : Z → ℝ} {ω c : ℝ}
    (h : Tendsto (modeAverage cutoff multiplicity ordinate ω) atTop (𝓝 (c : ℂ))) :
    Tendsto (modeAverage cutoff multiplicity ordinate (-ω)) atTop (𝓝 (c : ℂ)) := by
  have hStar := h.star
  rw [show star (c : ℂ) = (c : ℂ) by exact Complex.conj_ofReal c] at hStar
  exact hStar.congr (fun H => (modeAverage_neg cutoff multiplicity ordinate ω H).symm)

/-- A finite Fourier average tends to the corresponding sum of fixed-frequency limits. -/
theorem tendsto_fourier {Z J : Type} (cutoff : ℝ → Finset Z)
    (multiplicity : Z → ℕ) (ordinate : Z → ℝ) (modes : Finset J)
    (frequency : J → ℝ) (coefficient limit : J → ℂ)
    (hm : ∀ j ∈ modes, Tendsto (modeAverage cutoff multiplicity ordinate (frequency j))
      atTop (𝓝 (limit j))) :
    Tendsto (heightAverage cutoff multiplicity ordinate
      (fun γ => ∑ j ∈ modes, coefficient j * wave γ (frequency j))) atTop
      (𝓝 (∑ j ∈ modes, coefficient j * limit j)) := by
  refine (tendsto_finsetSum modes fun j hj => (hm j hj).const_mul (coefficient j)).congr ?_
  intro H
  simp only [heightAverage, modeAverage, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- If every mixed frequency has Landau coefficient zero, the joint height correction vanishes. -/
theorem tendsto_fourier_product_zero {Z J K : Type} (cutoff : ℝ → Finset Z)
    (multiplicity : Z → ℕ) (ordinate : Z → ℝ) (left : Finset J) (right : Finset K)
    (a : J → ℂ) (b : K → ℂ) (ω : J → ℝ) (ν : K → ℝ)
    (hm : ∀ j ∈ left, ∀ k ∈ right,
      Tendsto (modeAverage cutoff multiplicity ordinate (ω j + ν k)) atTop (𝓝 0)) :
    Tendsto (heightAverage cutoff multiplicity ordinate (fun γ =>
      (∑ j ∈ left, a j * wave γ (ω j)) * (∑ k ∈ right, b k * wave γ (ν k)))) atTop
      (𝓝 0) := by
  have h := tendsto_fourier cutoff multiplicity ordinate (left ×ˢ right)
    (fun jk => ω jk.1 + ν jk.2) (fun jk => a jk.1 * b jk.2) (fun _ => 0)
    (fun jk h => hm jk.1 (Finset.mem_product.1 h).1 jk.2 (Finset.mem_product.1 h).2)
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr ?_
  intro H
  congr 1
  funext γ
  rw [Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [wave_add]
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights

open Filter
open scoped Topology

/-- The nonnegative Fejér multiplier at order M, supported on 0 through M. -/
noncomputable def multiplier (M k : ℕ) : ℝ :=
  if k ≤ M then 1 - (k : ℝ) / ((M : ℝ) + 1) else 0

private theorem multiplier_mem (M k : ℕ) : multiplier M k ∈ Set.Icc 0 1 := by
  unfold multiplier
  split_ifs with hk
  · have positive : 0 < (M : ℝ) + 1 := by positivity
    have cmp : (k : ℝ) ≤ M := by exact_mod_cast hk
    exact ⟨sub_nonneg.mpr ((div_le_one positive).2 (by linarith)),
      sub_le_self _ (by positivity)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem multiplier_tendsto (k : ℕ) :
    Tendsto (fun M => multiplier M k) atTop (𝓝 1) := by
  have hM : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRate : Tendsto (fun M : ℕ => (k : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM
  have limit : Tendsto (fun M : ℕ => 1 - (k : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hRate
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop k] with M h
  simp [multiplier, h]

/-- Absolute summability lets us remove the Fejér multiplier after the height limit. -/
theorem tendsto_fejer_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℕ → E) (summable : Summable fun k => ‖g k‖) :
    Tendsto (fun M => ∑ k ∈ Finset.range (M+1), multiplier M k • g k) atTop
      (𝓝 (∑' k, g k)) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun M k => multiplier M k • g k)
    summable (fun k => by simpa using (multiplier_tendsto k).smul_const (g k))
    (Eventually.of_forall fun M k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiplier_mem M k).1]
      simpa using mul_le_mul_of_nonneg_right (multiplier_mem M k).2 (norm_nonneg (g k)))
  refine h.congr ?_
  intro M
  rw [tsum_eq_sum (s := Finset.range (M+1))]
  intro k hk
  have hMk : ¬ k ≤ M := by
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
  simp [multiplier, hMk]

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights
