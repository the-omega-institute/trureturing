/- GID: D5/S3/Analytic/PetojevicTamura/CollatzAnalyticAssembly
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform analytic comparison from variance and progression bounds. -/

module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzPrimeNormalization
public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzWindowMeanSquare
import D5.S3.Analytic.PetojevicTamura.Dynamics.OriginalBridge
import D5.S3.Analytic.PetojevicTamura.Dynamics.ResidueCorrespondence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Uniform comparison of invariant sets among primes

Conditional assembly for Petojević–Tamura, arXiv:2611.39424v1, Theorem 12.53
and Problem 14.4. The finite smoothing and removal of prime weights use the
existing sibling modules.
-/

namespace PetojevicTamura

open Filter Finset UniformCoalescence
open scoped Topology

/-- Uniform upper bound for log weights of odd primes in a dyadic residue class.
The constant and onset are common to all moduli and classes in the stated range. -/
@[expose] public def DyadicProgressionPrimeWeightBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ n : ℕ, 1 ≤ n → ((2 ^ n : ℕ) : ℝ) ≤ x ^ (1 / 3 : ℝ) →
      ∀ r : ℕ, r < 2 ^ n →
        oddPrimeClassWeight ⌊x⌋₊ (2 ^ n) r ≤ C * x / ((2 ^ n : ℕ) : ℝ)

private theorem depth_formula (M H : ℕ) :
    burnLength H + M * (burnLength H + 1) = M + 24 * (M + 1) * Nat.clog 2 (H + 1) := by
  unfold burnLength
  ring

private theorem pow_clog_two_le (H : ℕ) :
    (2 : ℕ) ^ Nat.clog 2 (H + 1) ≤ 2 * (H + 1) := by
  by_cases hH : H = 0
  · simp [hH]
  have hH' : 1 < H + 1 := by omega
  have hn : 0 < Nat.clog 2 (H + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using hH')
  have he : Nat.clog 2 (H + 1) - 1 + 1 = Nat.clog 2 (H + 1) := by omega
  rw [← he, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self (by decide) hH').le

/-- A fixed positive window exponent for every coefficient of the logarithmic depth.
The exponent leaves room to absorb the constant from the ceiling and offset. -/
private theorem eventual_modulus_bound (M : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ᶠ x : ℝ in atTop,
        let H := ⌊x ^ η⌋₊
        let n := burnLength H + M * (burnLength H + 1)
        ((2 ^ n : ℕ) : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
  let A : ℕ := 24 * (M + 1)
  have hA : (24 : ℝ) ≤ A := by
    exact_mod_cast (show 24 ≤ A by dsimp [A]; omega)
  let η : ℝ := 1 / (6 * (A : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηhalf : η < 1 / 2 := by
    dsimp [η]
    apply (div_lt_iff₀ (by positivity : 0 < 6 * (A : ℝ))).2
    linarith
  have hηA : η * (A : ℝ) = 1 / 6 := by
    dsimp [η]
    field_simp
  refine ⟨η, hη, hηhalf, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop
      ((2 : ℝ) ^ M * 4 ^ A)] with x hx hconst
  let H := ⌊x ^ η⌋₊
  let n := burnLength H + M * (burnLength H + 1)
  have hxpos : 0 < x := by linarith
  have hH : (H : ℝ) ≤ x ^ η := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hclog : (2 : ℝ) ^ Nat.clog 2 (H + 1) ≤ 4 * x ^ η := by
    have h : (2 : ℝ) ^ Nat.clog 2 (H + 1) ≤ 2 * ((H : ℝ) + 1) := by
      exact_mod_cast pow_clog_two_le H
    linarith
  change ((2 ^ n : ℕ) : ℝ) ≤ _
  dsimp only [n]
  rw [Nat.cast_pow, Nat.cast_ofNat, depth_formula, pow_add, pow_mul']
  change (2 : ℝ) ^ M * ((2 : ℝ) ^ Nat.clog 2 (H + 1)) ^ A ≤ _
  calc
    _ ≤ (2 : ℝ) ^ M * (4 * x ^ η) ^ A := by gcongr
    _ = ((2 : ℝ) ^ M * 4 ^ A) * x ^ (1 / 6 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hxpos.le, hηA, mul_assoc]
    _ ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hxpos.le _)
    _ = x ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num

private theorem scaled_log_error_tendsto {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ => x ^ a * Real.log x / x) atTop (𝓝 0) := by
  refine ((isLittleO_log_rpow_atTop (sub_pos.mpr ha)).tendsto_div_nhds_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : x ^ a * x ^ (1 - a) = x := by
    rw [← Real.rpow_add hx, show a + (1 - a) = 1 by ring, Real.rpow_one]
  have hdenom : 0 < x ^ (1 - a) := Real.rpow_pos_of_pos hx _
  change Real.log x / x ^ (1 - a) = x ^ a * Real.log x / x
  apply (div_eq_div_iff hdenom.ne' hx.ne').2
  calc
    Real.log x * x = Real.log x * (x ^ a * x ^ (1 - a)) :=
      congrArg (Real.log x * ·) hpow.symm
    _ = _ := by ring

private theorem smoothing_of_selberg_and_progressions (hSelberg : SelbergSumBound)
    (hProgression : DyadicProgressionPrimeWeightBound) : SmoothingInputs := by
  obtain ⟨C, hC, hprogression⟩ := hProgression
  intro K ε hε
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : δ * C ≤ ε / 2 := by
    calc
      δ * C ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨Ctail, hCtail, htail⟩ := OriginalBridge.state_tail
  obtain ⟨M, hM, hexceptional⟩ :=
    ResidueCorrespondence.uniform_exceptional_fraction_of_state_tail Ctail hCtail.le htail δ hδ
  obtain ⟨η, hη, hηhalf, hmodulus⟩ := eventual_modulus_bound M
  have hsmall : Tendsto (fun x : ℝ =>
      K * (x ^ (1 / 3 : ℝ) * Real.log x / x) + Real.log 2 / x +
        shortIntervalError ⌊x⌋₊ ⌊x ^ η⌋₊ / x + x ^ η * Real.log x / x) atTop (𝓝 0) := by
    have hcutoff := (scaled_log_error_tendsto (a := 1 / 3) (by norm_num)).const_mul (K : ℝ)
    have htwo := tendsto_id.const_div_atTop (Real.log 2)
    have hshort := selberg_shortIntervalError_tendsto_real hSelberg hη hηhalf
    have hboundary := scaled_log_error_tendsto (a := η) (by linarith)
    simpa only [mul_zero, add_zero, id_eq] using (((hcutoff.add htwo).add hshort).add hboundary)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprogression, hmodulus,
    hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)]
    with x hx hprogress hq hsmallx
  let H := ⌊x ^ η⌋₊
  let n := burnLength H + M * (burnLength H + 1)
  let R : ℕ → Finset ℕ := fun c =>
    (ResidueCorrespondence.exceptionalResidues n c).map Fin.valEmbedding
  let S := shortIntervalError ⌊x⌋₊ H
  let q : ℝ := ((2 ^ n : ℕ) : ℝ)
  let B := C * x / q
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hH : 1 ≤ H := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hx hη.le)
  have hHle : (H : ℝ) ≤ x ^ η := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hn : 1 ≤ n := by
    exact hM.trans <| calc
      M = M * 1 := by rw [mul_one]
      _ ≤ M * (burnLength H + 1) := Nat.mul_le_mul_left M (Nat.succ_le_succ (Nat.zero_le _))
      _ ≤ n := Nat.le_add_left _ _
  refine ⟨n, H, δ, B, S, R, hH, div_nonneg (mul_nonneg hC hxpos.le) hqpos.le, ?_, ?_, ?_,
    le_rfl, ?_⟩
  · intro c _ a ha
    have hshift : (((shift a c : ℕ+) : ℕ) : ℤ) = (a : ℕ) + (c : ℤ) := by
      simp [shift]
    have hres := (ResidueCorrespondence.mem_exceptionalResidues_iff n c a (shift a c) hshift).2 ha
    refine mem_map.mpr ⟨_, hres, ?_⟩
    change ((↑(a : ℕ) : ℤ) % (((2 : ℕ) : ℤ) ^ n)).toNat = _
    rw [← Int.natCast_pow, ← Int.natCast_emod]
    rfl
  · intro c hc
    have hfrac := hexceptional H (c : ℤ) (by simpa using (mem_Ioc.mp hc).2)
    change ((ResidueCorrespondence.exceptionalResidues n c).card : ℝ) / (2 : ℝ) ^ n ≤ δ at hfrac
    rw [card_map]
    exact (div_le_iff₀ (by positivity)).mp hfrac |>.trans_eq (by push_cast; ring)
  · intro c _ r hr
    obtain ⟨r', _, hr'⟩ := mem_map.mp hr
    have hrq : r < 2 ^ n := by
      rw [← hr']
      exact r'.isLt
    exact hprogress n hn hq r hrq
  · have hcutoff : ((min ⌊x⌋₊ (2 ^ n * K) : ℕ) : ℝ) ≤ (K : ℝ) * x ^ (1 / 3 : ℝ) := by
      calc
        _ ≤ ((2 ^ n * K : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ = (K : ℝ) * q := by rw [Nat.cast_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg K)
    have hclassBudget : δ * q * B / x ≤ ε / 2 := by
      calc
        δ * q * B / x = δ * C := by dsimp only [B]; field_simp
        _ ≤ _ := hδC
    apply (div_le_iff₀ hxpos).mp
    calc
      _ ≤ (K * (x ^ (1 / 3 : ℝ) * Real.log x / x) + Real.log 2 / x +
          S / x + x ^ η * Real.log x / x) + δ * q * B / x := by
        simp only [add_div]
        have hcut := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcutoff hlog) hxpos.le
        have hright := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hHle hlog) hxpos.le
        have hreorder : ((K : ℝ) * x ^ (1 / 3 : ℝ)) * Real.log x / x =
            K * (x ^ (1 / 3 : ℝ) * Real.log x / x) := by ring
        rw [hreorder] at hcut
        dsimp only [q]
        linarith only [hcut, hright]
      _ ≤ ε := by
        change K * (x ^ (1 / 3 : ℝ) * Real.log x / x) + Real.log 2 / x +
          S / x + x ^ η * Real.log x / x < ε / 2 at hsmallx
        linarith

/-- The exact uniform unweighted conclusion of Problem 14.4 from a Selberg
mean-square bound and a uniform progression bound for prime log weights. -/
public theorem uniformComparison_of_selberg_and_progressions
    (hSelberg : SelbergSumBound) (hProgression : DyadicProgressionPrimeWeightBound) :
    UniformComparison :=
  uniformComparison_of_smoothing (smoothing_of_selberg_and_progressions hSelberg hProgression)

end PetojevicTamura
