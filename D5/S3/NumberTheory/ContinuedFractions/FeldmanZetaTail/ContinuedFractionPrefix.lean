/- GID: D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix
   generality: G
   mirror-B: D5/B/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The first four regular continued-fraction coefficients of the rational family. -/

import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.RationalWindow
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continued-fraction prefix for the Möbius-square family

The computation is the ordinary floor-and-invert algorithm used by
`GenContFract.of`.  The fourth coefficient is obtained from `x` itself, so
the statement also covers integral values of `x`, where the computation may
terminate immediately afterwards.

This is the continued-fraction step for
[Feldman, arXiv:2607.04077v1, §6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1).
-/

namespace D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail

private theorem intFractPair_of_eq {z f : ℝ} {n : ℤ} (hz : z = (n : ℝ) + f)
    (hf0 : 0 ≤ f) (hf1 : f < 1) :
    GenContFract.IntFractPair.of z = ⟨n, f⟩ := by
  have hfloor : ⌊z⌋ = n := by
    apply Int.floor_eq_iff.mpr
    rw [hz]
    exact ⟨le_add_of_nonneg_right hf0, by linarith⟩
  unfold GenContFract.IntFractPair.of Int.fract
  rw [hfloor, hz, add_sub_cancel_left]

/--
For `t ≥ 1` and `x > 1`, the regular continued fraction computed by
`GenContFract.of` from `Real.sqrt (mobSq t x)` begins with
`[0; t, 2 * t, floor x]`.

The three indexed values are Mathlib's actual coefficient stream entries,
with the usual `GenContFract.of` convention of storing each positive-index
coefficient as a pair `⟨1, b⟩`.
-/
theorem sqrt_mobSq_prefix (t : ℕ) (ht : 1 ≤ t) (x : ℝ) (hx : 1 < x) :
    (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).h = 0 ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 0 =
        some ⟨1, (t : ℝ)⟩ ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 1 =
        some ⟨1, (2 * t : ℝ)⟩ ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 2 =
        some ⟨1, (⌊x⌋ : ℝ)⟩ := by
  let numerator : ℝ := 1 + 2 * (t : ℝ) * x
  let denominator : ℝ := (t : ℝ) + (2 * (t : ℝ) ^ 2 + 1) * x
  let q₀ := numerator / denominator
  let q₁ := x / numerator
  let q₂ := x⁻¹
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htPos : 0 < (t : ℝ) := zero_lt_one.trans_le ht'
  have hxPos : 0 < x := zero_lt_one.trans hx
  have hNumerator : 0 < numerator := by
    dsimp [numerator]
    positivity
  have hDenominator : 0 < denominator := by
    dsimp [denominator]
    positivity
  have hIdentity : denominator = (t : ℝ) * numerator + x := by
    dsimp [denominator, numerator]
    ring
  have hq₀Pos : 0 < q₀ := div_pos hNumerator hDenominator
  have hq₀Lt : q₀ < 1 := by
    apply (div_lt_one hDenominator).2
    have hProduct := mul_le_mul_of_nonneg_right ht' hNumerator.le
    rw [hIdentity]
    linarith
  have hq₁Pos : 0 < q₁ := div_pos hxPos hNumerator
  have hq₁Lt : q₁ < 1 := by
    apply (div_lt_one hNumerator).2
    have hProduct := mul_le_mul_of_nonneg_right ht' hxPos.le
    dsimp [numerator]
    nlinarith
  have hq₂Pos : 0 < q₂ := inv_pos.mpr hxPos
  have hq₂Lt : q₂ < 1 := inv_lt_one_of_one_lt₀ hx
  have hNext₀ : q₀⁻¹ = (t : ℝ) + q₁ := by
    dsimp [q₀, q₁]
    rw [inv_div, div_eq_iff hNumerator.ne', add_mul, div_mul_cancel₀ _ hNumerator.ne']
    exact hIdentity
  have hNext₁ : q₁⁻¹ = (2 * t : ℝ) + q₂ := by
    dsimp [q₁, q₂]
    rw [inv_div, div_eq_iff hxPos.ne', add_mul, inv_mul_cancel₀ hxPos.ne']
    dsimp [numerator]
    ring
  have hNext₂ : q₂⁻¹ = x := inv_inv x
  have hPair₀ : GenContFract.IntFractPair.of q₀ = ⟨0, q₀⟩ :=
    intFractPair_of_eq (by simp) hq₀Pos.le hq₀Lt
  have hPair₁ : GenContFract.IntFractPair.of q₀⁻¹ = ⟨(t : ℤ), q₁⟩ :=
    intFractPair_of_eq (by simpa only [Int.cast_natCast] using hNext₀) hq₁Pos.le hq₁Lt
  have hPair₂ : GenContFract.IntFractPair.of q₁⁻¹ = ⟨2 * (t : ℤ), q₂⟩ :=
    intFractPair_of_eq (by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hNext₁)
      hq₂Pos.le hq₂Lt
  have hPair₃ : GenContFract.IntFractPair.of q₂⁻¹ = ⟨⌊x⌋, Int.fract x⟩ := by
    rw [hNext₂]
    rfl
  have hStream₀ : GenContFract.IntFractPair.stream q₀ 0 = some ⟨0, q₀⟩ := by
    rw [GenContFract.IntFractPair.stream_zero, hPair₀]
  have hStream₁ : GenContFract.IntFractPair.stream q₀ 1 = some ⟨(t : ℤ), q₁⟩ := by
    rw [GenContFract.IntFractPair.stream_succ_of_some hStream₀ hq₀Pos.ne', hPair₁]
  have hStream₂ : GenContFract.IntFractPair.stream q₀ 2 = some ⟨2 * (t : ℤ), q₂⟩ := by
    rw [GenContFract.IntFractPair.stream_succ_of_some hStream₁ hq₁Pos.ne', hPair₂]
  have hStream₃ : GenContFract.IntFractPair.stream q₀ 3 = some ⟨⌊x⌋, Int.fract x⟩ := by
    rw [GenContFract.IntFractPair.stream_succ_of_some hStream₂ hq₂Pos.ne', hPair₃]
  have hSqrt : Real.sqrt (mobSq (t : ℝ) x) = q₀ := Real.sqrt_sq hq₀Pos.le
  rw [hSqrt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GenContFract.of_h_eq_floor]
    have hFloor : ⌊q₀⌋ = (0 : ℤ) := congrArg GenContFract.IntFractPair.b hPair₀
    simp [hFloor]
  · simpa only [Int.cast_natCast] using
      GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hStream₁
  · simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hStream₂
  · exact GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hStream₃

end D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
