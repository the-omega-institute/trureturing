import D5.S3.Arith.Robin.PriceRecord.ActualRoundingCompactUniform
import D5.S3.Arith.Robin.PriceRecord.PrimeBoundarySecondOrder
import D5.S3.Arith.Robin.PriceRecord.PrimeSquareTail
import D5.S3.Arith.Robin.PriceRecord.QuantitativePrimeAbel

/-! The exact limit of the integer rounding loss over the prime prefix at
the logarithmic clock price. The compact profile changes branch at √2. -/

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.ActualRoundingFullLimit

open Finset Filter Real
open scoped Topology Chebyshev
open D5.S3.Arith.Robin
open D5.S3.Arith.Robin.ActualRobinClockCovariance (g)
open BoundaryPrimePrice ActualRoundingGapEstimates ActualRoundingCompactUniform
open QuantitativePrimeAbel (primeCount primeInterval squareSum)

private lemma primeInterval_eq_sdiff (y z : ℝ) :
    primeInterval y z = Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
  ext p
  by_cases hp : p.Prime <;>
    simp [primeInterval, Nat.mem_primesLE, hp, not_le, and_comm, and_left_comm, and_assoc]

private lemma primeInterval_card {y z : ℝ} (hyz : y ≤ z) :
    ((primeInterval y z).card : ℝ) = primeCount z - primeCount y := by
  have hsub := Nat.primesLE_mono (Nat.floor_mono hyz)
  rw [primeInterval_eq_sdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  simp only [Nat.primesLE_card_eq_primeCounting, primeCount]

private lemma prime_count_sqrt_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => (log L / sqrt L) * primeCount (c * sqrt L))
      atTop (𝓝 (2 * c)) := by
  have htop := tendsto_sqrt_atTop.const_mul_atTop hc
  have hcount := PrimeBoundarySecondOrder.pi_normalized.comp htop
  have hratio := (tendsto_const_nhds (x := c)).div
    (EulerLayerRootCorrection.log_sqrt_scale hc) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have h := hcount.mul hratio
  rw [show (1 : ℝ) * (c / (1 / 2)) = 2 * c by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), htop.eventually_gt_atTop 1]
    with L hL hcs
  have hs := (sqrt_pos.mpr (zero_lt_one.trans hL)).ne'
  have hq := (log_pos hL).ne'
  have hcq := (log_pos hcs).ne'
  dsimp only [Function.comp_def]
  field_simp [hs, hq, hcq, hc.ne'] <;> ring

private lemma prime_interval_count_sqrt_scale {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L : ℝ => (log L / sqrt L) *
      ((primeInterval (a * sqrt L) (b * sqrt L)).card : ℝ))
      atTop (𝓝 (2 * (b - a))) := by
  have h := (prime_count_sqrt_scale (ha.trans_le hab)).sub (prime_count_sqrt_scale ha)
  rw [show 2 * b - 2 * a = 2 * (b - a) by ring] at h
  apply h.congr'
  filter_upwards [] with L
  rw [primeInterval_card (mul_le_mul_of_nonneg_right hab (sqrt_nonneg L))]
  exact (mul_sub _ _ _).symm

private lemma scaled_log_endpoint {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => sqrt L * log L / (c * sqrt L * log (c * sqrt L)))
      atTop (𝓝 (2 / c)) := by
  have h := ((EulerLayerRootCorrection.log_sqrt_scale hc).inv₀
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).div_const c
  norm_num only [one_div, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_sqrt_atTop.const_mul_atTop hc).eventually_gt_atTop 1] with L hL hcs
  have hs := (sqrt_pos.mpr (zero_lt_one.trans hL)).ne'
  have hq := (log_pos hL).ne'
  have hcq := (log_pos hcs).ne'
  field_simp [hs, hq, hcq, hc.ne'] <;> ring

private lemma scaled_log_endpoint_extra {c : ℝ} (hc : 0 < c)
    (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun L : ℝ =>
      sqrt L * log L / (c * sqrt L * log (c * sqrt L) ^ (n + 1))) atTop (𝓝 0) := by
  have htop := tendsto_sqrt_atTop.const_mul_atTop hc
  have hinv : Tendsto (fun L : ℝ => (log (c * sqrt L))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp htop)
  have h := (scaled_log_endpoint hc).mul (hinv.pow n)
  simp only [zero_pow hn, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), htop.eventually_gt_atTop 1]
    with L hL hcs
  have hs := (sqrt_pos.mpr (zero_lt_one.trans hL)).ne'
  have hq := (log_pos hcs).ne'
  have hqn : log (c * sqrt L) ^ n ≠ 0 := pow_ne_zero n hq
  rw [pow_succ]
  field_simp [hs, hq, hqn, hc.ne'] <;> ring

private def squareEndpoint (x : ℝ) : ℝ :=
  1 / (x * log x) - 1 / (x * log x ^ 2)

private lemma square_endpoint_sqrt_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => sqrt L * log L * squareEndpoint (c * sqrt L))
      atTop (𝓝 (2 / c)) := by
  have h := (scaled_log_endpoint hc).sub (scaled_log_endpoint_extra hc 1 (by norm_num))
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [] with L
  dsimp only [squareEndpoint]
  simp only [mul_sub, mul_one_div, Nat.reduceAdd]

private lemma square_endpoint_clock_zero :
    Tendsto (fun L : ℝ => sqrt L * log L * squareEndpoint L) atTop (𝓝 0) := by
  have hs := tendsto_sqrt_atTop.const_div_atTop (1 : ℝ)
  have hq := tendsto_log_atTop.const_div_atTop (1 : ℝ)
  have h := hs.sub (hs.mul hq)
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 := zero_lt_one.trans hL
  have hs0 := (sqrt_pos.mpr hL0).ne'
  have hq0 := (log_pos hL).ne'
  have hscale : sqrt L * log L / (L * log L) = 1 / sqrt L := by
    calc
      _ = sqrt L / L := by field_simp [hL0.ne', hq0] <;> ring
      _ = sqrt L / (sqrt L) ^ 2 := by rw [sq_sqrt hL0.le]
      _ = _ := by field_simp [hs0] <;> ring
  dsimp only [squareEndpoint]
  simp only [mul_sub, mul_one_div, ← hscale]
  field_simp [hL0.ne', hq0] <;> ring

private lemma prime_square_tail_sqrt_scale {a v : ℝ} {z : ℝ → ℝ} (ha : 0 < a)
    (hz : ∀ᶠ L : ℝ in atTop, a * sqrt L ≤ z L)
    (hend : Tendsto (fun L : ℝ => sqrt L * log L * squareEndpoint (z L)) atTop (𝓝 v)) :
    Tendsto (fun L : ℝ => sqrt L * log L * squareSum (a * sqrt L) (z L))
      atTop (𝓝 (2 / a - v)) := by
  obtain ⟨Y, _, htail⟩ := PrimeSquareTail.prime_square_tail_logarithmic_refinements
  let R : ℝ → ℝ := fun L => sqrt L * log L *
    (squareSum (a * sqrt L) (z L) - squareEndpoint (a * sqrt L) + squareEndpoint (z L))
  have hbound : ∀ᶠ L : ℝ in atTop, |R L| ≤
      2 * (sqrt L * log L / (a * sqrt L * log (a * sqrt L) ^ 3)) +
      5 * (sqrt L * log L / (a * sqrt L * log (a * sqrt L) ^ 9)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_sqrt_atTop.const_mul_atTop ha).eventually_ge_atTop Y, hz]
      with L hL hYa haz
    have hs : 0 ≤ sqrt L * log L := mul_nonneg (sqrt_nonneg _) (log_pos hL).le
    have htail' := (htail (a * sqrt L) (z L) hYa haz).1
    change |squareSum (a * sqrt L) (z L) -
      squareEndpoint (a * sqrt L) + squareEndpoint (z L)| ≤ _ at htail'
    have hmul := mul_le_mul_of_nonneg_left htail' hs
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg hs]
    convert hmul using 1 <;> ring
  have hmajor : Tendsto (fun L : ℝ =>
      2 * (sqrt L * log L / (a * sqrt L * log (a * sqrt L) ^ 3)) +
      5 * (sqrt L * log L / (a * sqrt L * log (a * sqrt L) ^ 9))) atTop (𝓝 0) := by
    simpa using ((scaled_log_endpoint_extra ha 2 (by norm_num)).const_mul 2).add
      ((scaled_log_endpoint_extra ha 8 (by norm_num)).const_mul 5)
  have habs : Tendsto (fun L => |R L|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun L => abs_nonneg (R L)) hbound hmajor
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  have h := (hR.add (square_endpoint_sqrt_scale ha)).sub hend
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with L
  dsimp only [R]
  ring

/-- The compact profile after multiplying the actual gap by `L`. -/
def profile (L p : ℝ) : ℝ := min (L / p ^ (2 : ℕ)) (1 / 2)

def tau : ℝ := sqrt 2

private lemma tau_pos : 0 < tau := sqrt_pos.2 (by norm_num)

private lemma tau_sq : tau ^ (2 : ℕ) = 2 := sq_sqrt (by norm_num)

private lemma primeInterval_bounds {a b : ℝ} (hb : 0 ≤ b) {p : ℕ}
    (hp : p ∈ primeInterval a b) : a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have hstep : ⌊a⌋₊ + 1 ≤ p := Nat.succ_le_iff.mpr hlo
  have hnext : (⌊a⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hstep
  have hfloor : (p : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast hhi
  exact ⟨(Nat.lt_floor_add_one a).trans_le hnext, hfloor.trans (Nat.floor_le hb)⟩

private lemma primeInterval_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeInterval a c = primeInterval a b ∪ primeInterval b c := by
  have hfa := Nat.floor_mono hab
  have hfc := Nat.floor_mono hbc
  ext p
  simp only [primeInterval, mem_filter, mem_Ioc, mem_union]
  by_cases hp : p.Prime
  · simp only [hp, and_true]
    omega
  · simp [hp]

private lemma profile_left {L p : ℝ} (hL : 0 < L) (hp : 0 < p)
    (hpc : p ≤ tau * sqrt L) : profile L p = 1 / 2 := by
  have hp2 := pow_le_pow_left₀ hp.le hpc 2
  rw [mul_pow, tau_sq, sq_sqrt hL.le] at hp2
  unfold profile
  exact min_eq_right ((le_div_iff₀ (pow_pos hp 2)).mpr (by linarith))

private lemma profile_right {L p : ℝ} (hL : 0 < L)
    (hpc : tau * sqrt L < p) : profile L p = L / p ^ (2 : ℕ) := by
  have hcut := mul_pos tau_pos (sqrt_pos.mpr hL)
  have hp := hcut.trans hpc
  have hp2 := pow_le_pow_left₀ hcut.le hpc.le 2
  rw [mul_pow, tau_sq, sq_sqrt hL.le] at hp2
  unfold profile
  exact min_eq_left ((div_le_iff₀ (pow_pos hp 2)).mpr (by linarith))

private lemma profile_shell_split {eps M L : ℝ} (hepsτ : eps ≤ tau)
    (hτM : tau ≤ M) (hL : 0 < L) :
    (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), profile L (p : ℝ)) =
      (1 / 2 : ℝ) * (primeInterval (eps * sqrt L) (tau * sqrt L)).card +
        L * squareSum (tau * sqrt L) (M * sqrt L) := by
  let A := primeInterval (eps * sqrt L) (tau * sqrt L)
  let B := primeInterval (tau * sqrt L) (M * sqrt L)
  have hτ := mul_nonneg tau_pos.le (sqrt_nonneg L)
  have hM := mul_nonneg (tau_pos.le.trans hτM) (sqrt_nonneg L)
  have hunion := primeInterval_union (mul_le_mul_of_nonneg_right hepsτ (sqrt_nonneg L))
    (mul_le_mul_of_nonneg_right hτM (sqrt_nonneg L))
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact (not_lt_of_ge (primeInterval_bounds hτ hpA).2) (primeInterval_bounds hM hpB).1
  rw [hunion, sum_union hdis]
  change (∑ p ∈ A, profile L (p : ℝ)) + (∑ p ∈ B, profile L (p : ℝ)) =
    (1 / 2 : ℝ) * A.card + L * (∑ p ∈ B, 1 / (p : ℝ) ^ (2 : ℕ))
  have hleft : (∑ p ∈ A, profile L (p : ℝ)) = (1 / 2 : ℝ) * A.card := by
    calc
      _ = ∑ p ∈ A, (1 / 2 : ℝ) := by
        apply sum_congr rfl
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
        exact profile_left hL hp0 (primeInterval_bounds hτ hp).2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hright : (∑ p ∈ B, profile L (p : ℝ)) =
      L * ∑ p ∈ B, 1 / (p : ℝ) ^ (2 : ℕ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [profile_right hL (primeInterval_bounds hM hp).1, mul_one_div]
  rw [hleft, hright]

private lemma scale_at_clock {L : ℝ} (hL : 0 < L) :
    log L / sqrt L * L = sqrt L * log L := by
  calc
    _ = log L / sqrt L * (sqrt L) ^ 2 := by rw [sq_sqrt hL.le]
    _ = _ := by field_simp [(sqrt_pos.mpr hL).ne'] <;> ring

/-- The shell includes the branch equality in the constant part. -/
theorem profile_shell_limit {eps M : ℝ} (heps : 0 < eps)
    (hepsτ : eps < tau) (hτM : tau < M) :
    Tendsto (fun L : ℝ => log L / sqrt L *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), profile L (p : ℝ)))
      atTop (𝓝 (2 * sqrt 2 - eps - 2 / M)) := by
  have hcount := (prime_interval_count_sqrt_scale heps hepsτ.le).const_mul (1 / 2 : ℝ)
  have hsq := prime_square_tail_sqrt_scale (z := fun L => M * sqrt L) tau_pos
    (.of_forall fun L => mul_le_mul_of_nonneg_right hτM.le (sqrt_nonneg L))
    (square_endpoint_sqrt_scale (tau_pos.trans hτM))
  have h := hcount.add hsq
  have ht : 2 / tau = tau := by
    apply (div_eq_iff tau_pos.ne').mpr
    simpa only [pow_two] using tau_sq.symm
  have hlim : (1 / 2 : ℝ) * (2 * (tau - eps)) + (2 / tau - 2 / M) =
      2 * sqrt 2 - eps - 2 / M := by
    rw [ht]
    change _ = 2 * tau - eps - 2 / M
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [profile_shell_split hepsτ.le hτM.le hL, mul_add,
    ← mul_assoc (log L / sqrt L) L, scale_at_clock hL]
  ring

private lemma compact_error_sum_bound {eps M : ℝ} (heps : 0 < eps) (hM : eps < M) :
    ∀ᶠ L : ℝ in atTop,
      |(log L / sqrt L) *
        (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
          (L * integerGap (p : ℝ) (g L) - profile L (p : ℝ)))| ≤
      ((log L / sqrt L) * (primeInterval (eps * sqrt L) (M * sqrt L)).card) *
        compactError eps M L := by
  filter_upwards [eventual_compact_gap_majorant heps hM, eventually_gt_atTop (1 : ℝ)]
    with L hbound hL
  let S := primeInterval (eps * sqrt L) (M * sqrt L)
  let a := log L / sqrt L
  let error := fun p : ℕ => L * integerGap (p : ℝ) (g L) - profile L (p : ℝ)
  have ha : 0 ≤ a := div_nonneg (log_pos hL).le (sqrt_nonneg L)
  have hsum : (∑ p ∈ S, |error p|) ≤ (S.card : ℝ) * compactError eps M L := by
    calc
      _ ≤ ∑ p ∈ S, compactError eps M L := by
        apply sum_le_sum
        intro p hp
        have hbounds := primeInterval_bounds
          (mul_nonneg (heps.trans hM).le (sqrt_nonneg L)) hp
        exact hbound (p : ℝ) hbounds.1.le hbounds.2
      _ = _ := by simp [nsmul_eq_mul]
  change |a * (∑ p ∈ S, error p)| ≤ (a * S.card) * compactError eps M L
  rw [abs_mul, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs error S).trans hsum) ha

private lemma compact_error_sum_zero {eps M : ℝ} (heps : 0 < eps) (hM : eps < M) :
    Tendsto (fun L : ℝ => (log L / sqrt L) *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L),
        (L * integerGap (p : ℝ) (g L) - profile L (p : ℝ))))
      atTop (𝓝 0) := by
  have hprod := (prime_interval_count_sqrt_scale heps hM.le).mul
    (compactError_tendsto_zero (M := M) heps)
  simp only [mul_zero] at hprod
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (compact_error_sum_bound heps hM) hprod

/-- The actual integer gap over a fixed compact shell has the profile limit. -/
theorem actual_compact_gap_limit {eps M : ℝ} (heps : 0 < eps)
    (hepsτ : eps < tau) (hτM : tau < M) :
    Tendsto (fun L : ℝ => sqrt L * log L *
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), integerGap (p : ℝ) (g L)))
      atTop (𝓝 (2 * sqrt 2 - eps - 2 / M)) := by
  have h := (profile_shell_limit heps hepsτ hτM).add
    (compact_error_sum_zero heps (hepsτ.trans hτM))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let S := primeInterval (eps * sqrt L) (M * sqrt L)
  let gap := fun p : ℕ => integerGap (p : ℝ) (g L)
  have hsum : (∑ p ∈ S, profile L (p : ℝ)) + (∑ p ∈ S, (L * gap p - profile L (p : ℝ))) =
      L * ∑ p ∈ S, gap p := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun p _ => by ring)
  change (log L / sqrt L) * (∑ p ∈ S, profile L (p : ℝ)) +
    (log L / sqrt L) * (∑ p ∈ S, (L * gap p - profile L (p : ℝ))) =
    sqrt L * log L * ∑ p ∈ S, gap p
  rw [← mul_add, hsum, ← mul_assoc, scale_at_clock hL]

private lemma small_tail_bound {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop, sqrt L * log L *
      (∑ p ∈ Nat.primesLE ⌊eps * sqrt L⌋₊, integerGap (p : ℝ) (g L)) < eps + eta := by
  have htheta := (EulerLayerRootCorrection.theta_sqrt_scale heps).eventually_lt_const
    (show eps < eps + eta by linarith)
  filter_upwards [htheta, eventually_gt_atTop (1 : ℝ)] with L ht hL
  have hL0 := zero_lt_one.trans hL
  have hs := sqrt_pos.mpr hL0
  have hq := log_pos hL
  have hsum : (∑ p ∈ Nat.primesLE ⌊eps * sqrt L⌋₊, integerGap (p : ℝ) (g L)) ≤
      g L * θ (eps * sqrt L) := by
    rw [Chebyshev.theta_eq_sum_primesLE, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact (integer_gap_global_bounds hp1 (clock_price_pos hL)).2.1
  have hscale : sqrt L * log L * (g L * θ (eps * sqrt L)) =
      θ (eps * sqrt L) / sqrt L := by
    have heq : sqrt L * log L = (log L / sqrt L) * L := (scale_at_clock hL0).symm
    rw [heq]
    dsimp only [g]
    field_simp [hL0.ne', hs.ne', hq.ne'] <;> ring
  change θ (eps * sqrt L) / sqrt L < eps + eta at ht
  rw [← hscale] at ht
  exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hs.le hq.le)).trans_lt ht

private lemma square_envelope {L : ℝ} (hL : 1 < L) {p : ℕ} (hp : p.Prime) :
    integerGap (p : ℝ) (g L) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  let u := ((p : ℝ) ^ (2 : ℕ))⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr (pow_nonneg hp0.le 2)
  have hu2 : u ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    simpa only [one_div] using (inv_le_inv₀ (pow_pos hp0 2) (by norm_num)).mpr hpow
  have hden : 0 < 1 - u := by linarith
  have hfactor : 1 / (1 - u) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  calc
    _ ≤ -log (1 - u) := (integer_gap_global_bounds hp1 (clock_price_pos hL)).2.2
    _ ≤ u / (1 - u) := (QuantitativePrimeAbel.log_deficit_bounds hu (by linarith)).2
    _ = u * (1 / (1 - u)) := by rw [mul_one_div]
    _ ≤ u * 2 := mul_le_mul_of_nonneg_left hfactor hu
    _ = _ := by simp only [u, one_div, mul_comm]

private lemma eventually_clock_cutoff {M : ℝ} (hM : 0 < M) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧ M * sqrt L ≤ L := by
  filter_upwards [eventually_gt_atTop (max (1 : ℝ) (M ^ (2 : ℕ)))] with L hL
  have hL1 := (le_max_left (1 : ℝ) (M ^ (2 : ℕ))).trans_lt hL
  have hL0 := zero_lt_one.trans hL1
  have hM2 := (le_max_right (1 : ℝ) (M ^ (2 : ℕ))).trans_lt hL
  have hMle : M ≤ sqrt L := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (sqrt_nonneg L) h.le 2
    rw [sq_sqrt hL0.le] at hpow
    exact (not_lt_of_ge hpow) hM2
  exact ⟨hL1, by simpa only [← pow_two, sq_sqrt hL0.le] using
    mul_le_mul_of_nonneg_right hMle (sqrt_nonneg L)⟩

private lemma large_tail_bound {M eta : ℝ} (hM : 0 < M) (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop, sqrt L * log L *
      (∑ p ∈ primeInterval (M * sqrt L) L, integerGap (p : ℝ) (g L)) < 4 / M + eta := by
  have hcut := eventually_clock_cutoff hM
  have hsq := prime_square_tail_sqrt_scale (z := id) hM
    (hcut.mono fun _ h => h.2) square_endpoint_clock_zero
  simp only [sub_zero] at hsq
  have h := hsq.const_mul (2 : ℝ)
  rw [show (2 : ℝ) * (2 / M) = 4 / M by ring] at h
  filter_upwards [hcut, h.eventually_lt_const (show 4 / M < 4 / M + eta by linarith)]
    with L hL htail
  have hsum :
      (∑ p ∈ primeInterval (M * sqrt L) L, integerGap (p : ℝ) (g L)) ≤
        2 * squareSum (M * sqrt L) L := by
    rw [squareSum, mul_sum]
    exact sum_le_sum (fun p hp => square_envelope hL.1 (mem_filter.mp hp).2)
  have hscale := mul_le_mul_of_nonneg_left hsum (mul_nonneg (sqrt_nonneg L) (log_pos hL.1).le)
  change 2 * (sqrt L * log L * squareSum (M * sqrt L) L) < 4 / M + eta at htail
  rw [mul_left_comm (2 : ℝ) (sqrt L * log L)] at htail
  exact hscale.trans_lt htail

private lemma prime_support_partition {eps M L : ℝ} (hepsM : eps ≤ M)
    (hML : M * sqrt L ≤ L) (f : ℕ → ℝ) :
    (∑ p ∈ Nat.primesLE ⌊L⌋₊, f p) =
      (∑ p ∈ Nat.primesLE ⌊eps * sqrt L⌋₊, f p) +
      (∑ p ∈ primeInterval (eps * sqrt L) (M * sqrt L), f p) +
      (∑ p ∈ primeInterval (M * sqrt L) L, f p) := by
  have h₁ := Finset.sum_sdiff (f := f)
    (Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hepsM (sqrt_nonneg L))))
  have h₂ := Finset.sum_sdiff (f := f) (Nat.primesLE_mono (Nat.floor_mono hML))
  rw [← primeInterval_eq_sdiff (eps * sqrt L) (M * sqrt L)] at h₁
  rw [← primeInterval_eq_sdiff (M * sqrt L) L] at h₂
  linarith only [h₁, h₂]

private lemma gap_sum_nonneg {L : ℝ} (hL : 1 < L) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ sqrt L * log L * (∑ p ∈ S, integerGap (p : ℝ) (g L)) := by
  apply mul_nonneg (mul_nonneg (sqrt_nonneg L) (log_pos hL).le)
  apply sum_nonneg
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  exact (integer_gap_global_bounds hp1 (clock_price_pos hL)).1

/-- The normalized integer rounding loss over the full prime prefix tends to
`2 * sqrt 2` at the own-clock price. -/
theorem actual_prime_gap_limit :
    Tendsto (fun L : ℝ => sqrt L * log L *
      (∑ p ∈ Nat.primesLE ⌊L⌋₊, integerGap (p : ℝ) (g L))) atTop (𝓝 (2 * sqrt 2)) := by
  refine Metric.tendsto_nhds.2 ?_
  intro eta heta
  let eps := min (tau / 4) (eta / 8)
  let M := max (2 * tau) (32 / eta)
  have heps : 0 < eps := lt_min (div_pos tau_pos (by norm_num)) (div_pos heta (by norm_num))
  have hepsτ : eps < tau := (min_le_left _ _).trans_lt (by linarith [tau_pos])
  have hτM : tau < M := (show tau < 2 * tau by linarith [tau_pos]).trans_le (le_max_left _ _)
  have hM := tau_pos.trans hτM
  have heps_bound : eps ≤ eta / 8 := min_le_right _ _
  have hMprod : (32 : ℝ) ≤ M * eta := (div_le_iff₀ heta).mp (le_max_right _ _)
  have hM_bound : 2 / M ≤ eta / 16 := by
    apply (div_le_iff₀ hM).mpr
    calc
      2 = (32 : ℝ) / 16 := by norm_num
      _ ≤ (M * eta) / 16 := div_le_div_of_nonneg_right hMprod (by norm_num)
      _ = eta / 16 * M := by ring
  have hM_bound' : 4 / M ≤ eta / 8 := calc
    _ = 2 * (2 / M) := by ring
    _ ≤ eta / 8 := by linarith only [hM_bound]
  have hM_nonneg : 0 ≤ 2 / M := div_nonneg (by norm_num) hM.le
  have hcompact := actual_compact_gap_limit heps hepsτ hτM
  have hlo := hcompact.eventually_const_lt
    (show 2 * sqrt 2 - eps - 2 / M - eta / 8 < 2 * sqrt 2 - eps - 2 / M by linarith)
  have hhi := hcompact.eventually_lt_const
    (show 2 * sqrt 2 - eps - 2 / M < 2 * sqrt 2 - eps - 2 / M + eta / 8 by linarith)
  filter_upwards [small_tail_bound heps (show 0 < eta / 8 by positivity),
    large_tail_bound hM (show 0 < eta / 8 by positivity), hlo, hhi,
    eventually_clock_cutoff hM] with L hsmall hlarge hc_lo hc_hi hcut
  have hsmall0 := gap_sum_nonneg hcut.1 (S := Nat.primesLE ⌊eps * sqrt L⌋₊)
    (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have hlarge0 := gap_sum_nonneg hcut.1 (S := primeInterval (M * sqrt L) L)
    (fun p hp => (mem_filter.mp hp).2)
  have hpart := prime_support_partition (hepsτ.trans hτM).le hcut.2
    (fun p => integerGap (p : ℝ) (g L))
  rw [Real.dist_eq, hpart, mul_add, mul_add]
  apply abs_lt.2
  constructor
  · linarith only [heta, hc_lo, hsmall0, hlarge0, heps_bound, hM_bound]
  · linarith only [heta, hc_hi, hsmall, hlarge, hM_nonneg, hM_bound']

/-- The exact limit gives a strict eventual lower bound on the full sum. -/
theorem eventual_five_halves :
    ∀ᶠ L : ℝ in atTop, (5 / 2 : ℝ) < sqrt L * log L *
      (∑ p ∈ Nat.primesLE ⌊L⌋₊, integerGap (p : ℝ) (g L)) := by
  have hs : (5 / 4 : ℝ) < sqrt 2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  exact actual_prime_gap_limit.eventually_const_lt (by linarith)

end D5.S3.Arith.Robin.PriceRecord.ActualRoundingFullLimit
