/- GID: D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold
   generality: I
   mirror-B: D5/B/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Bonse positivity threshold has next coefficient minus one and an unattained eventual tail supremum. -/

import D5.S3.Analytic.PrimeProducts.InclusiveAbelExpansion

/-!
# The next Bonse positivity threshold term

The inclusive count, prime indexing, and integer tails are those of
Marques–Trojovský, arXiv:2511.13691v1, equations (6.1)–(6.4).
-/

open MeasureTheory Real Set
open Filter Asymptotics
open scoped Topology

namespace MarquesTrojovskyBonseThreshold

noncomputable section

/-- Inclusive prime count at a real cutoff. -/
def primeCount (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

/-- The one-based prime index, used for positive indices. -/
def primeAt (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- The integral in the inclusive Abel summation formula for the prime count. -/
private abbrev abelT := InclusiveAbel.T

private abbrev y (n : ℕ) : ℝ := Real.log n
private abbrev z (n : ℕ) : ℝ := Real.log (y n)
private abbrev p (n : ℕ) : ℝ := (primeAt (n + 1) : ℝ)
private abbrev L (n : ℕ) : ℝ := Real.log (p n)
private abbrev u (n : ℕ) : ℝ := primeCount n
private abbrev q (n : ℕ) : ℝ := u n / primeCount (y n)
private abbrev r (n : ℕ) : ℝ := primeCount (u n)

def k (n : ℕ) (x : ℝ) : ℝ := n - u n + q n - x * r n

def E (n : ℕ) (x : ℝ) : ℝ := Chebyshev.theta (primeAt n) - k n x * L n

def alpha (n : ℕ) : ℝ := -E n 0 / (r n * L n)

def A (m : ℕ) : ℝ := sSup (alpha '' Set.Ici m)

private def correction (m : ℕ) : ℝ := z m / y m

private def PrimeCountTwoTerm : Prop :=
  (fun t : ℝ => primeCount t - t / Real.log t - t / Real.log t ^ 2)
    =o[atTop] (fun t => t / Real.log t ^ 2)

private theorem primeCount_natCast (n : ℕ) : primeCount n = Nat.primeCounting n := by
  simp [primeCount]

private theorem primeAt_succ (n : ℕ) : primeAt (n + 1) = Nat.nth Nat.Prime n := by
  simp [primeAt]

private theorem primeCount_nth_nat (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n

private theorem primeCount_primeAt_succ (n : ℕ) : primeCount (primeAt (n + 1)) = (n : ℝ) + 1 := by
  simp only [primeAt_succ, primeCount_natCast, primeCount_nth_nat, Nat.cast_add, Nat.cast_one]

private theorem primesLE_primeAt_succ_sdiff {n : ℕ} (hn : 1 ≤ n) :
    Nat.primesLE (primeAt (n + 1)) \ Nat.primesLE (primeAt n) = {primeAt (n + 1)} := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, primeAt_succ]
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  ext j
  simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hj, hp⟩, hprev⟩
    exact hj.eq_or_lt.resolve_right fun h =>
      hprev ⟨Nat.le_nth_of_lt_nth_succ h hp, hp⟩
  · rintro rfl
    exact ⟨⟨le_rfl, Nat.prime_nth_prime _⟩, fun h => hlt.not_ge h.1⟩

private theorem primeAt_lt_succ {n : ℕ} (hn : 1 ≤ n) : primeAt n < primeAt (n + 1) := by
  rw [primeAt_succ, primeAt]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem theta_primeAt_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (primeAt (n + 1)) - Chebyshev.theta (primeAt n) =
      Real.log (primeAt (n + 1)) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff (Nat.primesLE_mono (primeAt_lt_succ hn).le),
    primesLE_primeAt_succ_sdiff hn, Finset.sum_singleton, add_sub_cancel_right]

private theorem p_two_le (n : ℕ) : 2 ≤ p n := by
  exact_mod_cast (show 2 ≤ primeAt (n + 1) by
    rw [primeAt_succ]
    exact (Nat.prime_nth_prime _).two_le)

private theorem log_p_pos (n : ℕ) : 0 < L n :=
  Real.log_pos (by linarith [p_two_le n])

private theorem denominators_pos {n : ℕ} (hn : 8 ≤ n) :
    0 < primeCount (Real.log n) ∧
    0 < primeCount (primeCount n) ∧
    0 < Real.log (primeAt (n + 1) : ℝ) ∧
    0 < primeCount (primeCount n) * Real.log (primeAt (n + 1) : ℝ) := by
  have hy : 2 ≤ y n := by
    calc
      2 ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ = Real.log 8 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      _ ≤ y n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hyfloor : 2 ≤ ⌊y n⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hq : 0 < primeCount (y n) := by
    unfold primeCount
    exact_mod_cast (Nat.pos_of_ne_zero fun h =>
      (show ¬ ⌊y n⌋₊ ≤ 1 by omega)
        (Nat.primeCounting_eq_zero_iff.mp h))
  have hu : 4 ≤ Nat.primeCounting n :=
    (show 4 ≤ Nat.primeCounting 8 by decide).trans (Nat.monotone_primeCounting hn)
  have hr : 0 < r n := by
    simp only [r, u, primeCount_natCast]
    exact_mod_cast (show 0 < Nat.primeCounting (Nat.primeCounting n) from
      (show 0 < Nat.primeCounting 4 by decide).trans_le (Nat.monotone_primeCounting hu))
  exact ⟨hq, hr, log_p_pos n, mul_pos hr (log_p_pos n)⟩

private theorem theta_primeAt_eq_abel {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (primeAt n) =
      ((n : ℝ) - abelT (primeAt (n + 1))) * Real.log (primeAt (n + 1) : ℝ) := by
  have h := Chebyshev.primeCounting_eq_theta_div_log_add_integral (p_two_le n)
  change primeCount (p n) = _ + abelT (p n) at h
  rw [primeCount_primeAt_succ] at h
  have hθ : Chebyshev.theta (p n) = ((n : ℝ) + 1 - abelT (p n)) * L n := by
    apply (div_eq_iff (log_p_pos n).ne').mp
    linarith
  calc
    Chebyshev.theta (primeAt n) = Chebyshev.theta (p n) - L n := by
      linarith [theta_primeAt_succ_sub hn]
    _ = _ := by rw [hθ]; ring

private theorem E_eq_abel {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    E n x = Real.log (primeAt (n + 1) : ℝ) *
      (primeCount n - abelT (primeAt (n + 1)) -
        primeCount n / primeCount (Real.log n) + x * primeCount (primeCount n)) := by
  rw [E, theta_primeAt_eq_abel hn, k]
  ring

private theorem alpha_eq_abel {n : ℕ} (hn : 8 ≤ n) :
    alpha n = (primeCount n / primeCount (Real.log n) -
      (primeCount n - abelT (primeAt (n + 1)))) / primeCount (primeCount n) := by
  simp only [alpha, E_eq_abel (by omega : 1 ≤ n), zero_mul, add_zero]
  field_simp [(log_p_pos n).ne']
  ring

private def countCoefficient (t : ℝ) : ℝ :=
  (primeCount t - t / Real.log t) / (t / Real.log t ^ 2)

private def integralCoefficient (t : ℝ) : ℝ :=
  (abelT t - t / Real.log t ^ 2) / (t / Real.log t ^ 3)

private def countRatio (t : ℝ) : ℝ := primeCount t * Real.log t / t

private theorem tendsto_countCoefficient (h : PrimeCountTwoTerm) :
    Tendsto countCoefficient atTop (𝓝 1) := by
  have hd := (show _ =o[atTop] _ from h).tendsto_div_nhds_zero
  have ht : Tendsto (fun t : ℝ => (primeCount t - t / Real.log t -
      t / Real.log t ^ 2) / (t / Real.log t ^ 2) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using hd.add_const (1 : ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hs : t / Real.log t ^ 2 ≠ 0 :=
    div_ne_zero (by positivity) (pow_ne_zero _ (Real.log_pos ht).ne')
  rw [countCoefficient, sub_div, div_self hs, sub_add_cancel]

private theorem countRatio_eq {t : ℝ} (ht : 1 < t) :
    countRatio t = 1 + countCoefficient t / Real.log t := by
  have ht0 : t ≠ 0 := by positivity
  have hl := (Real.log_pos ht).ne'
  unfold countRatio countCoefficient
  field_simp
  ring

private theorem tendsto_countRatio (h : PrimeCountTwoTerm) :
    Tendsto countRatio atTop (𝓝 1) := by
  have hd := (tendsto_countCoefficient h).div_atTop Real.tendsto_log_atTop
  have ht : Tendsto (fun t => 1 + countCoefficient t / Real.log t) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hd
  exact ht.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht => (countRatio_eq ht).symm)

private theorem tendsto_cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem tendsto_y : Tendsto y atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_cast

private theorem tendsto_p : Tendsto p atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_cast
  change (n : ℝ) ≤ (primeAt (n + 1) : ℝ)
  exact_mod_cast (show n ≤ primeAt (n + 1) by
    rw [primeAt_succ]
    exact (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))

private theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_p

private theorem tendsto_correction : Tendsto correction atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_y

/-- The normalized prime count evaluated at the next prime, with the endpoint removed. -/
private def nextRatio (n : ℕ) : ℝ := (n : ℝ) * L n / p n

private theorem nextRatio_eq (n : ℕ) : nextRatio n = countRatio (p n) - L n / p n := by
  rw [nextRatio, countRatio, primeCount_primeAt_succ]
  ring

private theorem tendsto_nextRatio (h : PrimeCountTwoTerm) : Tendsto nextRatio atTop (𝓝 1) := by
  have hp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_p
  have ht : Tendsto (fun n => countRatio (p n) - L n / p n) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply, id_eq] using ((tendsto_countRatio h).comp tendsto_p).sub hp
  exact ht.congr (fun _ => (nextRatio_eq _).symm)

private theorem tendsto_y_div_L (h : PrimeCountTwoTerm) :
    Tendsto (fun n => y n / L n) atTop (𝓝 1) := by
  have hw : Tendsto (fun n => Real.log (nextRatio n) / L n) atTop (𝓝 0) :=
    ((tendsto_nextRatio h).log one_ne_zero).div_atTop tendsto_L
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_L
  have ht : Tendsto (fun n => 1 - Real.log (L n) / L n +
      Real.log (nextRatio n) / L n) atTop (𝓝 1) := by
    simpa only [sub_zero, add_zero, Function.comp_apply, id_eq] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hl).add hw
  apply ht.congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (0 : ℝ)] with n hn
  have hL := (log_p_pos n).ne'
  have hp : p n ≠ 0 := by linarith [p_two_le n]
  rw [nextRatio, Real.log_div (mul_ne_zero hn.ne' hL) hp, Real.log_mul hn.ne' hL]
  change 1 - Real.log (L n) / L n + (y n + Real.log (L n) - L n) / L n = _
  field_simp
  ring

private theorem tendsto_L_sub_y_sub_z (h : PrimeCountTwoTerm) :
    Tendsto (fun n => L n - y n - z n) atTop (𝓝 0) := by
  have hw := (tendsto_nextRatio h).log one_ne_zero
  have hi' : Tendsto (fun n => L n / y n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (tendsto_y_div_L h).inv₀ one_ne_zero
  have ht : Tendsto (fun n => Real.log (L n / y n) - Real.log (nextRatio n)) atTop (𝓝 0) := by
    simpa only [Real.log_one, sub_zero] using (hi'.log one_ne_zero).sub hw
  apply ht.congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (0 : ℝ),
    tendsto_y.eventually_gt_atTop (0 : ℝ)] with n hn hy
  have hL := (log_p_pos n).ne'
  have hp : p n ≠ 0 := by linarith [p_two_le n]
  rw [nextRatio, Real.log_div hL hy.ne', Real.log_div (mul_ne_zero hn.ne' hL) hp,
    Real.log_mul hn.ne' hL]
  change Real.log (L n) - z n - (y n + Real.log (L n) - L n) = _
  ring

private def scaled (n : ℕ) (a : ℝ) : ℝ := a * y n ^ 2 / (n : ℝ)

private def TprimeCorrection (n : ℕ) : ℝ :=
  (abelT (p n) * L n / (n : ℝ) - 1) * L n

/-- Subtract the prime-count coefficient from the integral coefficient at the same cutoff. -/
private theorem TprimeCorrection_eq {n : ℕ} (hn : 0 < (n : ℝ)) :
    TprimeCorrection n =
      (integralCoefficient (p n) - countCoefficient (p n) + L n ^ 2 / p n) /
        nextRatio n := by
  have hp : p n ≠ 0 := by linarith [p_two_le n]
  have hl := (log_p_pos n).ne'
  have hi : integralCoefficient (p n) = (abelT (p n) * L n ^ 2 / p n - 1) * L n := by
    change (abelT (p n) - p n / L n ^ 2) / (p n / L n ^ 3) = _
    field_simp
  have hc : countCoefficient (p n) = (countRatio (p n) - 1) * L n := by
    change (primeCount (p n) - p n / L n) / (p n / L n ^ 2) = _
    unfold countRatio
    change _ = (primeCount (p n) * L n / p n - 1) * L n
    field_simp
  rw [hi, hc]
  have hcount : countRatio (p n) = nextRatio n + L n / p n := by
    rw [nextRatio_eq]
    ring
  rw [hcount, TprimeCorrection, nextRatio]
  field_simp
  ring

private theorem tendsto_u : Tendsto u atTop atTop := by
  exact (tendsto_cast.comp Nat.tendsto_primeCounting).congr (fun n => (primeCount_natCast n).symm)

private theorem tendsto_log_u_div_y (hc : PrimeCountTwoTerm) :
    Tendsto (fun n => Real.log (u n) / y n) atTop (𝓝 1) := by
  have hv := ((tendsto_countRatio hc).comp tendsto_cast).log one_ne_zero
  have hw := hv.div_atTop tendsto_y
  have ht : Tendsto (fun n => 1 - correction n + Real.log (countRatio n) / y n)
      atTop (𝓝 1) := by
    simpa only [sub_zero, add_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_correction).add hw
  apply ht.congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (1 : ℝ),
    tendsto_u.eventually_gt_atTop (0 : ℝ)] with n hn hu
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hy := (Real.log_pos hn).ne'
  change 1 - z n / y n + Real.log (u n * y n / (n : ℝ)) / y n = _
  rw [Real.log_div (mul_ne_zero hu.ne' hy) hn0, Real.log_mul hu.ne' hy]
  change 1 - z n / y n + (Real.log (u n) + z n - y n) / y n = _
  field_simp
  ring

private theorem tendsto_scaled_r (hc : PrimeCountTwoTerm) :
    Tendsto (fun n => scaled n (r n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => y n / Real.log (u n)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (tendsto_log_u_div_y hc).inv₀ one_ne_zero
  have ht : Tendsto (fun n : ℕ => countRatio n * (y n / Real.log (u n)) * countRatio (u n))
      atTop (𝓝 1) := by
    simpa only [one_mul, Function.comp_apply] using
      (((tendsto_countRatio hc).comp tendsto_cast).mul hi).mul
        ((tendsto_countRatio hc).comp tendsto_u)
  apply ht.congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (0 : ℝ),
    tendsto_u.eventually_gt_atTop (1 : ℝ)] with n hn hu
  have hl := (Real.log_pos hu).ne'
  unfold countRatio scaled
  change (u n * y n / (n : ℝ)) * (y n / Real.log (u n)) *
    (r n * Real.log (u n) / u n) = r n * y n ^ 2 / (n : ℝ)
  have hu0 : u n ≠ 0 := by positivity
  field_simp

private def countThirdCoefficient (t : ℝ) : ℝ :=
  (primeCount t - t / log t - t / log t ^ 2) / (t / log t ^ 3)

private def normalizedAbelRemainder (t : ℝ) : ℝ :=
  (abelT t - t / log t ^ 2 - 2 * (t / log t ^ 3)) / (t / log t ^ 4)

private theorem tendsto_normalized_coefficient {f g : ℝ → ℝ} {j : ℕ} {c : ℝ}
    (h : (fun t ↦ f t - g t - c * InclusiveAbel.scale j t) =o[atTop]
      InclusiveAbel.scale j) :
    Tendsto (fun t ↦ (f t - g t) / InclusiveAbel.scale j t) atTop (𝓝 c) := by
  have ht := h.tendsto_div_nhds_zero.add_const c
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hs : InclusiveAbel.scale j t ≠ 0 :=
    div_ne_zero (by linarith) (pow_ne_zero _ (log_pos ht).ne')
  field_simp
  ring

private theorem tendsto_countThirdCoefficient :
    Tendsto countThirdCoefficient atTop (𝓝 2) := by
  have h : (fun t ↦ primeCount t - (t / log t + t / log t ^ 2) -
      2 * InclusiveAbel.scale 3 t) =o[atTop] InclusiveAbel.scale 3 := by
    refine InclusiveAbel.primeCount_three_terms.congr_left ?_
    intro t
    simp only [InclusiveAbel.scale, pow_one]
    change primeCount t - (t / log t + t / log t ^ 2 + 2 * (t / log t ^ 3)) = _
    ring
  refine (tendsto_normalized_coefficient h).congr ?_
  intro t
  unfold countThirdCoefficient InclusiveAbel.scale
  ring

private theorem bounded_normalizedAbelRemainder :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖normalizedAbelRemainder t‖) := by
  apply div_isBoundedUnder_of_isBigO (g := InclusiveAbel.scale 4)
  refine InclusiveAbel.T_two_terms_bigO.congr_left ?_
  intro t
  change abelT t - (t / log t ^ 2 + 2 * (t / log t ^ 3)) =
    abelT t - t / log t ^ 2 - 2 * (t / log t ^ 3)
  ring

private theorem primeCount_two_terms : PrimeCountTwoTerm := by
  apply isLittleO_of_tendsto'
  · exact (eventually_gt_atTop (1 : ℝ)).mono fun t ht h ↦
      (div_ne_zero (by linarith) (pow_ne_zero _ (log_pos ht).ne') h).elim
  refine (tendsto_countThirdCoefficient.div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  unfold countThirdCoefficient
  field_simp [(log_pos ht).ne', show t ≠ 0 by linarith]

private theorem countCoefficient_sub_one_eq {t : ℝ} (ht : 1 < t) :
    countCoefficient t - 1 = countThirdCoefficient t / log t := by
  have ht0 : t ≠ 0 := by linarith
  have hl := (log_pos ht).ne'
  unfold countCoefficient countThirdCoefficient
  field_simp

private theorem integralCoefficient_sub_two_eq {t : ℝ} (ht : 1 < t) :
    integralCoefficient t - 2 = normalizedAbelRemainder t / log t := by
  have ht0 : t ≠ 0 := by linarith
  have hl := (log_pos ht).ne'
  unfold integralCoefficient normalizedAbelRemainder
  field_simp

private theorem tendsto_z : Tendsto z atTop atTop :=
  tendsto_log_atTop.comp tendsto_y

private theorem tendsto_zpow_div_y (j : ℕ) :
    Tendsto (fun n ↦ z n ^ j / y n) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := j)).tendsto_div_nhds_zero.comp tendsto_y

private theorem tendsto_zpow_div_L (j : ℕ) :
    Tendsto (fun n ↦ z n ^ j / L n) atTop (𝓝 0) := by
  have ht := (tendsto_zpow_div_y j).mul (tendsto_y_div_L primeCount_two_terms)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_y.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

/-- Logarithm preserves the vanishing of a weighted error near one. -/
private theorem tendsto_weighted_log {f w : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hw : Tendsto (fun n ↦ w n * (f n - 1)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ w n * log (f n)) atTop (𝓝 0) := by
  have h := ((Real.hasDerivAt_log one_ne_zero).isBigO_sub.comp_tendsto hf)
  have h' : (fun n ↦ log (f n)) =O[atTop] (fun n ↦ f n - 1) := by
    simpa only [Function.comp_def, log_one, sub_zero] using h
  exact ((isBigO_refl w atTop).mul h').trans_tendsto hw

private theorem tendsto_mul_zero {f g : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ f n * g n) atTop (𝓝 0) := by
  simpa only [mul_zero] using hf.mul hg

private theorem tendsto_weighted_mul_sub_one {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hwf : Tendsto (fun n ↦ z n * (f n - 1)) atTop (𝓝 0))
    (hwg : Tendsto (fun n ↦ z n * (g n - 1)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z n * (f n * g n - 1)) atTop (𝓝 0) := by
  have ht := (tendsto_mul_zero hf hwg).add hwf
  rw [add_zero] at ht
  exact ht.congr (fun n ↦ by ring)

private theorem tendsto_weighted_inv_sub_one {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hw : Tendsto (fun n ↦ z n * (f n - 1)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z n * ((f n)⁻¹ - 1)) atTop (𝓝 0) := by
  have ht := hw.neg.div hf one_ne_zero
  simp only [neg_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_ne one_ne_zero] with n hn
  change -(z n * (f n - 1)) / f n = _
  field_simp
  ring

private theorem tendsto_z_div_L : Tendsto (fun n ↦ z n / L n) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_zpow_div_L 1

private theorem tendsto_weighted_nextRatio_sub_one :
    Tendsto (fun n ↦ z n * (nextRatio n - 1)) atTop (𝓝 0) := by
  have hcount := tendsto_mul_zero ((tendsto_countCoefficient primeCount_two_terms).comp
    tendsto_p) tendsto_z_div_L
  have hlogsq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_p
  have ht := (hcount.sub (tendsto_z_div_L.mul hlogsq))
  simp only [zero_mul, sub_zero] at ht
  refine ht.congr ?_
  intro n
  rw [nextRatio_eq, countRatio_eq (show 1 < p n by linarith [p_two_le n])]
  change countCoefficient (p n) * (z n / L n) - z n / L n * (L n ^ 2 / p n) = _
  field_simp [(log_p_pos n).ne']
  ring

private theorem tendsto_weighted_y_div_L_sub_one :
    Tendsto (fun n ↦ z n * (y n / L n - 1)) atTop (𝓝 0) := by
  have he := tendsto_mul_zero (tendsto_L_sub_y_sub_z primeCount_two_terms) tendsto_z_div_L
  have ht := ((tendsto_zpow_div_L 2).add he).neg
  simp only [add_zero, neg_zero] at ht
  refine ht.congr ?_
  intro n
  field_simp [(log_p_pos n).ne']
  ring

private theorem tendsto_weighted_L_sub_y_sub_z :
    Tendsto (fun n ↦ z n * (L n - y n - z n)) atTop (𝓝 0) := by
  have hyL := tendsto_y_div_L primeCount_two_terms
  have hLy : Tendsto (fun n ↦ L n / y n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hyL.inv₀ one_ne_zero
  have hwLy : Tendsto (fun n ↦ z n * (L n / y n - 1)) atTop (𝓝 0) := by
    simpa only [inv_div] using tendsto_weighted_inv_sub_one hyL
      tendsto_weighted_y_div_L_sub_one
  have ht := (tendsto_weighted_log hLy hwLy).sub
    (tendsto_weighted_log (tendsto_nextRatio primeCount_two_terms)
      tendsto_weighted_nextRatio_sub_one)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0, tendsto_y.eventually_gt_atTop 0]
    with n hn hy
  have hL := (log_p_pos n).ne'
  have hp : p n ≠ 0 := by linarith [p_two_le n]
  rw [nextRatio, log_div hL hy.ne', log_div (mul_ne_zero hn.ne' hL) hp, log_mul hn.ne' hL]
  change z n * (log (L n) - z n) - z n * (y n + log (L n) - L n) = _
  ring

private theorem tendsto_weighted_L_sub_y_sq_div_L :
    Tendsto (fun n ↦ z n * ((L n - y n) ^ 2 / L n)) atTop (𝓝 0) := by
  have hrel := (tendsto_L_sub_y_sub_z primeCount_two_terms).div_atTop tendsto_z
  have hratio : Tendsto (fun n ↦ (L n - y n) / z n) atTop (𝓝 1) := by
    have ht := hrel.add_const (1 : ℝ)
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_z.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
    ring
  refine (tendsto_mul_zero (hratio.pow 2) (tendsto_zpow_div_L 3)).congr' ?_
  filter_upwards [tendsto_z.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

private theorem tendsto_weighted_TprimeCorrection_sub_one :
    Tendsto (fun n ↦ z n * (TprimeCorrection n - 1)) atTop (𝓝 0) := by
  have hI : Tendsto (fun n ↦ normalizedAbelRemainder (p n) * (z n / L n)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := bounded_normalizedAbelRemainder
    have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n ↦ normalizedAbelRemainder (p n)) :=
      ⟨C, eventually_map.mpr (tendsto_p.eventually (eventually_map.mp hC))⟩
    refine (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded tendsto_z_div_L hb).congr ?_
    intro n
    exact mul_comm _ _
  have hC := tendsto_mul_zero (tendsto_countThirdCoefficient.comp tendsto_p) tendsto_z_div_L
  have hshift := tendsto_z_div_L.mul
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero.comp tendsto_p)
  have ht := (((hI.sub hC).add hshift).sub tendsto_weighted_nextRatio_sub_one).div
    (tendsto_nextRatio primeCount_two_terms) one_ne_zero
  simp only [sub_zero, zero_mul, add_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0] with n hn
  have hp : 1 < p n := by linarith [p_two_le n]
  have hp0 : p n ≠ 0 := by linarith
  have hL := (log_p_pos n).ne'
  have hnext : nextRatio n ≠ 0 := div_ne_zero (mul_ne_zero hn.ne' hL) hp0
  change (normalizedAbelRemainder (p n) * (z n / L n) -
    countThirdCoefficient (p n) * (z n / L n) +
    z n / L n * (L n ^ 3 / p n) - z n * (nextRatio n - 1)) / nextRatio n = _
  have hIeq := integralCoefficient_sub_two_eq hp
  have hCeq := countCoefficient_sub_one_eq hp
  change integralCoefficient (p n) - 2 = normalizedAbelRemainder (p n) / L n at hIeq
  change countCoefficient (p n) - 1 = countThirdCoefficient (p n) / L n at hCeq
  calc
    _ = (z n * (normalizedAbelRemainder (p n) / L n) -
        z n * (countThirdCoefficient (p n) / L n) +
        z n * (L n ^ 2 / p n) - z n * (nextRatio n - 1)) / nextRatio n := by
          field_simp
    _ = _ := by
      rw [← hIeq, ← hCeq, TprimeCorrection_eq hn]
      field_simp
      ring

private theorem tendsto_weighted_scaled_T_sub :
    Tendsto (fun n ↦ z n * (scaled n (abelT (p n)) - (y n + 1 - z n))) atTop (𝓝 0) := by
  have hyL := tendsto_y_div_L primeCount_two_terms
  have hsq := tendsto_weighted_mul_sub_one hyL tendsto_weighted_y_div_L_sub_one
    tendsto_weighted_y_div_L_sub_one
  have hproduct := tendsto_weighted_mul_sub_one (by simpa only [one_pow] using hyL.pow 2)
    (by simpa only [pow_two] using hsq) tendsto_weighted_TprimeCorrection_sub_one
  have ht := (tendsto_weighted_L_sub_y_sub_z.neg.add
    tendsto_weighted_L_sub_y_sq_div_L).add hproduct
  simp only [neg_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0] with n hn
  unfold scaled TprimeCorrection
  field_simp [(log_p_pos n).ne', hn.ne']
  ring

private theorem tendsto_weighted_scaled_u_sub :
    Tendsto (fun n ↦ z n * (scaled n (u n) - (y n + 1))) atTop (𝓝 0) := by
  have ht := tendsto_mul_zero (tendsto_countThirdCoefficient.comp tendsto_cast)
    tendsto_correction
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hy0 := (log_pos hn).ne'
  change countThirdCoefficient n * correction n = _
  unfold scaled countThirdCoefficient correction
  field_simp
  ring

/-- The prime-index and Abel terms leave no contribution at the next logarithmic scale. -/
private theorem tendsto_weighted_scaled_u_sub_T :
    Tendsto (fun n ↦ z n * (scaled n (u n - abelT (p n)) - z n)) atTop (𝓝 0) := by
  have ht := tendsto_weighted_scaled_u_sub.sub tendsto_weighted_scaled_T_sub
  rw [sub_zero] at ht
  apply ht.congr
  intro n
  unfold scaled
  ring

/-- The third counting term at the logarithmic cutoff determines the coefficient. -/
private theorem tendsto_weighted_scaled_q_sub :
    Tendsto (fun n ↦ z n * (scaled n (q n) - (z n - 1))) atTop (𝓝 (-1)) := by
  have hc := tendsto_countCoefficient primeCount_two_terms
  have hF := tendsto_countRatio primeCount_two_terms
  have hnum := ((tendsto_mul_zero (hc.comp tendsto_cast) (tendsto_zpow_div_y 2)).add
    (hc.comp tendsto_y)).sub (tendsto_countThirdCoefficient.comp tendsto_y)
  have ht := hnum.div (hF.comp tendsto_y) one_ne_zero
  simp only [zero_add, div_one, show (1 : ℝ) - 2 = -1 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (8 : ℕ), tendsto_cast.eventually_gt_atTop 1,
    tendsto_y.eventually_gt_atTop 1] with n h8 hn hy
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hy0 : y n ≠ 0 := by positivity
  have hz := (log_pos hy).ne'
  have hcount := (denominators_pos h8).1.ne'
  have hratio : countRatio (y n) ≠ 0 := div_ne_zero (mul_ne_zero hcount hz) hy0
  have hq : scaled n (q n) = z n * countRatio n / countRatio (y n) := by
    unfold scaled countRatio
    change u n / primeCount (y n) * y n ^ 2 / (n : ℝ) =
      z n * (u n * y n / (n : ℝ)) / (primeCount (y n) * z n / y n)
    field_simp
  have hD := (eq_div_iff hz).mp (countCoefficient_sub_one_eq hy)
  change (countCoefficient n * (z n ^ 2 / y n) + countCoefficient (y n) -
    countThirdCoefficient (y n)) / countRatio (y n) = _
  rw [hq, ← hD, countRatio_eq hn, countRatio_eq hy]
  have hden : 1 + countCoefficient (y n) / z n ≠ 0 := countRatio_eq hy ▸ hratio
  have hden' : z n + countCoefficient (y n) ≠ 0 := by
    intro he
    apply hden
    have hC : countCoefficient (y n) = -z n := by linarith
    rw [hC, neg_div, div_self hz, add_neg_cancel]
  field_simp
  ring

private theorem tendsto_weighted_countRatio_sub_one {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hw : Tendsto (fun n ↦ z n / log (f n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z n * (countRatio (f n) - 1)) atTop (𝓝 0) := by
  refine (tendsto_mul_zero ((tendsto_countCoefficient primeCount_two_terms).comp hf) hw).congr' ?_
  filter_upwards [hf.eventually_gt_atTop 1] with n hn
  change countCoefficient (f n) * (z n / log (f n)) = _
  rw [countRatio_eq hn, add_sub_cancel_left]
  ring

private theorem tendsto_weighted_log_u_div_y_sub_one :
    Tendsto (fun n ↦ z n * (log (u n) / y n - 1)) atTop (𝓝 0) := by
  have hlog := ((tendsto_countRatio primeCount_two_terms).comp tendsto_cast).log one_ne_zero
  have ht := (tendsto_zpow_div_y 2).neg.add
    (tendsto_mul_zero hlog tendsto_correction)
  simp only [neg_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 1, tendsto_u.eventually_gt_atTop 0]
    with n hn hu
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hy := (log_pos hn).ne'
  change -(z n ^ 2 / y n) + log (u n * y n / (n : ℝ)) * (z n / y n) = _
  rw [log_div (mul_ne_zero hu.ne' hy) hn0, log_mul hu.ne' hy]
  change -(z n ^ 2 / y n) + (log (u n) + z n - y n) * (z n / y n) = _
  field_simp [hy]
  ring

private theorem tendsto_weighted_scaled_r_sub_one :
    Tendsto (fun n ↦ z n * (scaled n (r n) - 1)) atTop (𝓝 0) := by
  have hv := tendsto_log_u_div_y primeCount_two_terms
  have hi : Tendsto (fun n ↦ y n / log (u n)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hv.inv₀ one_ne_zero
  have hwi : Tendsto (fun n ↦ z n * (y n / log (u n) - 1)) atTop (𝓝 0) := by
    simpa only [inv_div] using tendsto_weighted_inv_sub_one hv
      tendsto_weighted_log_u_div_y_sub_one
  have hwv : Tendsto (fun n ↦ z n / log (u n)) atTop (𝓝 0) := by
    have ht := tendsto_correction.mul hi
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_y.eventually_gt_atTop 0] with n hn
    change z n / y n * (y n / log (u n)) = _
    calc
      _ = (z n / y n * y n) / log (u n) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn.ne']
  have hf := (tendsto_countRatio primeCount_two_terms).comp tendsto_cast
  have hwf := tendsto_weighted_countRatio_sub_one tendsto_cast tendsto_correction
  have hwu := tendsto_weighted_countRatio_sub_one tendsto_u hwv
  have ht := tendsto_weighted_mul_sub_one (by simpa only [mul_one] using hf.mul hi)
    (tendsto_weighted_mul_sub_one hf hwf hwi) hwu
  refine ht.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0, tendsto_u.eventually_gt_atTop 1]
    with n hn hu
  have hv0 := (log_pos hu).ne'
  have hu0 : u n ≠ 0 := by linarith
  unfold countRatio scaled
  change z n * (u n * y n / (n : ℝ) * (y n / log (u n)) *
    (r n * log (u n) / u n) - 1) = _
  field_simp

/-- Next-order limit for the exact paper threshold, using unconditional MediumPNT. -/
theorem tendsto_log_log_mul_alpha_add_one :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) * (alpha n + 1)) atTop (𝓝 (-1)) := by
  have hnum := (tendsto_weighted_scaled_q_sub.sub tendsto_weighted_scaled_u_sub_T).add
    tendsto_weighted_scaled_r_sub_one
  have ht := hnum.div (tendsto_scaled_r primeCount_two_terms) one_ne_zero
  simp only [sub_zero, add_zero, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (8 : ℕ), tendsto_cast.eventually_gt_atTop 1]
    with n h8 hn
  have hy := (log_pos hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hr : r n ≠ 0 := (denominators_pos h8).2.1.ne'
  rw [alpha_eq_abel h8]
  change (z n * (scaled n (q n) - (z n - 1)) -
    z n * (scaled n (u n - abelT (p n)) - z n) +
    z n * (scaled n (r n) - 1)) / scaled n (r n) =
      z n * ((q n - (u n - abelT (p n))) / r n + 1)
  unfold scaled
  field_simp
  ring

private theorem eventually_alpha_lt_neg_one : ∀ᶠ n in atTop, alpha n < -1 := by
  have hneg := tendsto_log_log_mul_alpha_add_one.eventually_lt_const (show (-1 : ℝ) < 0 by norm_num)
  filter_upwards [hneg, tendsto_z.eventually_gt_atTop 0] with n hnegative hz
  have h : alpha n + 1 < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg hz.le h)) hnegative
  linarith

private theorem tendsto_alpha_neg_one : Tendsto alpha atTop (𝓝 (-1)) := by
  have ht := (tendsto_log_log_mul_alpha_add_one.div_atTop tendsto_z).sub_const (1 : ℝ)
  rw [zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_z.eventually_gt_atTop 0] with n hn
  change z n * (alpha n + 1) / z n - 1 = _
  rw [mul_div_cancel_left₀ _ hn.ne', add_sub_cancel_right]

/-- Every sufficiently late integer tail is strictly below its supremum, minus one. -/
theorem exists_cutoff_strict_and_supremum :
    ∃ m₀ : ℕ, 8 ≤ m₀ ∧ ∀ m ≥ m₀,
      alpha m < -1 ∧ A m = -1 ∧ ∀ n ≥ m, alpha n < A m := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp eventually_alpha_lt_neg_one
  refine ⟨max 8 M, le_max_left _ _, ?_⟩
  intro m hm
  have hmM := (le_max_right 8 M).trans hm
  have htail : ∀ n ≥ m, alpha n < -1 := fun n hn ↦ hM n (hmM.trans hn)
  have hupper : ∀ a ∈ alpha '' Ici m, a ≤ -1 := by
    rintro _ ⟨n, hn, rfl⟩
    exact (htail n (mem_Ici.mp hn)).le
  have hsup : A m = -1 := by
    refine le_antisymm (csSup_le ⟨alpha m, mem_image_of_mem _ (mem_Ici.mpr le_rfl)⟩ hupper) ?_
    apply le_of_tendsto tendsto_alpha_neg_one
    filter_upwards [eventually_ge_atTop m] with n hn
    exact le_csSup ⟨-1, hupper⟩ (mem_image_of_mem _ (mem_Ici.mpr hn))
  exact ⟨htail m le_rfl, hsup, fun n hn ↦ hsup.symm ▸ htail n hn⟩

end
end MarquesTrojovskyBonseThreshold
