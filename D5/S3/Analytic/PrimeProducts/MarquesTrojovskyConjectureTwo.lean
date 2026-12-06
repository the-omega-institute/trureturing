/- GID: D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo
   generality: I
   mirror-B: D5/B/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.claim; result=D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.printedConjecture_refuted; claim=D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.claim
   digest: Inclusive prime counting gives limit minus one for the tail thresholds in Marques–Trojovský Conjecture 2. -/

import D5.S3.Zeros.GRH
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld

/-!
# Marques–Trojovský Conjecture 2

The source is arXiv:2511.13691v1, equations (6.1)–(6.4) and §8, Conjecture 2.
The frozen `riemannHypothesis` supplies the RH parameter of the Schoenfeld
bound for psi. The psi–theta comparison and the inclusive Abel identity
give the two expansions used in the cancellation at the exact next prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Asymptotics Filter MeasureTheory Set
open Real
open scoped Topology

namespace MarquesConjectureTwo.InclusiveAbel

/-- The comparison scale for the (j)-th logarithmic term. -/
private noncomputable def scale (j : ℕ) (x : ℝ) : ℝ := x / log x ^ j

/-- The logarithmic integral with lower endpoint 2. -/
private noncomputable def J (j : ℕ) (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t ^ j

/-- The real-valued count of primes at most the real cutoff. -/
private noncomputable def inclusivePrimeCount (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The integral term in the inclusive prime-counting identity. -/
private noncomputable def T (x : ℝ) : ℝ := ∫ t in 2..x, Chebyshev.theta t / (t * log t ^ 2)

private theorem primeCount_eq {x : ℝ} (hx : 2 ≤ x) :
    inclusivePrimeCount x = Chebyshev.theta x / log x + T x :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

private theorem continuousAt_inv_log_pow (j : ℕ) {x : ℝ} (hx : 1 < x) :
    ContinuousAt (fun t ↦ 1 / log t ^ j) x := by
  have hx0 : x ≠ 0 := by linarith
  exact continuousAt_const.div ((continuousAt_log hx0).pow j) (pow_ne_zero _ (log_pos hx).ne')

private theorem intervalIntegrable_inv_log_pow (j : ℕ) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / log t ^ j) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact (continuousAt_inv_log_pow j (ha.trans_le ht.1)).continuousWithinAt

private theorem hasDerivAt_scale (j : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (scale j) (1 / log x ^ j - (j : ℝ) * (1 / log x ^ (j + 1))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl := (log_pos hx).ne'
  cases j with
  | zero =>
    have he : scale 0 = id := by ext t; simp [scale]
    simpa [he] using hasDerivAt_id x
  | succ j =>
    have hd := (hasDerivAt_id x).div ((hasDerivAt_log hx0).pow (j + 1)) (pow_ne_zero _ hl)
    convert hd using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp

private theorem J_eq (j : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    J j x = scale j x - scale j 2 + (j : ℝ) * J (j + 1) x := by
  have hj := intervalIntegrable_inv_log_pow j (by norm_num : (1 : ℝ) < 2) hx
  have hk := intervalIntegrable_inv_log_pow (j + 1) (by norm_num : (1 : ℝ) < 2) hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := scale j)
    (fun t ht ↦ hasDerivAt_scale j (by rw [uIcc_of_le hx] at ht; linarith [ht.1]))
    (hj.sub (hk.const_mul (j : ℝ)))
  rw [intervalIntegral.integral_sub hj (hk.const_mul (j : ℝ)),
    intervalIntegral.integral_const_mul] at hFTC
  unfold J
  linarith

private theorem log_pow_isLittleO_sqrt (j : ℕ) :
    (fun x : ℝ ↦ log x ^ j) =o[atTop] Real.sqrt := by
  change (fun x : ℝ ↦ log x ^ j) =o[atTop] (fun x ↦ √x)
  simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using
    isLittleO_log_rpow_rpow_atTop (s := 1 / 2) (j : ℝ) (by norm_num)

private theorem sqrt_isLittleO_scale (j : ℕ) : Real.sqrt =o[atTop] scale j := by
  have hz : ∀ᶠ x : ℝ in atTop, log x ^ j ≠ 0 :=
    (eventually_gt_atTop 1).mono fun _ hx ↦ pow_ne_zero _ (log_pos hx).ne'
  apply (isLittleO_mul_iff_isLittleO_div hz).mp
  have h := (log_pow_isLittleO_sqrt j).mul_isBigO (isBigO_refl Real.sqrt atTop)
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact Real.mul_self_sqrt hx

private theorem const_isLittleO_scale (j : ℕ) (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] scale j := by
  have h : (fun _ : ℝ ↦ c) =o[atTop] Real.sqrt := by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      using Real.tendsto_sqrt_atTop
  exact h.trans (sqrt_isLittleO_scale j)

private theorem scale_succ_isLittleO (j : ℕ) : scale (j + 1) =o[atTop] scale j := by
  have he : ∀ᶠ x : ℝ in atTop, x > 1 := eventually_gt_atTop 1
  refine (isLittleO_iff_tendsto' (he.mono fun x hx ↦ ?_)).mpr ?_
  · exact fun h ↦ False.elim ((div_ne_zero (by linarith) (pow_ne_zero _ (log_pos hx).ne')) h)
  refine Real.tendsto_log_atTop.inv_tendsto_atTop.congr' ?_
  filter_upwards [he] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hxL := (log_pos hx).ne'
  simp only [scale, pow_succ]
  field_simp
  exact inv_mul_cancel₀ hxL

/-- Splitting at `√x` gives a bound valid for every natural exponent. -/
private theorem J_le (j : ℕ) {x : ℝ} (hx : 4 ≤ x) :
    J j x ≤ √x / log 2 ^ j + (2 : ℝ) ^ j * scale j x := by
  have hs : 2 ≤ √x := by
    calc 2 = √(4 : ℝ) := by rw [← Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]; norm_num
         _ ≤ √x := Real.sqrt_le_sqrt hx
  have hsx : √x ≤ x := by
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
  have integral_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, 1 / log t ^ j) ≤ b / log a ^ j := by
    have hlog : 0 < log a := log_pos (by linarith)
    calc
      (∫ t in a..b, 1 / log t ^ j) ≤ ∫ _ in a..b, 1 / log a ^ j := by
        apply intervalIntegral.integral_mono_on hab
          (intervalIntegrable_inv_log_pow j (by linarith) hab) intervalIntegrable_const
        intro t ht
        have hlat := Real.log_le_log (by linarith : 0 < a) ht.1
        gcongr
      _ ≤ b / log a ^ j := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [mul_one_div]
        gcongr
        linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log_pow j (by norm_num : (1 : ℝ) < 2) hs)
    (intervalIntegrable_inv_log_pow j (show 1 < √x by linarith) hsx)
  calc
    J j x ≤ √x / log 2 ^ j + x / log (√x) ^ j := by
      unfold J
      rw [← hsplit]
      exact add_le_add (integral_le le_rfl hs) (integral_le hs hsx)
    _ = _ := by
      rw [Real.log_sqrt (by linarith), div_pow, scale, div_div_eq_mul_div]
      ring

private theorem J_isBigO (j : ℕ) : J j =O[atTop] scale j := by
  have hbound : J j =O[atTop] (fun x ↦ (log 2 ^ j)⁻¹ * √x + (2 : ℝ) ^ j * scale j x) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop 4] with x hx
    have hn : 0 ≤ J j x :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht ↦ div_nonneg zero_le_one (pow_nonneg (log_pos (by linarith [ht.1])).le _))
    calc
      ‖J j x‖ = J j x := Real.norm_of_nonneg hn
      _ ≤ (log 2 ^ j)⁻¹ * √x + (2 : ℝ) ^ j * scale j x := by
        simpa only [div_eq_mul_inv, mul_comm (√x)] using J_le j hx
      _ ≤ _ := le_abs_self _
  exact hbound.trans
    (((sqrt_isLittleO_scale j).isBigO.const_mul_left _).add (isBigO_const_mul_self _ _ _))

private theorem J_one_term (j : ℕ) :
    (fun x ↦ J j x - scale j x) =o[atTop] scale j := by
  have hnext := (J_isBigO (j + 1)).trans_isLittleO (scale_succ_isLittleO j)
  have hbase := const_isLittleO_scale j (scale j 2)
  refine ((hnext.const_mul_left (j : ℝ)).sub hbase).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [J_eq j hx]
  ring

private theorem J_two_terms (j : ℕ) :
    (fun x ↦ J j x - (scale j x + (j : ℝ) * scale (j + 1) x))
      =o[atTop] scale (j + 1) := by
  have hbase := const_isLittleO_scale (j + 1) (scale j 2)
  refine (((J_one_term (j + 1)).const_mul_left (j : ℝ)).sub hbase).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [J_eq j hx]
  ring

/-- Integration preserves little-o relative to a logarithmic kernel on `[2,∞)`. -/
private theorem integral_isLittleO_scale {f : ℝ → ℝ} (j : ℕ)
    (hf : ∀ x ≥ 2, IntervalIntegrable f volume 2 x)
    (ho : f =o[atTop] (fun t ↦ 1 / log t ^ j)) :
    (fun x ↦ ∫ t in 2..x, f t) =o[atTop] scale j := by
  obtain ⟨C, hC, hJ⟩ := (J_isBigO j).exists_pos
  rw [isLittleO_iff]
  intro ε hε
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (ho.bound hδ))
  have ha2 : 2 ≤ a := (ha a le_rfl).1
  have hprefix := (const_isLittleO_scale j (∫ t in 2..a, f t)).bound (show 0 < ε / 2 by positivity)
  filter_upwards [eventually_ge_atTop a, hJ.bound, hprefix] with x hx hJx hprefixx
  have hx2 := ha2.trans hx
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hfa : IntervalIntegrable f volume a x := (hf a ha2).symm.trans (hf x hx2)
  have hka := intervalIntegrable_inv_log_pow j (h2.trans_le ha2) hx
  have hkb := intervalIntegrable_inv_log_pow j h2 ha2
  have nonneg_kernel : ∀ t ∈ Icc (2 : ℝ) x, 0 ≤ 1 / log t ^ j :=
    fun t ht ↦ div_nonneg zero_le_one (pow_nonneg (log_pos (h2.trans_le ht.1)).le _)
  have hJa : 0 ≤ J j a := intervalIntegral.integral_nonneg ha2
    (fun t ht ↦ nonneg_kernel t ⟨ht.1, ht.2.trans hx⟩)
  have hJx0 : 0 ≤ J j x := intervalIntegral.integral_nonneg hx2 nonneg_kernel
  have htailx : ‖∫ t in a..x, f t‖ ≤ δ * ‖J j x‖ := by
    calc
      ‖∫ t in a..x, f t‖ ≤ ∫ t in a..x, ‖f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in a..x, δ * (1 / log t ^ j) := by
        apply intervalIntegral.integral_mono_on hx hfa.norm (hka.const_mul δ)
        intro t ht
        have ht2 := ha2.trans ht.1
        simpa only [Real.norm_of_nonneg (nonneg_kernel t ⟨ht2, ht.2⟩)] using (ha t ht.1).2
      _ ≤ δ * ‖J j x‖ := by
        rw [intervalIntegral.integral_const_mul, Real.norm_of_nonneg hJx0]
        apply mul_le_mul_of_nonneg_left _ hδ.le
        have hs := intervalIntegral.integral_add_adjacent_intervals hkb hka
        change J j a + _ = J j x at hs
        linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf a ha2) hfa]
  calc
    ‖(∫ t in 2..a, f t) + ∫ t in a..x, f t‖
      ≤ ‖∫ t in 2..a, f t‖ + ‖∫ t in a..x, f t‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖scale j x‖ + δ * (C * ‖scale j x‖) :=
      add_le_add hprefixx (htailx.trans (mul_le_mul_of_nonneg_left hJx hδ.le))
    _ = ε * ‖scale j x‖ := by
      have heq : δ * C = ε / 2 := by dsimp [δ]; field_simp
      rw [← mul_assoc, heq, ← add_mul]
      ring

private theorem theta_integrand_error
    (hθ : (fun t ↦ Chebyshev.theta t - t) =o[atTop] scale 1) :
    (fun t ↦ Chebyshev.theta t / (t * log t ^ 2) - 1 / log t ^ 2)
      =o[atTop] (fun t ↦ 1 / log t ^ 3) := by
  have h := hθ.mul_isBigO (isBigO_refl (fun t : ℝ ↦ (t * log t ^ 2)⁻¹) atTop)
  have he := eventually_gt_atTop (1 : ℝ)
  refine h.congr' ?_ ?_
  · filter_upwards [he] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hl := (log_pos ht).ne'
    field_simp
  · filter_upwards [he] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hl := (log_pos ht).ne'
    simp only [scale, pow_one]
    field_simp

private theorem T_sub_J_isLittleO
    (hθ : (fun t ↦ Chebyshev.theta t - t) =o[atTop] scale 1) :
    (fun x ↦ T x - J 2 x) =o[atTop] scale 3 := by
  have hlocal (x : ℝ) (hx : 2 ≤ x) :
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hlog (x : ℝ) (hx : 2 ≤ x) :=
    intervalIntegrable_inv_log_pow 2 (by norm_num : (1 : ℝ) < 2) hx
  refine (integral_isLittleO_scale 3 (fun x hx ↦ (hlocal x hx).sub (hlog x hx))
    (theta_integrand_error hθ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact intervalIntegral.integral_sub (hlocal x hx) (hlog x hx)

private theorem T_two_terms_of_theta
    (hθ : (fun t ↦ Chebyshev.theta t - t) =o[atTop] scale 1) :
    (fun x ↦ T x - (scale 2 x + 2 * scale 3 x)) =o[atTop] scale 3 := by
  refine ((T_sub_J_isLittleO hθ).add (J_two_terms 2)).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x ↦ by push_cast; ring

private theorem primeCount_two_terms_of_theta
    (hθ : (fun t ↦ Chebyshev.theta t - t) =o[atTop] scale 1) :
    (fun x ↦ inclusivePrimeCount x - (scale 1 x + scale 2 x)) =o[atTop] scale 2 := by
  have htheta : (fun x ↦ Chebyshev.theta x / log x - scale 1 x) =o[atTop] scale 2 := by
    refine (hθ.mul_isBigO (isBigO_refl (fun x : ℝ ↦ (log x)⁻¹) atTop)).congr' ?_ ?_
    · exact Eventually.of_forall fun x ↦ by simp only [scale, pow_one, div_eq_mul_inv]; ring
    · exact Eventually.of_forall fun x ↦ by simp only [scale, pow_one, div_eq_mul_inv]; ring
  have hT := ((T_sub_J_isLittleO hθ).trans (scale_succ_isLittleO 2)).add (J_one_term 2)
  refine (htheta.add hT).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [primeCount_eq hx]
  ring

/-- The pinned psi–theta bound transfers the Schoenfeld estimate to the theta scale. -/
private theorem theta_sub_self_of_psi_bound
    (hψ : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤ (7 / 8 : ℝ) * √x * log x ^ 2) :
    (fun x ↦ Chebyshev.theta x - x) =o[atTop] scale 1 := by
  have hs : (fun x : ℝ ↦ √x * log x ^ 2) =o[atTop] scale 1 := by
    have he := eventually_gt_atTop (1 : ℝ)
    refine (isLittleO_iff_tendsto' (he.mono fun x hx ↦ ?_)).mpr ?_
    · exact fun hz ↦ False.elim ((div_ne_zero (by linarith) (pow_ne_zero _ (log_pos hx).ne')) hz)
    refine (log_pow_isLittleO_sqrt 3).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [he] with x hx
    have hxp : 0 < x := by linarith
    have hl := (log_pos hx).ne'
    have hs0 := (Real.sqrt_pos.2 hxp).ne'
    calc
      log x ^ 3 / √x = (√x * log x ^ 2) / ((√x * √x) / log x) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hxp.le]; simp [scale]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 3 ?_) hs
  filter_upwards [eventually_gt_atTop (1 : ℝ), hψ, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hψx hxL
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg _))]
  have hL : log x ≤ log x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxL) (log_pos hx).le]
  calc
    |Chebyshev.theta x - x| =
        |(Chebyshev.theta x - Chebyshev.psi x) + (Chebyshev.psi x - x)| := by ring_nf
    _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_add_le _ _
    _ ≤ 2 * √x * log x + (7 / 8 : ℝ) * √x * log x ^ 2 := by
      rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x)]
      exact add_le_add (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx.le) hψx
    _ ≤ 3 * (√x * log x ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * √x by positivity)
      nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg (log x))]

private theorem theta_sub_self_of_riemannHypothesis (hRH : RiemannHypothesis) :
    (fun x ↦ Chebyshev.theta x - x) =o[atTop] scale 1 := by
  apply theta_sub_self_of_psi_bound
  filter_upwards [eventually_ge_atTop (5000 : ℝ)] with x hx
  exact ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le
    hRH hx

/-- Frozen classical RH supplies the hypothesis of Schoenfeld's psi estimate. -/
private theorem theta_sub_self :
    (fun x ↦ Chebyshev.theta x - x) =o[atTop] scale 1 :=
  theta_sub_self_of_riemannHypothesis riemannHypothesis

private theorem primeCount_two_terms :
    (fun x ↦ inclusivePrimeCount x - (scale 1 x + scale 2 x)) =o[atTop] scale 2 :=
  primeCount_two_terms_of_theta theta_sub_self

private theorem T_two_terms :
    (fun x ↦ T x - (scale 2 x + 2 * scale 3 x)) =o[atTop] scale 3 :=
  T_two_terms_of_theta theta_sub_self

end MarquesConjectureTwo.InclusiveAbel

open Filter Asymptotics
open scoped Topology

namespace MarquesConjectureTwo

noncomputable section

/-- Inclusive prime count at a real cutoff. -/
def primeCount (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

/-- The one-based prime index, used for positive indices. -/
def primeAt (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- The integral in the inclusive Abel summation formula for the prime count. -/
private def abelT (t : ℝ) : ℝ :=
  ∫ s in 2..t, Chebyshev.theta s / (s * Real.log s ^ 2)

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

def correction (m : ℕ) : ℝ := z m / y m

/-- Marques–Trojovský, arXiv:2511.13691v1, Conjecture 2. -/
def claim : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ e : ℕ → ℝ, e =o[atTop] correction ∧
    ∀ᶠ m in atTop, A m = -2 + κ * correction m + e m

private def PrimeCountTwoTerm : Prop :=
  (fun t : ℝ => primeCount t - t / Real.log t - t / Real.log t ^ 2)
    =o[atTop] (fun t => t / Real.log t ^ 2)

private def AbelTTwoTerm : Prop :=
  (fun t : ℝ => abelT t - t / Real.log t ^ 2 - 2 * (t / Real.log t ^ 3))
    =o[atTop] (fun t => t / Real.log t ^ 3)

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
  have h := InclusiveAbel.primeCount_eq (p_two_le n)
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

private theorem tendsto_integralCoefficient (h : AbelTTwoTerm) :
    Tendsto integralCoefficient atTop (𝓝 2) := by
  have hd := (show _ =o[atTop] _ from h).tendsto_div_nhds_zero
  have ht : Tendsto (fun t : ℝ => (abelT t - t / Real.log t ^ 2 -
      2 * (t / Real.log t ^ 3)) / (t / Real.log t ^ 3) + 2) atTop (𝓝 2) := by
    simpa only [zero_add] using hd.add_const (2 : ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hs : t / Real.log t ^ 3 ≠ 0 :=
    div_ne_zero (by positivity) (pow_ne_zero _ (Real.log_pos ht).ne')
  rw [integralCoefficient, sub_div, mul_div_assoc, div_self hs, mul_one, sub_add_cancel]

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

private theorem tendsto_zsq_div_y :
    Tendsto (fun n => z n ^ 2 / y n) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_y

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

private theorem tendsto_TprimeCorrection (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) :
    Tendsto TprimeCorrection atTop (𝓝 1) := by
  have hp := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_p
  have hd := ((tendsto_integralCoefficient hT).comp tendsto_p).sub
    ((tendsto_countCoefficient hc).comp tendsto_p)
  have ht : Tendsto (fun n =>
      (integralCoefficient (p n) - countCoefficient (p n) + L n ^ 2 / p n) /
        nextRatio n) atTop (𝓝 1) := by
    simpa [Function.comp_apply, Pi.div_def, show (2 : ℝ) - 1 = 1 by norm_num] using
      (hd.add hp).div (tendsto_nextRatio hc) one_ne_zero
  exact ht.congr' ((tendsto_cast.eventually_gt_atTop (0 : ℝ)).mono fun _ hn =>
    (TprimeCorrection_eq hn).symm)

private theorem tendsto_L_sub_y_sq_div_L (hc : PrimeCountTwoTerm) :
    Tendsto (fun n => (L n - y n) ^ 2 / L n) atTop (𝓝 0) := by
  have hd := tendsto_L_sub_y_sub_z hc
  have hz₁ : Tendsto (fun n => z n / L n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => correction n * (y n / L n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_correction.mul (tendsto_y_div_L hc)
    apply ht.congr'
    filter_upwards [tendsto_y.eventually_gt_atTop (0 : ℝ)] with n hn
    change z n / y n * (y n / L n) = _
    have hl := (log_p_pos n).ne'
    field_simp
  have hz₂ : Tendsto (fun n => z n ^ 2 / L n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (z n ^ 2 / y n) * (y n / L n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_zsq_div_y.mul (tendsto_y_div_L hc)
    apply ht.congr'
    filter_upwards [tendsto_y.eventually_gt_atTop (0 : ℝ)] with n hn
    have hl := (log_p_pos n).ne'
    field_simp
  have ht : Tendsto (fun n => z n ^ 2 / L n + 2 * (z n / L n) * (L n - y n - z n) +
      (L n - y n - z n) ^ 2 / L n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hz₂.add ((hz₁.const_mul 2).mul hd)).add ((hd.pow 2).div_atTop tendsto_L)
  apply ht.congr
  intro n
  have hl := (log_p_pos n).ne'
  field_simp
  ring

private theorem tendsto_scaled_abelT_sub (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) :
    Tendsto (fun n => scaled n (abelT (p n)) - (y n + 1 - z n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => -(L n - y n - z n) + (L n - y n) ^ 2 / L n +
      ((y n / L n) ^ 2 * TprimeCorrection n - 1)) atTop (𝓝 0) := by
    simpa only [neg_zero, add_zero, one_pow, one_mul, sub_self] using
      ((tendsto_L_sub_y_sub_z hc).neg.add (tendsto_L_sub_y_sq_div_L hc)).add
        ((((tendsto_y_div_L hc).pow 2).mul (tendsto_TprimeCorrection hc hT)).sub_const (1 : ℝ))
  apply ht.congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (0 : ℝ)] with n hn
  have hl := (log_p_pos n).ne'
  unfold scaled TprimeCorrection
  field_simp
  ring

private theorem tendsto_scaled_u_sub (hc : PrimeCountTwoTerm) :
    Tendsto (fun n => scaled n (u n) - y n) atTop (𝓝 1) := by
  apply ((tendsto_countCoefficient hc).comp tendsto_cast).congr'
  filter_upwards [tendsto_cast.eventually_gt_atTop (1 : ℝ)] with n hn
  change (u n - (n : ℝ) / y n) / ((n : ℝ) / y n ^ 2) = scaled n (u n) - y n
  have hy := (Real.log_pos hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold scaled
  field_simp

/-- Both the leading log and the constant term cancel in the scaled difference. -/
private theorem tendsto_scaled_u_sub_T_sub_z (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) :
    Tendsto (fun n => scaled n (u n - abelT (p n)) - z n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (scaled n (u n) - y n) -
      (scaled n (abelT (p n)) - (y n + 1 - z n)) - 1) atTop (𝓝 0) := by
    simpa only [sub_zero, sub_self] using
      ((tendsto_scaled_u_sub hc).sub (tendsto_scaled_abelT_sub hc hT)).sub_const (1 : ℝ)
  apply ht.congr
  intro n
  unfold scaled
  rw [sub_mul, sub_div]
  ring

private theorem tendsto_scaled_q_sub_z (hc : PrimeCountTwoTerm) :
    Tendsto (fun n => scaled n (q n) - z n) atTop (𝓝 (-1)) := by
  have htop := (tendsto_correction.mul ((tendsto_countCoefficient hc).comp tendsto_cast)).sub
    ((tendsto_countCoefficient hc).comp tendsto_y)
  have ht : Tendsto (fun n =>
      (correction n * countCoefficient n - countCoefficient (y n)) /
        countRatio (y n)) atTop (𝓝 (-1)) := by
    simpa only [zero_mul, zero_sub, div_one, Pi.div_def, Function.comp_apply] using
      htop.div ((tendsto_countRatio hc).comp tendsto_y) one_ne_zero
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (8 : ℕ), tendsto_cast.eventually_gt_atTop (1 : ℝ),
    tendsto_y.eventually_gt_atTop (1 : ℝ)] with n h8 hn hy
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hy0 : y n ≠ 0 := by positivity
  have hz0 := (Real.log_pos hy).ne'
  have hcount0 := (denominators_pos h8).1.ne'
  have hratio : countRatio (y n) ≠ 0 :=
    div_ne_zero (mul_ne_zero hcount0 hz0) hy0
  calc
    _ = z n * countRatio n / countRatio (y n) - z n := by
      have hz : 1 + countCoefficient (y n) / z n ≠ 0 := countRatio_eq hy ▸ hratio
      rw [countRatio_eq hn, countRatio_eq hy]
      have hden : z n + countCoefficient (y n) ≠ 0 := by
        intro hzero
        apply hz
        have heq : countCoefficient (y n) = -z n := by linarith
        rw [heq, neg_div, div_self hz0, add_neg_cancel]
      unfold correction
      field_simp
      ring
    _ = _ := by
      unfold countRatio scaled
      change z n * (u n * y n / (n : ℝ)) / (primeCount (y n) * z n / y n) - z n =
        u n / primeCount (y n) * y n ^ 2 / (n : ℝ) - z n
      field_simp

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

private theorem tendsto_alpha (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) :
    Tendsto alpha atTop (𝓝 (-1)) := by
  have hn := (tendsto_scaled_q_sub_z hc).sub (tendsto_scaled_u_sub_T_sub_z hc hT)
  have ht : Tendsto (fun n =>
      ((scaled n (q n) - z n) - (scaled n (u n - abelT (p n)) - z n)) /
        scaled n (r n)) atTop (𝓝 (-1)) := by
    simpa only [sub_zero, div_one, Pi.div_def] using hn.div (tendsto_scaled_r hc) one_ne_zero
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (8 : ℕ), tendsto_cast.eventually_gt_atTop (1 : ℝ)]
    with n h8 hn
  have hy := (Real.log_pos hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hr : r n ≠ 0 := (denominators_pos h8).2.1.ne'
  rw [alpha_eq_abel h8]
  change _ = (q n - (u n - abelT (p n))) / r n
  unfold scaled
  field_simp
  ring

private theorem bddAbove_range_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) : BddAbove (Set.range f) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  have hprefix : BddAbove (f '' Set.Iio N) :=
    ((Set.finite_Iio N).image f).bddAbove
  have htail : BddAbove (f '' Set.Ici N) := by
    refine ⟨a + 1, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hN n hn)).2
    linarith
  apply (hprefix.union htail).mono
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact Or.inl ⟨n, hn, rfl⟩
  · exact Or.inr ⟨n, hn, rfl⟩

private theorem bddAbove_alpha_tail (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) (m : ℕ) :
    BddAbove (alpha '' Set.Ici m) :=
  (bddAbove_range_of_tendsto (tendsto_alpha hc hT)).mono (Set.image_subset_range _ _)

private theorem tendsto_A (hc : PrimeCountTwoTerm) (hT : AbelTTwoTerm) :
    Tendsto A atTop (𝓝 (-1)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_alpha hc hT) (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hmem : alpha m ∈ alpha '' Set.Ici m := ⟨m, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hlow : alpha m ≤ A m := le_csSup (bddAbove_alpha_tail hc hT m) hmem
  have hhigh : A m ≤ -1 + ε / 2 := by
    apply csSup_le ⟨alpha m, hmem⟩
    rintro _ ⟨n, hn, rfl⟩
    have hadd := (abs_lt.mp (by simpa only [Real.dist_eq] using hN n (hm.trans hn))).2
    linarith
  have hsub := (abs_lt.mp (by simpa only [Real.dist_eq] using hN m hm)).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The exact conjecture forces a tail limit of minus two, whereas the limit is minus one. -/
theorem printedConjecture_refuted : ¬ claim := by
  have hc : PrimeCountTwoTerm := by
    change (fun t : ℝ => primeCount t - t / Real.log t - t / Real.log t ^ 2)
      =o[atTop] InclusiveAbel.scale 2
    simpa only [primeCount, InclusiveAbel.inclusivePrimeCount, InclusiveAbel.scale,
      pow_one, sub_add_eq_sub_sub] using InclusiveAbel.primeCount_two_terms
  have hT : AbelTTwoTerm := by
    change (fun t : ℝ => abelT t - t / Real.log t ^ 2 - 2 * (t / Real.log t ^ 3))
      =o[atTop] InclusiveAbel.scale 3
    simpa only [abelT, InclusiveAbel.T, InclusiveAbel.scale, sub_add_eq_sub_sub]
      using InclusiveAbel.T_two_terms
  rintro ⟨κ, _, e, he, hA⟩
  have hs : correction =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply isLittleO_of_tendsto (fun _ hz => (one_ne_zero hz).elim)
    simpa only [div_one] using tendsto_correction
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [div_one] using (he.trans hs).tendsto_div_nhds_zero
  have ht : Tendsto (fun m => -2 + κ * correction m + e m) atTop (𝓝 (-2)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_correction.const_mul κ).const_add (-2 : ℝ)).add he0
  have hEq : A =ᶠ[atTop] (fun m => -2 + κ * correction m + e m) := hA
  have h := tendsto_nhds_unique (tendsto_A hc hT) (ht.congr' hEq.symm)
  norm_num at h

end

end MarquesConjectureTwo
