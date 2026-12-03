/- GID: D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Classify exact positive-only sampling for bounded Nyman multiplicities. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import D5.S3.Analytic.Interpolation.UniformCoefficientBudget
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! The positive sample count for finite Nyman multiplicities depends on the parity of
the known support bound. The exact readings reduce to interpolation against a square-root
kernel and ordinary polynomials. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples

open Set Filter
open scoped Topology

private def invRoot (r : ℝ) := (Real.sqrt (1 - r))⁻¹
private def invAddRoot (r : ℝ) := (1 + Real.sqrt (1 - r))⁻¹
def term (a b : ℕ) (r : ℝ) := invRoot r ^ a * invAddRoot r ^ b

private theorem sqrt_pos {r : ℝ} (hr : r < 1) : 0 < Real.sqrt (1 - r) :=
  Real.sqrt_pos.2 (sub_pos.mpr hr)

private theorem invRoot_pos {r : ℝ} (hr : r < 1) : 0 < invRoot r :=
  inv_pos.mpr (sqrt_pos hr)

private theorem invAddRoot_pos (r : ℝ) : 0 < invAddRoot r := by
  unfold invAddRoot
  have := Real.sqrt_nonneg (1-r)
  positivity

private theorem hasDerivAt_root {r : ℝ} (hr : r < 1) :
    HasDerivAt (fun q : ℝ => Real.sqrt (1 - q)) (-1 / (2 * Real.sqrt (1 - r))) r := by
  simpa only [Pi.sub_apply, id_eq, zero_sub] using
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).sqrt (sub_ne_zero.mpr hr.ne')

private theorem hasDerivAt_invRoot {r : ℝ} (hr : r < 1) :
    HasDerivAt invRoot (invRoot r ^ 3 / 2) r := by
  unfold invRoot
  have hs := (sqrt_pos hr).ne'
  convert (hasDerivAt_root hr).inv hs using 1
  field_simp [hs]

private theorem hasDerivAt_invAddRoot {r : ℝ} (hr : r < 1) :
    HasDerivAt invAddRoot (invRoot r * invAddRoot r ^ 2 / 2) r := by
  unfold invAddRoot invRoot
  have hs := (sqrt_pos hr).ne'
  have ht : 1 + Real.sqrt (1-r) ≠ 0 := by have := sqrt_pos hr; positivity
  convert ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_root hr)).inv ht using 1
  simp only [Pi.add_apply]
  field_simp [hs, ht]; norm_num

private theorem hasDerivAt_term (a b : ℕ) {r : ℝ} (hr : r < 1) :
    HasDerivAt (term a b) ((a / 2 : ℝ) * term (a+2) b r + (b / 2 : ℝ) * term (a+1) (b+1) r) r := by
  unfold term
  convert ((hasDerivAt_invRoot hr).pow a).mul ((hasDerivAt_invAddRoot hr).pow b) using 1
  cases a <;> cases b <;> simp [pow_succ] <;> ring

private theorem contDiffAt_term (a b : ℕ) {n : WithTop ℕ∞} {r : ℝ} (hr : r < 1) :
    ContDiffAt ℝ n (term a b) r := by
  have hs : ContDiffAt ℝ n (fun q : ℝ => Real.sqrt (1 - q)) r :=
    (contDiffAt_const.sub contDiffAt_id).sqrt (sub_ne_zero.mpr hr.ne')
  have hx : ContDiffAt ℝ n invRoot r := hs.inv (sqrt_pos hr).ne'
  have ht : 1 + Real.sqrt (1-r) ≠ 0 := by have := sqrt_pos hr; positivity
  have hy : ContDiffAt ℝ n invAddRoot r := (contDiffAt_const.add hs).inv ht
  exact (hx.pow a).mul (hy.pow b)

private theorem deriv_term_step (n a b : ℕ) {r : ℝ} (hr : r < 1) :
    iteratedDeriv (n+1) (term a b) r =
      (a / 2 : ℝ) * iteratedDeriv n (term (a+2) b) r +
        (b / 2 : ℝ) * iteratedDeriv n (term (a+1) (b+1)) r := by
  rw [iteratedDeriv_succ']
  have h : deriv (term a b) =ᶠ[𝓝 r] fun q =>
      (a / 2 : ℝ) * term (a+2) b q + (b / 2 : ℝ) * term (a+1) (b+1) q := by
    filter_upwards [Iio_mem_nhds hr] with q hq using (hasDerivAt_term a b hq).deriv
  rw [h.iteratedDeriv_eq n]
  rw [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  · exact contDiffAt_const.mul (contDiffAt_term (a+2) b hr)
  · exact contDiffAt_const.mul (contDiffAt_term (a+1) (b+1) hr)

theorem iteratedDeriv_term_nonneg (n a b : ℕ) {r : ℝ} (hr : r < 1) :
    0 ≤ iteratedDeriv n (term a b) r := by
  induction n generalizing a b with
  | zero =>
    rw [iteratedDeriv_zero]
    unfold term
    have := invRoot_pos hr
    have := invAddRoot_pos r
    positivity
  | succ n ih =>
    rw [deriv_term_step n a b hr]
    exact add_nonneg (mul_nonneg (by positivity) (ih _ _)) (mul_nonneg (by positivity) (ih _ _))

private theorem iteratedDeriv_term_lower (n a b : ℕ) {r : ℝ} (hr : r < 1) :
    2⁻¹ ^ n * (a : ℝ)^n * term (a + 2*n) b r ≤ iteratedDeriv n (term a b) r := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [deriv_term_step n a b hr]
    have hmono : (a : ℝ)^n ≤ ((a+2 : ℕ) : ℝ)^n := by
      apply pow_le_pow_left₀ (by positivity)
      norm_num
    have hterm : 0 ≤ term ((a+2)+2*n) b r := by
      unfold term
      have := invRoot_pos hr
      have := invAddRoot_pos r
      positivity
    have hlow := mul_le_mul_of_nonneg_left (ih (a+2) b) (show 0 ≤ (a/2 : ℝ) by positivity)
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
      (show 0 ≤ (2⁻¹ : ℝ)^n by positivity)) hterm
    have hstep' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (a/2 : ℝ) by positivity)
    have hindex : a + 2 * (n + 1) = a + 2 + 2*n := by omega
    rw [hindex, pow_succ, pow_succ]
    calc
      (2⁻¹ : ℝ)^n * 2⁻¹ * ((a : ℝ)^n * a) * term (a+2+2*n) b r
          = (a / 2 : ℝ) * ((2⁻¹ : ℝ)^n * (a : ℝ)^n * term (a+2+2*n) b r) := by ring
      _ ≤ (a / 2 : ℝ) * iteratedDeriv n (term (a+2) b) r := hstep'.trans hlow
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) (iteratedDeriv_term_nonneg n _ _ hr))

open scoped Nat

private theorem iteratedDeriv_inv (n : ℕ) (r : ℝ) :
    iteratedDeriv n (fun q : ℝ => q⁻¹) r = (-1 : ℝ)^n * n.factorial * r ^ (-1 - n : ℤ) := by
  simpa only [iteratedDerivWithin_univ, one_div, one_mul] using
    (iteratedDerivWithin_one_div (𝕜 := ℝ) n isOpen_univ) (mem_univ r)

private theorem prod_neg_two (n : ℕ) :
    (∏ j ∈ Finset.range n, ((-2 : ℝ) - j)) = (-1 : ℝ)^n * (n+1).factorial := by
  have hprod : (∏ j ∈ Finset.range n, (j + 1 + 1)) = (n + 1).factorial := by
    simpa only [zero_add, mul_one] using
      ((Finset.prod_range_succ' (fun j : ℕ => j + 1) n).symm.trans
        (Finset.prod_range_add_one_eq_factorial (n + 1)))
  calc
    _ = ∏ j ∈ Finset.range n, ((-1 : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod, hprod]

private theorem iteratedDeriv_inv_sq (n : ℕ) (r : ℝ) :
    iteratedDeriv n (fun q : ℝ => (q⁻¹)^2) r =
      (-1 : ℝ)^n * (n+1).factorial * r ^ (-2 - n : ℤ) := by
  have h := (iteratedDerivWithin_zpow (𝕜 := ℝ) (-2) n isOpen_univ) (mem_univ r)
  rw [iteratedDerivWithin_univ, Int.cast_neg, Int.cast_ofNat, prod_neg_two] at h
  simpa only [show (-2 : ℤ) = -(↑(2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    inv_pow] using h

def kernel (r : ℝ) : ℝ := 4 * (r⁻¹)^2 - 2 * r⁻¹ - term 0 2 r

theorem contDiffAt_kernel {n : WithTop ℕ∞} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ n kernel r := by
  unfold kernel
  have h : ContDiffAt ℝ n (fun q : ℝ => q⁻¹) r := contDiffAt_id.inv hr.1.ne'
  exact ((contDiffAt_const.mul (h.pow 2)).sub (contDiffAt_const.mul h)).sub (contDiffAt_term 0 2 hr.2)

theorem iteratedDeriv_kernel (n : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv n kernel r =
      (-1 : ℝ)^n * n.factorial * r ^ (-2 - n : ℤ) * (4 * (n+1) - 2*r) -
        iteratedDeriv n (term 0 2) r := by
  unfold kernel
  have hi : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : ℝ => q⁻¹) r := contDiffAt_id.inv hr.1.ne'
  have h4 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : ℝ => 4 * (q⁻¹)^2) r :=
    contDiffAt_const.mul (hi.pow 2)
  have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q : ℝ => 2 * q⁻¹) r := contDiffAt_const.mul hi
  rw [iteratedDeriv_fun_sub (h4.sub h2) (contDiffAt_term 0 2 hr.2), iteratedDeriv_fun_sub h4 h2]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_inv_sq,
    iteratedDeriv_inv]
  have hfactor : r ^ (-1 - n : ℤ) = r ^ (-2 - n : ℤ) * r := calc
    _ = r ^ ((-2 - (n : ℤ)) + 1) := by congr 1; omega
    _ = _ := by rw [zpow_add₀ hr.1.ne', zpow_one]
  rw [hfactor, Nat.factorial_succ]
  push_cast
  ring

theorem kernel_deriv_odd_neg {n : ℕ} (hn : Odd n) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : iteratedDeriv n kernel r < 0 := by
  rw [iteratedDeriv_kernel n hr, hn.neg_pow, one_pow]
  have hprod : 0 < (n.factorial : ℝ) * r ^ (-2 - n : ℤ) * (4 * (n+1) - 2*r) := by
    apply mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos n) (zpow_pos hr.1 _))
    have : 0 ≤ (n : ℝ) := by positivity
    linarith [hr.2]
  linarith [iteratedDeriv_term_nonneg n 0 2 hr.2]

private theorem iteratedDeriv_squareRootTerm_continuousAt (n : ℕ) {r : ℝ} (hr : r < 1) :
    ContinuousAt (iteratedDeriv n (term 0 2)) r := by
  have hc : ContDiffOn ℝ (n : WithTop ℕ∞) (term 0 2) (Iio 1) :=
    fun q hq => (contDiffAt_term 0 2 hq).contDiffWithinAt
  have hwithin : ContinuousOn (iteratedDerivWithin n (term 0 2) (Iio 1)) (Iio 1) :=
    hc.continuousOn_iteratedDerivWithin le_rfl isOpen_Iio.uniqueDiffOn
  exact (hwithin.congr fun q hq => (iteratedDerivWithin_of_isOpen isOpen_Iio hq).symm).continuousAt
    (Iio_mem_nhds hr)

private theorem kernel_deriv_even_pos_near_zero {n : ℕ} (hn : Even n) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioo 0 δ, 0 < iteratedDeriv n kernel r := by
  let scaled (r : ℝ) := (n.factorial : ℝ) * (4 * (n+1) - 2*r) -
    r ^ (n+2) * iteratedDeriv n (term 0 2) r
  have hc : ContinuousAt scaled 0 := by
    unfold scaled
    apply ContinuousAt.sub (by fun_prop)
    exact (by fun_prop : ContinuousAt (fun r : ℝ => r ^ (n+2)) 0).mul
      (iteratedDeriv_squareRootTerm_continuousAt n (by norm_num))
  have hpos : 0 < scaled 0 := by
    simp only [scaled, mul_zero, sub_zero, zero_pow (by omega : n+2 ≠ 0), zero_mul]
    positivity
  have hm : {r | 0 < scaled r} ∈ 𝓝 (0 : ℝ) := hc.preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨min ε 1, ⟨lt_min hε zero_lt_one, min_le_right ..⟩, ?_⟩
  intro r hr
  have hrop : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_right ..)⟩
  have hεr : r ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_left ..)
  have hscaled := hsub hεr
  change 0 < scaled r at hscaled
  rw [iteratedDeriv_kernel n hrop, hn.neg_pow, one_pow, one_mul]
  have hpow : 0 < r^(n+2) := pow_pos hr.1 _
  apply pos_of_mul_pos_right _ hpow.le
  rw [mul_comm]
  calc
    ((n.factorial : ℝ) * r^(-2 - n : ℤ) * (4 * (n+1) - 2*r) -
        iteratedDeriv n (term 0 2) r) * r^(n+2) = scaled r := by
      have heq : r^(-2 - n : ℤ) * r^(n+2) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hr.1.ne']
        have : (-2 : ℤ) - ↑n + ↑(n+2) = 0 := by omega
        rw [this, zpow_zero]
      unfold scaled
      linear_combination (n.factorial : ℝ) * (4 * (n+1) - 2*r) * heq
    _ > 0 := hscaled

private theorem invRoot_tendsto_atTop :
    Tendsto invRoot (𝓝[<] (1 : ℝ)) atTop := by
  have hroot : Tendsto (fun r : ℝ => Real.sqrt (1-r)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ => Real.sqrt (1-r)) 1 := by fun_prop
      simpa only [sub_self, Real.sqrt_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sqrt_pos hq
  exact tendsto_inv_nhdsGT_zero.comp hroot

private theorem squareRootTerm_deriv_tendsto_atTop (n : ℕ) (hn : 0 < n) :
    Tendsto (iteratedDeriv n (term 0 2)) (𝓝[<] (1 : ℝ)) atTop := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbase : Tendsto (fun r => ((2⁻¹ : ℝ)^j * (2⁻¹ : ℝ)^3) * invRoot r)
      (𝓝[<] (1 : ℝ)) atTop := by
    simpa only [mul_comm] using invRoot_tendsto_atTop.atTop_mul_const (r := (2⁻¹ : ℝ)^j * (2⁻¹ : ℝ)^3)
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hs : 0 < Real.sqrt (1-r) := sqrt_pos hr.2
  have hs1 : Real.sqrt (1-r) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [hr.1]
  have hx : 1 ≤ invRoot r := by
    unfold invRoot
    simpa only [inv_one] using (inv_le_inv₀ (by norm_num : (0:ℝ) < 1) hs).mpr hs1
  have hy : (2⁻¹ : ℝ) ≤ invAddRoot r := by
    unfold invAddRoot
    exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (by positivity)).mpr (by linarith)
  have hxpow : invRoot r ≤ invRoot r ^ (1+2*j) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by omega : 1 ≤ 1+2*j)
  have hypow : (2⁻¹ : ℝ)^3 ≤ invAddRoot r^3 := pow_le_pow_left₀ (by positivity) hy _
  have hm := iteratedDeriv_term_lower j 1 3 hr.2
  have hderiv : iteratedDeriv (j+1) (term 0 2) r = iteratedDeriv j (term 1 3) r := by
    rw [deriv_term_step j 0 2 hr.2]
    norm_num
  rw [hderiv]
  calc
    (2⁻¹ : ℝ)^j * (2⁻¹ : ℝ)^3 * invRoot r = (2⁻¹ : ℝ)^j * (invRoot r * (2⁻¹ : ℝ)^3) := by ring
    _ ≤ (2⁻¹ : ℝ)^j * term (1+2*j) 3 r := by
      unfold term
      exact mul_le_mul_of_nonneg_left (mul_le_mul hxpow hypow (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by simpa only [Nat.cast_one, one_pow, mul_one] using hm

private theorem kernel_deriv_even_neg_near_one {n : ℕ} (hn : Even n) (hnpos : 0 < n) :
    ∃ δ ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ioo δ 1, iteratedDeriv n kernel r < 0 := by
  let pole (r : ℝ) := (n.factorial : ℝ) * (r⁻¹)^(n+2) * (4 * (n+1) - 2*r)
  have hpcont : ContinuousAt pole 1 := by
    unfold pole
    have hi : ContinuousAt (fun x : ℝ => x⁻¹) 1 := continuousAt_id.inv₀ (by norm_num)
    exact ((continuousAt_const.mul (hi.pow _)).mul (by fun_prop))
  have hupper : ∀ᶠ r in 𝓝[<] (1 : ℝ), pole r < pole 1 + 1 :=
    mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (hpcont.preimage_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right (pole 1) zero_lt_one))))
      (fun _ h => h)
  have hlower : ∀ᶠ r in 𝓝[<] (1 : ℝ), pole 1 + 1 < iteratedDeriv n (term 0 2) r :=
    (tendsto_atTop.1 (squareRootTerm_deriv_tendsto_atTop n hnpos) (pole 1+2)).mono fun r h =>
      (show pole 1 + 1 < pole 1 + 2 by linarith).trans_le h
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), iteratedDeriv n kernel r < 0 := by
    filter_upwards [hupper, hlower, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hu hl hr
    rw [iteratedDeriv_kernel n hr, hn.neg_pow, one_pow, one_mul,
      show (-2 - (n:ℤ)) = -(↑(n+2):ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    apply sub_neg_of_lt
    exact hu.trans hl
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0:ℝ) < 1 by norm_num)).mp hev
  exact ⟨max δ 0, ⟨le_max_right .., max_lt hδ zero_lt_one⟩,
    fun r hr => hsub ⟨(le_max_left ..).trans_lt hr.1, hr.2⟩⟩

open Set

private theorem intermediate_roots {m : ℕ} {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ q ∈ Ioo a b, HasDerivAt f (g q) q)
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (hxmem : ∀ i, x i ∈ Icc a b) (hzero : ∀ i, f (x i) = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧ (∀ i, y i ∈ Ioo a b) ∧ ∀ i, g (y i) = 0 := by
  classical
  have hroot (i : Fin m) : ∃ c ∈ Ioo (x i.castSucc) (x i.succ), g c = 0 := by
    refine exists_hasDerivAt_eq_zero (hx i.castSucc_lt_succ) (hf.mono ?_) ?_ ?_
    · intro q hq
      exact ⟨(hxmem i.castSucc).1.trans hq.1, hq.2.trans (hxmem i.succ).2⟩
    · simp only [hzero]
    · intro q hq
      exact hderiv q ⟨(hxmem i.castSucc).1.trans_lt hq.1, hq.2.trans_le (hxmem i.succ).2⟩
  let y (i : Fin m) := Classical.choose (hroot i)
  have hy (i : Fin m) := Classical.choose_spec (hroot i)
  refine ⟨y, ?_, ?_, fun i => (hy i).2⟩
  · intro i j hij
    have hnodes : x i.succ ≤ x j.castSucc := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact ((hy i).1.2.trans_le hnodes).trans (hy j).1.1
  · intro i
    exact ⟨(hxmem i.castSucc).1.trans_lt (hy i).1.1,
      (hy i).1.2.trans_le (hxmem i.succ).2⟩

open Polynomial

theorem continuousAt_kernel {r : ℝ} (hr : 0 < r) : ContinuousAt kernel r := by
  have hinv : ContinuousAt (fun r : ℝ => r⁻¹) r := continuousAt_id.inv₀ hr.ne'
  have hy : Continuous invAddRoot := by
    unfold invAddRoot
    apply Continuous.inv₀ (by fun_prop)
    intro q
    have := Real.sqrt_nonneg (1-q)
    positivity
  have ht : ContinuousAt (term 0 2) r := by
    change ContinuousAt (fun q => invRoot q ^ (0 : ℕ) * invAddRoot q ^ 2) r
    simp only [pow_zero, one_mul]
    exact (hy.pow 2).continuousAt
  exact ((continuousAt_const.mul (hinv.pow 2)).sub (continuousAt_const.mul hinv)).sub ht

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (rolle_nodes polynomial_top_deriv)

private theorem kernel_deriv_at_interpolant_coeff {n : ℕ} (hn : 0 < n)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hdom : ∀ i, x i ∈ Ioc (0 : ℝ) 1)
    (p : ℝ[X]) (hdeg : p.natDegree ≤ n) (heval : ∀ i, p.eval (x i) = kernel (x i)) :
    ∃ c ∈ Ioo (x 0) (x (Fin.last n)), iteratedDeriv n kernel c = (n.factorial : ℝ) * p.coeff n := by
  let a := x 0
  let b := x (Fin.last n)
  let h := fun r => kernel r - p.eval r
  have hdLeft : 0 < a := (hdom 0).1
  have hdRight : b ≤ 1 := (hdom (Fin.last n)).2
  have hp : ∀ m : WithTop ℕ∞, ContDiff ℝ m (fun x => p.eval x) := fun m => by
    simpa [Polynomial.aeval_def] using p.contDiff_aeval (𝕜 := ℝ) m
  have hcont : ContinuousOn h (Icc a b) := fun r hr =>
    ((continuousAt_kernel (hdLeft.trans_le hr.1)).sub (hp 0).continuous.continuousAt).continuousWithinAt
  have hop : IsOpen (Ioo a b) := isOpen_Ioo
  have hsmooth : ContDiffOn ℝ (n : WithTop ℕ∞) h (Ioo a b) := by
    intro r hr
    exact ((contDiffAt_kernel ⟨hdLeft.trans hr.1, hr.2.trans_le hdRight⟩).sub
      (hp _).contDiffAt).contDiffWithinAt
  have hreg := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hop.uniqueDiffOn).1 hsmooth
  have hconts (j : ℕ) (hj : j ≤ n) : ContinuousOn (iteratedDeriv j h) (Ioo a b) :=
    (hreg.1 j hj).congr fun r hr => (iteratedDerivWithin_of_isOpen hop hr).symm
  have hderivs (j : ℕ) (hj : j < n) (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j+1) h r) r := by
    rw [iteratedDeriv_succ]
    have hd := (hreg.2 j hj).congr (fun r hr => (iteratedDerivWithin_of_isOpen hop hr).symm)
    exact ((hd r hr).differentiableAt (hop.mem_nhds hr)).hasDerivAt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hroots (i : Fin (m+1+1)) : h (x i) = 0 := by
    simp [h, heval i]
  obtain ⟨y, hy, hymem, hyzero⟩ := intermediate_roots hcont
    (g := deriv h)
    (by simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one]
      using hderivs 0 (Nat.zero_lt_succ m)) x hx
    (fun i => ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩) hroots
  let a' := y 0
  let b' := y (Fin.last m)
  have hsub : Icc a' b' ⊆ Ioo a b := by
    intro r hr
    exact ⟨(hymem 0).1.trans_le hr.1, hr.2.trans_lt (hymem (Fin.last m)).2⟩
  obtain ⟨c, hc', hzero⟩ := rolle_nodes m (deriv h) a' b' y hy
    (fun i => ⟨hy.monotone (Fin.zero_le i), hy.monotone (Fin.le_last i)⟩) hyzero (by
      intro j hj
      simpa only [iteratedDeriv_succ'] using (hconts (j + 1) (by omega)).mono hsub)
  have hc := hsub hc'
  refine ⟨c, hc, sub_eq_zero.mp ?_⟩
  rw [← iteratedDeriv_succ'] at hzero
  change iteratedDeriv (m+1) (fun r => kernel r - p.eval r) c = 0 at hzero
  rwa [iteratedDeriv_fun_sub (contDiffAt_kernel ⟨hdLeft.trans hc.1, hc.2.trans_le hdRight⟩)
    (hp _).contDiffAt, polynomial_top_deriv p (m+1) hdeg] at hzero

private def interp {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ x (kernel ∘ x)

private theorem interp_degree {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) :
    (interp x).natDegree ≤ n := by
  apply natDegree_le_of_degree_le
  simpa [interp] using (Lagrange.degree_interpolate_le (kernel ∘ x)
    (s := Finset.univ) hx.injective.injOn)

private theorem interp_eval {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (i : Fin (n+1)) :
    (interp x).eval (x i) = kernel (x i) :=
  Lagrange.eval_interpolate_at_node _ hx.injective.injOn (Finset.mem_univ i)

private theorem interp_coeff_formula {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) :
    (interp x).coeff n = ∑ i : Fin (n+1), kernel (x i) /
      ∏ j ∈ (Finset.univ : Finset (Fin (n+1))).erase i, (x i - x j) := by
  have hd : (interp x).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    exact Lagrange.degree_interpolate_lt _ hx.injective.injOn
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := x) hx.injective.injOn hd
  simpa [interp_eval x hx] using h

private theorem interp_coeff_odd_neg {n : ℕ} (hn : Odd n) (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hdom : ∀ i, x i ∈ Ioc (0 : ℝ) 1) : (interp x).coeff n < 0 := by
  have hpos : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨c, hc, heq⟩ := kernel_deriv_at_interpolant_coeff hpos x hx hdom (interp x)
    (interp_degree x hx) (interp_eval x hx)
  have hneg := kernel_deriv_odd_neg hn
    ⟨(hdom 0).1.trans hc.1, hc.2.trans_le (hdom (Fin.last n)).2⟩
  have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact neg_of_mul_neg_right (heq ▸ hneg) hfact.le

private theorem ordered_nodes_in_Ioo (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ x : Fin (n+1) → ℝ, StrictMono x ∧ ∀ i, x i ∈ Ioo a b := by
  let x (i : Fin (n+1)) := a + (b-a) * ((i.val + 1 : ℝ)/(n+2))
  have hden : 0 < (n+2 : ℝ) := by positivity
  have hd := sub_pos.mpr hab
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
    change a + (b-a) * ((i.val + 1 : ℝ)/(n+2)) <
      a + (b-a) * ((j.val + 1 : ℝ)/(n+2))
    have hn : (i.val + 1 : ℝ) < j.val + 1 := by linarith
    exact add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hn hden) hd) _
  · intro i
    have hp : 0 < (i.val+1 : ℝ)/(n+2) := by positivity
    have hi : (i.val : ℝ) < (n : ℝ)+1 := by exact_mod_cast i.isLt
    have hl : (i.val+1 : ℝ)/(n+2) < 1 := (div_lt_one hden).2 (by linarith)
    constructor
    · dsimp [x]
      linarith [mul_pos hd hp]
    · dsimp [x]
      linarith [mul_lt_mul_of_pos_left hl hd]

private theorem interp_coeff_even_zero {n : ℕ} (hn : Even n) (hnpos : 0 < n) :
    ∃ x : Fin (n+1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ (interp x).coeff n = 0 := by
  obtain ⟨δ, hδ, hpos⟩ := kernel_deriv_even_pos_near_zero hn
  obtain ⟨ε, hε, hneg⟩ := kernel_deriv_even_neg_near_one hn hnpos
  obtain ⟨u, hu, huDom⟩ := ordered_nodes_in_Ioo n hδ.1
  obtain ⟨v, hv, hvDom⟩ := ordered_nodes_in_Ioo n hε.2
  have hu01 (i : Fin (n+1)) : u i ∈ Ioo (0 : ℝ) 1 := ⟨(huDom i).1, (huDom i).2.trans_le hδ.2⟩
  have hv01 (i : Fin (n+1)) : v i ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans_lt (hvDom i).1, (hvDom i).2⟩
  let x (t : ℝ) (i : Fin (n+1)) := (1-t) * u i + t * v i
  have hx0 : x 0 = u := by funext i; simp [x]
  have hx1 : x 1 = v := by funext i; simp [x]
  have hmono (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (x t) := by
    by_cases ht0 : t = 0
    · exact ht0 ▸ hx0.symm ▸ hu
    · intro i j hij
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hu hij).le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left (hv hij) (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (n+1)) : x t i ∈ Ioo (0 : ℝ) 1 := by
    by_cases ht0 : t = 0
    · simpa only [ht0, hx0] using hu01 i
    · dsimp [x]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hu01 i).1.le)
          (mul_pos htpos (hv01 i).1)
      · have h1 := mul_le_mul_of_nonneg_left (hu01 i).2.le (sub_nonneg.mpr ht.2)
        have h2 := mul_lt_mul_of_pos_left (hv01 i).2 htpos
        linarith
  let L (t : ℝ) := (interp (x t)).coeff n
  have hcont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.congr ?_ (fun t ht => (interp_coeff_formula (x t) (hmono t ht)))
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hnum : ContinuousOn (fun t => kernel (x t i)) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hj : ContinuousAt (fun q : ℝ => x q i) t := by unfold x; fun_prop
      have hcomp : ContinuousAt (kernel ∘ (fun q : ℝ => x q i)) t :=
        ContinuousAt.comp (f := fun q : ℝ => x q i) (x := t)
          (continuousAt_kernel (hdom t ht i).1) hj
      exact hcomp.continuousWithinAt
    have hden : ContinuousOn (fun t => ∏ j ∈ (Finset.univ : Finset (Fin (n+1))).erase i,
        (x t i - x t j)) (Icc (0 : ℝ) 1) := by
      apply continuousOn_finsetProd
      intro j hj
      unfold x
      fun_prop
    exact hnum.div hden fun t ht => Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 ((hmono t ht).injective h.symm)
  have hzero : 0 < L 0 := by
    have hd (i : Fin (n+1)) : u i ∈ Ioc (0 : ℝ) 1 := ⟨(hu01 i).1, (hu01 i).2.le⟩
    obtain ⟨c, hc, heq⟩ := kernel_deriv_at_interpolant_coeff hnpos u hu hd (interp u)
      (interp_degree u hu) (interp_eval u hu)
    have hcv : c ∈ Ioo (0 : ℝ) δ := ⟨(huDom 0).1.trans hc.1, hc.2.trans (huDom (Fin.last n)).2⟩
    have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    change 0 < (interp (x 0)).coeff n
    rw [hx0]
    exact pos_of_mul_pos_right (heq ▸ hpos c hcv) hfact.le
  have hone : L 1 < 0 := by
    have hd (i : Fin (n+1)) : v i ∈ Ioc (0 : ℝ) 1 := ⟨(hv01 i).1, (hv01 i).2.le⟩
    obtain ⟨c, hc, heq⟩ := kernel_deriv_at_interpolant_coeff hnpos v hv hd (interp v)
      (interp_degree v hv) (interp_eval v hv)
    have hcv : c ∈ Ioo ε (1 : ℝ) := ⟨(hvDom 0).1.trans hc.1, hc.2.trans (hvDom (Fin.last n)).2⟩
    have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    change (interp (x 1)).coeff n < 0
    rw [hx1]
    exact neg_of_mul_neg_right (heq ▸ hneg c hcv) hfact.le
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hcont (show 0 ∈ Icc (L 1) (L 0) from
    ⟨hone.le, hzero.le⟩)
  exact ⟨x t, hmono t ht, hdom t ht, hz⟩

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)

theorem kernel_formula {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    kernel r = (1 + Real.sqrt (1-r))^2 / r^2 := by
  let s := Real.sqrt (1-r)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1-r := Real.sq_sqrt (sub_nonneg.mpr hr.2)
  have hsn : 1+s ≠ 0 := by positivity
  have hdiv : r / (1+s) = 1-s := by
    apply (div_eq_iff hsn).2
    nlinarith
  calc
    kernel r = (4-2*r-(r/(1+s))^2)/r^2 := by
      simp only [kernel, term, pow_zero, one_mul, invAddRoot, ← show s = Real.sqrt (1-r) from rfl]
      field_simp [hr.1.ne', hsn]
    _ = _ := by
      rw [hdiv]
      change (4 - 2*r - (1-s)^2)/r^2 = (1+s)^2/r^2
      congr 1
      nlinarith

private theorem depth_ratio {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    depth k = 1-((1-k)/(1+k))^2 := by
  unfold depth
  have h : 1+k ≠ 0 := by have := hk.1; positivity
  field_simp [h]
  ring

private theorem depth_mem {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) : depth k ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · have := hk.1
    unfold depth
    positivity
  · rw [depth_ratio hk]
    nlinarith [sq_nonneg ((1-k)/(1+k))]

private theorem depth_sqrt {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    Real.sqrt (1-depth k) = (1-k)/(1+k) := by
  have hkpos := hk.1
  have hnonneg : 0 ≤ (1-k)/(1+k) := div_nonneg (sub_nonneg.mpr hk.2) (by positivity)
  rw [depth_ratio hk]
  have he : 1 - (1 - ((1-k)/(1+k))^2) = ((1-k)/(1+k))^2 := by ring
  rw [he, Real.sqrt_sq hnonneg]

theorem normalized_coefficient_reading {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    multiplicityCoefficient (finiteMultiplicityWeights w) k / ((1+k) * (depth k)^2) =
      (normalizedPoly w).coeff 0 * kernel (depth k) - (normalizedPoly w).divX.eval (depth k) := by
  have hkpos := hk.1
  have hkden : 1+k ≠ 0 := by positivity
  have hr := (depth_mem hk).1.ne'
  have hcoeff : (normalizedPoly w).coeff 0 = (profilePoly w).coeff 1 * Real.pi := by
    rw [normalizedPoly_coeff w hM]
    simp [moment]
  have hpoly := congrArg (eval (depth k)) (divX_mul_X_add (normalizedPoly w))
  simp only [eval_add, eval_mul, eval_X, eval_C] at hpoly
  rw [coefficient_eq_poly, ← hpoly, kernel_formula (depth_mem hk), depth_sqrt hk, hcoeff]
  unfold depth at hr ⊢
  field_simp [hkden, hkpos.ne']
  ring

private theorem shifted_poly_injective {n : ℕ} (hnpos : 0 < n) (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (htop : (interp x).coeff n ≠ 0) {p q : ℝ[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (heq : ∀ i, p.coeff 0 * kernel (x i) - p.divX.eval (x i) =
      q.coeff 0 * kernel (x i) - q.divX.eval (x i)) : p = q := by
  have hdp : p.divX.natDegree < n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have hdq : q.divX.natDegree < n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have hcoeff : p.coeff 0 = q.coeff 0 := by
    by_contra! hd
    let A := p.coeff 0 - q.coeff 0
    have hA : A ≠ 0 := sub_ne_zero.mpr hd
    let P := C A⁻¹ * (p.divX - q.divX)
    have hdeg : P.natDegree < n := by
      have hh : (p.divX - q.divX).natDegree < n :=
        (natDegree_sub_le _ _).trans_lt (max_lt hdp hdq)
      unfold P
      exact (natDegree_mul_le.trans (by simp)).trans_lt hh
    have heval (i : Fin (n+1)) : P.eval (x i) = kernel (x i) := by
      have hread := heq i
      have h : p.divX.eval (x i) - q.divX.eval (x i) = A * kernel (x i) := by
        unfold A
        linear_combination -hread
      simp [P, h, ← mul_assoc, inv_mul_cancel₀ hA]
    have hP : P = interp x := by
      apply Lagrange.eq_interpolate_of_eval_eq (kernel ∘ x) hx.injective.injOn
      · simp only [Finset.card_univ, Fintype.card_fin]
        exact (degree_le_of_natDegree_le hdeg.le).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
      · exact fun i _ => heval i
    exact htop (hP ▸ coeff_eq_zero_of_natDegree_lt hdeg)
  have hdiv : p.divX = q.divX := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (Finset.univ.image x) ?_ ?_
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      have hh := heq i
      rw [hcoeff] at hh
      exact sub_right_inj.mp hh
    · rw [Finset.card_image_of_injective _ hx.injective]
      simpa using (max_lt hdp hdq).trans (Nat.lt_succ_self n)
  calc
    p = p.divX * X + C (p.coeff 0) := (divX_mul_X_add p).symm
    _ = q.divX * X + C (q.coeff 0) := by rw [hdiv, hcoeff]
    _ = q := divX_mul_X_add q

def polynomialCoordinates (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun w i := (normalizedPoly w).coeff i.val
  map_add' w v := by
    funext i
    simp only [Pi.add_apply, normalizedPoly_coeff _ i.isLt, profilePoly_add, coeff_add]
    ring
  map_smul' a w := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, normalizedPoly_coeff _ i.isLt, profilePoly_smul, coeff_C_mul,
      RingHom.id_apply]
    ring

private theorem normalizedPoly_surj {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ w : Fin (n+1) → ℝ, normalizedPoly w = p := by
  have hd (w : Fin (n+1) → ℝ) : (normalizedPoly w).natDegree ≤ n := by
    simpa using normalizedPoly_degree w
  have hinj : Function.Injective (polynomialCoordinates n) := by
    intro w v h
    apply eq_weights_of_normalizedPoly_eq
    apply (ext_iff_natDegree_le (hd w) (hd v)).2
    intro i hi
    exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj (fun i => p.coeff i.val)
  refine ⟨w, (ext_iff_natDegree_le (hd w) hp).2 ?_⟩
  intro i hi
  exact congrFun hw ⟨i, Nat.lt_succ_of_le hi⟩

def parameterAtDepth (r : ℝ) : ℝ := (1-Real.sqrt (1-r))/(1+Real.sqrt (1-r))

theorem parameterAtDepth_mem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    parameterAtDepth r ∈ Ioo (0 : ℝ) 1 := by
  have hs := sqrt_pos hr.2
  have hlt : Real.sqrt (1-r) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [hr.1]
  unfold parameterAtDepth
  have hden : 0 < 1 + Real.sqrt (1-r) := by positivity
  exact ⟨div_pos (sub_pos.mpr hlt) hden, (div_lt_one hden).2 (by linarith)⟩

theorem depth_parameterAtDepth {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    depth (parameterAtDepth r) = r := by
  let s := Real.sqrt (1-r)
  have hs : 0 < s := sqrt_pos hr.2
  have hs2 : s^2 = 1-r := Real.sq_sqrt (sub_nonneg.mpr hr.2.le)
  have hsne : 1+s ≠ 0 := by positivity
  have hk := parameterAtDepth_mem hr
  have hkne : 1 + parameterAtDepth r ≠ 0 := by have := hk.1; positivity
  rw [depth_ratio ⟨hk.1, hk.2.le⟩]
  have he : (1 - parameterAtDepth r)/(1 + parameterAtDepth r) = s := by
    apply (div_eq_iff hkne).2
    change 1 - (1-s)/(1+s) = s * (1 + (1-s)/(1+s))
    field_simp [hsne]
    ring
  rw [he, hs2]
  ring

private theorem collision_of_interp_coeff_zero {n : ℕ} (hnpos : 0 < n)
    (k : Fin (n+1) → ℝ) (hmono : StrictMono k) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1)
    (htop : (interp (depth ∘ k)).coeff n = 0) :
    ∃ w v : Fin (n+1) → ℝ, w ≠ v ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ v i) ∧
      ∀ i, multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
        multiplicityCoefficient (finiteMultiplicityWeights v) (k i) := by
  let x := depth ∘ k
  have hx : StrictMono x := fun i j hij =>
    depth_strict ⟨(hk i).1.le, (hk i).2⟩ ⟨(hk j).1.le, (hk j).2⟩ (hmono hij)
  have hdom (i : Fin (n+1)) : x i ∈ Ioc (0 : ℝ) 1 := depth_mem (hk i)
  let p := (interp x) * X + 1
  have hinterp : (interp x).natDegree < n := by
    have hd := interp_degree x hx
    refine lt_of_le_of_ne hd ?_
    intro he
    have hlead : (interp x).leadingCoeff = 0 := by
      unfold leadingCoeff
      exact (congrArg (fun j => (interp x).coeff j) he).trans htop
    have hzero := leadingCoeff_eq_zero.mp hlead
    exact hnpos.ne' (by simpa [hzero] using he.symm)
  have hpdeg : p.natDegree ≤ n := by
    unfold p
    have hmul : (interp x * X).natDegree ≤ n := by
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
    exact (natDegree_add_le _ _).trans (max_le hmul (by simp))
  have hpc : p.coeff 0 = 1 := by simp [p]
  have hpd : p.divX = interp x := by
    ext m
    simp [p, coeff_divX, coeff_mul_X, coeff_one]
  obtain ⟨d, hd⟩ := normalizedPoly_surj p hpdeg
  have hdne : d ≠ 0 := by
    intro he
    have hh : (normalizedPoly d).coeff 0 = 1 := hd ▸ hpc
    rw [normalizedPoly_coeff d (Nat.succ_pos n), he] at hh
    simp [profilePoly] at hh
  have hz (i : Fin (n+1)) : multiplicityCoefficient (finiteMultiplicityWeights d) (k i) = 0 := by
    have h := normalized_coefficient_reading (Nat.succ_pos n) d (hk i)
    change _ / ((1 + k i) * (x i)^2) =
      (normalizedPoly d).coeff 0 * kernel (x i) - (normalizedPoly d).divX.eval (x i) at h
    rw [hd, hpc, hpd, interp_eval x hx, one_mul, sub_self] at h
    have hden : (1 + k i) * (x i)^2 ≠ 0 := by
      have := (hk i).1
      have := (hdom i).1
      positivity
    exact (div_eq_zero_iff.mp h).resolve_right hden
  let w (i : Fin (n+1)) := max (d i) 0
  let v (i : Fin (n+1)) := max (-d i) 0
  have hwv : d + v = w := by
    funext i
    change d i + max (-d i) 0 = max (d i) 0
    linarith [max_zero_sub_eq_self (d i)]
  refine ⟨w, v, ?_, fun i => le_max_right _ _, fun i => le_max_right _ _, ?_⟩
  · intro he
    apply hdne
    rw [he] at hwv
    exact add_right_cancel (hwv.trans (zero_add v).symm)
  · intro i
    rw [← hwv, coefficient_add, hz i, zero_add]

/-- For a fixed design with at least two distinct positive nodes, the real weights are
identified exactly when the degree-`n` Lagrange interpolation coefficient is nonzero. -/
theorem positive_samples_injective_iff {n : ℕ} (hnpos : 0 < n)
    (k : Fin (n+1) → ℝ) (hmono : StrictMono k) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (fun (w : Fin (n+1) → ℝ) i =>
      multiplicityCoefficient (finiteMultiplicityWeights w) (k i)) ↔
      (Lagrange.interpolate Finset.univ (depth ∘ k)
        (fun i => (1 + Real.sqrt (1 - depth (k i)))^2 / (depth (k i))^2)).coeff n ≠ 0 := by
  have hkernel : (fun i => (1 + Real.sqrt (1 - depth (k i)))^2 / (depth (k i))^2) =
      kernel ∘ (depth ∘ k) := funext fun i => (kernel_formula (depth_mem (hk i))).symm
  rw [hkernel]
  change Function.Injective _ ↔ (interp (depth ∘ k)).coeff n ≠ 0
  constructor
  · intro hinj htop
    obtain ⟨w, v, hne, _, _, he⟩ := collision_of_interp_coeff_zero hnpos k hmono hk htop
    exact hne (hinj (funext he))
  · intro htop w v he
    apply eq_weights_of_normalizedPoly_eq
    refine shifted_poly_injective hnpos (depth ∘ k) ?_ htop
      (by simpa using normalizedPoly_degree w) (by simpa using normalizedPoly_degree v) ?_
    · exact fun i j hij =>
        depth_strict ⟨(hk i).1.le, (hk i).2⟩ ⟨(hk j).1.le, (hk j).2⟩ (hmono hij)
    · intro i
      simp only [Function.comp_apply]
      have hi : multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
          multiplicityCoefficient (finiteMultiplicityWeights v) (k i) := congrFun he i
      rw [← normalized_coefficient_reading (Nat.succ_pos n) _ (hk i),
        ← normalized_coefficient_reading (Nat.succ_pos n) _ (hk i), hi]

/-- Positive samples determine the weights for one multiplicity or an even number of possible multiplicities. -/
theorem positive_samples_identify_of_even_or_one {n : ℕ} (hn : n = 0 ∨ Odd n)
    (k : Fin (n+1) → ℝ) (hmono : StrictMono k) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1)
    {w v : Fin (n+1) → ℝ}
    (he : ∀ i, multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
      multiplicityCoefficient (finiteMultiplicityWeights v) (k i)) : w = v := by
  apply eq_weights_of_normalizedPoly_eq
  have hdw : (normalizedPoly w).natDegree ≤ n := by simpa using normalizedPoly_degree w
  have hdv : (normalizedPoly v).natDegree ≤ n := by simpa using normalizedPoly_degree v
  have hreads (i : Fin (n+1)) :
      (normalizedPoly w).coeff 0 * kernel (depth (k i)) - (normalizedPoly w).divX.eval (depth (k i)) =
        (normalizedPoly v).coeff 0 * kernel (depth (k i)) - (normalizedPoly v).divX.eval (depth (k i)) := by
    rw [← normalized_coefficient_reading (Nat.succ_pos n) _ (hk i),
      ← normalized_coefficient_reading (Nat.succ_pos n) _ (hk i), he i]
  rcases hn with rfl | hn
  · have e1 := eq_C_of_natDegree_le_zero hdw
    have e2 := eq_C_of_natDegree_le_zero hdv
    have hdivw : (normalizedPoly w).divX = 0 := divX_eq_zero_iff.mpr e1
    have hdivv : (normalizedPoly v).divX = 0 := divX_eq_zero_iff.mpr e2
    have hr := depth_mem (hk 0)
    have hp : 0 < kernel (depth (k 0)) := by rw [kernel_formula hr]; have := hr.1; positivity
    have hh := hreads 0
    simp only [hdivw, hdivv, eval_zero, sub_zero] at hh
    exact e1.trans ((congrArg C (mul_right_cancel₀ hp.ne' hh)).trans e2.symm)
  · have hpos : 0 < n := hn.pos
    have hx : StrictMono (depth ∘ k) := fun i j hij =>
      depth_strict ⟨(hk i).1.le, (hk i).2⟩ ⟨(hk j).1.le, (hk j).2⟩ (hmono hij)
    exact shifted_poly_injective hpos (depth ∘ k) hx
      (interp_coeff_odd_neg hn _ hx (fun i => depth_mem (hk i))).ne hdw hdv hreads

/-- An interior singular grid furnishes an interior zero of the even derivative. -/
theorem kernel_even_derivative_root {n : ℕ} (hn : Even n) (hnPos : 0 < n) :
    ∃ b ∈ Ioo (0 : ℝ) 1, iteratedDeriv n kernel b = 0 := by
  obtain ⟨x, hmono, hdom, hzero⟩ := interp_coeff_even_zero hn hnPos
  obtain ⟨b, hb, hderiv⟩ := kernel_deriv_at_interpolant_coeff hnPos x hmono
    (fun i => ⟨(hdom i).1, (hdom i).2.le⟩) (interp x) (interp_degree x hmono)
    (interp_eval x hmono)
  refine ⟨b, ⟨(hdom 0).1.trans hb.1, hb.2.trans (hdom (Fin.last n)).2⟩, ?_⟩
  rw [hderiv, hzero, mul_zero]

/-- With an odd number of possible multiplicities greater than one, some strictly positive
sampling design of that size gives the same readings on two different nonnegative weight vectors. -/
theorem positive_samples_collision_of_odd {n : ℕ} (hn : Even n) (hnpos : 0 < n) :
    ∃ k : Fin (n+1) → ℝ, StrictMono k ∧ (∀ i, k i ∈ Ioo (0 : ℝ) 1) ∧
      ∃ w v : Fin (n+1) → ℝ, w ≠ v ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ v i) ∧
        ∀ i, multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
          multiplicityCoefficient (finiteMultiplicityWeights v) (k i) := by
  obtain ⟨x, hx, hdom, htop⟩ := interp_coeff_even_zero hn hnpos
  let k (i : Fin (n+1)) := parameterAtDepth (x i)
  have hk (i : Fin (n+1)) : k i ∈ Ioo (0 : ℝ) 1 := parameterAtDepth_mem (hdom i)
  have hdepth (i : Fin (n+1)) : depth (k i) = x i := depth_parameterAtDepth (hdom i)
  have hmono : StrictMono k := by
    intro i j hij
    by_contra! hh
    have h := depth_strict.monotoneOn ⟨(hk j).1.le, (hk j).2.le⟩ ⟨(hk i).1.le, (hk i).2.le⟩ hh
    rw [hdepth, hdepth] at h
    exact (hx hij).not_ge h
  have hk' (i : Fin (n+1)) : k i ∈ Ioc (0 : ℝ) 1 := ⟨(hk i).1, (hk i).2.le⟩
  have hdesign : depth ∘ k = x := funext hdepth
  exact ⟨k, hmono, hk, collision_of_interp_coeff_zero hnpos k hmono hk' (hdesign ▸ htop)⟩

end D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
