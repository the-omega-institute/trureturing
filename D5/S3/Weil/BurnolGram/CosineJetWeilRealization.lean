/- GID: D5/S3/Weil/BurnolGram/CosineJetWeilRealization
   generality: I
   mirror-B: D5/B/S3/Weil/BurnolGram/CosineJetWeilRealization
   mirror-E: none(waiver:analytic-operator-and-complete-tail-budget)
   anchors: []
   utility: none
   digest: Realize cosine-jet tests and bound their complete Weil Gram by seed jets. -/

import OmegaBuild.Commands
import D5.S3.Weil.ZetaCore.PaperFT
import D5.S3.Weil.BurnolGram.ExplicitWeilFourthMomentTail
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Differential translations and the complete Weil Gram

The real differential-translation pencil has multiplier
`2 cos(a z) - 2 kappa a z sin(a z)`. Repeated application pays explicitly
for higher derivatives of the same seed. The resulting complete Gram uses
conjugate spectral readings and analytic multiplicities; no positivity is
assumed. For a finite head containing the stated symmetric cutoff, the error
is bounded by a rational fourth moment tail and the derived binomial jet constants.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace D5.S3.Weil.BurnolGram.CosineJetWeilRealization

open Set MeasureTheory
open D5.S3.Weil.TestFunctions D5.S3.Weil.FourierLaplace
open D5.S3.Weil.ZeroSum D5.S3.Weil.Convention
open D5.S3.Weil.BurnolGram.FiniteMixedWeilMajorant
open D5.S3.Weil.BurnolGram.WeilFullGramInertia
open D5.S3.Weil.BurnolGram.WeilMixedHeadTailBudget
open D5.S3.Weil.BurnolGram.ExplicitWeilFourthMomentTail
open D5.S3.Weil.TestFunctions.FourierLaplaceClosedStripDecay
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
open scoped BigOperators ComplexConjugate ContDiff

private def rawPencil (a k : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => f (x - a) + f (x + a) +
    ((k * a : ℝ) : ℂ) * (deriv f (x + a) - deriv f (x - a))

private theorem smooth_raw (a k : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rawPencil a k f) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  exact ((hf.comp (contDiff_id.sub contDiff_const)).add
    (hf.comp (contDiff_id.add contDiff_const))).add
      (contDiff_const.mul ((hd.comp (contDiff_id.add contDiff_const)).sub
        (hd.comp (contDiff_id.sub contDiff_const))))

private theorem compact_shift {f : ℝ → ℂ} (hf : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun x => f (x - a)) := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    hf.comp_homeomorph (Homeomorph.addRight (-a))

private theorem compact_raw (a k : ℝ) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (rawPencil a k f) := by
  have hp : HasCompactSupport (fun x => f (x + a)) := by
    simpa using compact_shift hf (-a)
  have hdp : HasCompactSupport (fun x => deriv f (x + a)) := by
    simpa using compact_shift hf.deriv (-a)
  exact ((compact_shift hf a).add hp).add
    ((hdp.sub (compact_shift hf.deriv a)).mul_left)

private theorem odd_deriv (f : WeilTestFunction) (x : ℝ) :
    deriv (f : ℝ → ℂ) (-x) = -deriv (f : ℝ → ℂ) x := by
  have h := congrArg (fun g : ℝ → ℂ => deriv g x) (funext f.even)
  rw [deriv_comp_neg] at h
  linear_combination -h

/-- The actual cosine and scale-jet pencil on compact even smooth tests. -/
def pencil (a k : ℝ) (f : WeilTestFunction) : WeilTestFunction where
  toFun := rawPencil a k f
  contDiff' := smooth_raw a k f.contDiff
  hasCompactSupport' := compact_raw a k f.hasCompactSupport
  even' x := by
    unfold rawPencil
    rw [show -x - a = -(x + a) by ring,
      show -x + a = -(x - a) by ring, f.even, f.even,
      odd_deriv, odd_deriv]
    ring

/-- The exact even entire multiplier; its coefficients are real. -/
def symbol (a k : ℝ) (z : ℂ) : ℂ :=
  2 * Complex.cos ((a : ℂ) * z) -
    2 * ((k * a : ℝ) : ℂ) * z * Complex.sin ((a : ℂ) * z)

/-- An operator orbit of one actual seed, including the zero iterate. -/
def krylovTest (a k : ℝ) (b : WeilTestFunction) (r : ℕ) : WeilTestFunction :=
  (pencil a k)^[r] b

/-- The actual unweighted L1 norm of a seed derivative. -/
def jetL1 (b : WeilTestFunction) (s : ℕ) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv s (b : ℝ → ℂ) x‖

/-- Closed binomial envelope, using only finitely many actual seed jets. -/
def binomialJetBudget (a k : ℝ) (b : WeilTestFunction) (r s : ℕ) : ℝ :=
  2 ^ r * ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℝ) * (|k * a| ^ j * jetL1 b (s + j))

/-- A two-jet closed-strip coefficient for an operator iterate. -/
def decayBudget (a k R : ℝ) (b : WeilTestFunction) (r : ℕ) : ℝ :=
  Real.exp ((R + r * |a|) / 2) *
    (binomialJetBudget a k b r 0 + binomialJetBudget a k b r 2)

private theorem compact_iterated (b : WeilTestFunction) (s : ℕ) :
    HasCompactSupport (iteratedDeriv s (b : ℝ → ℂ)) := by
  rw [iteratedDeriv_eq_iterate]
  induction s with
  | zero => exact b.hasCompactSupport
  | succ s ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

private theorem smooth_iterated (b : WeilTestFunction) (s : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv s (b : ℝ → ℂ)) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv s b.contDiff

private theorem deriv_raw (a k : ℝ) (b : WeilTestFunction) (s : ℕ) :
    iteratedDeriv s (pencil a k b : ℝ → ℂ) =
      rawPencil a k (iteratedDeriv s (b : ℝ → ℂ)) := by
  have hb : ContDiff ℝ ∞ (b : ℝ → ℂ) := b.contDiff
  have hd : ContDiff ℝ ∞ (deriv (b : ℝ → ℂ)) := (contDiff_infty_iff_deriv.mp hb).2
  have hm : ContDiff ℝ ∞ (fun x : ℝ => b (x - a)) :=
    hb.comp (contDiff_id.sub contDiff_const)
  have hp : ContDiff ℝ ∞ (fun x : ℝ => b (x + a)) :=
    hb.comp (contDiff_id.add contDiff_const)
  have hdm : ContDiff ℝ ∞ (fun x : ℝ => deriv (b : ℝ → ℂ) (x - a)) :=
    hd.comp (contDiff_id.sub contDiff_const)
  have hdp : ContDiff ℝ ∞ (fun x : ℝ => deriv (b : ℝ → ℂ) (x + a)) :=
    hd.comp (contDiff_id.add contDiff_const)
  have hpart : ContDiff ℝ ∞ (fun x : ℝ => ((k * a : ℝ) : ℂ) *
      (deriv (b : ℝ → ℂ) (x + a) - deriv (b : ℝ → ℂ) (x - a))) :=
    contDiff_const.mul (hdp.sub hdm)
  funext x
  change iteratedDeriv s (rawPencil a k b) x = _
  unfold rawPencil
  rw [iteratedDeriv_fun_add ((hm.add hp).of_le (by simp)).contDiffAt
    (hpart.of_le (by simp)).contDiffAt,
    iteratedDeriv_fun_add (hm.of_le (by simp)).contDiffAt (hp.of_le (by simp)).contDiffAt,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (hdp.of_le (by simp)).contDiffAt (hdm.of_le (by simp)).contDiffAt]
  simp only [iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const,
    ← iteratedDeriv_succ', iteratedDeriv_succ]

private theorem raw_L1 (a k : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x : ℝ, ‖rawPencil a k f x‖) ≤
      2 * ((∫ x : ℝ, ‖f x‖) + |k * a| * ∫ x : ℝ, ‖deriv f x‖) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hm : Integrable (fun x : ℝ => f (x - a)) :=
    (hf.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (compact_shift hc a)
  have hp : Integrable (fun x : ℝ => f (x + a)) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
    (by simpa [Function.comp_def] using compact_shift hc (-a))
  have hdm : Integrable (fun x : ℝ => deriv f (x - a)) :=
    (hd.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (compact_shift hc.deriv a)
  have hdp : Integrable (fun x : ℝ => deriv f (x + a)) :=
    (hd.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
    (by simpa [Function.comp_def] using compact_shift hc.deriv (-a))
  have hr : Integrable (rawPencil a k f) :=
    (smooth_raw a k hf).continuous.integrable_of_hasCompactSupport (compact_raw a k hc)
  calc
    _ ≤ ∫ x : ℝ, (‖f (x - a)‖ + ‖f (x + a)‖) +
        |k * a| * (‖deriv f (x + a)‖ + ‖deriv f (x - a)‖) := by
      apply integral_mono hr.norm ((hm.norm.add hp.norm).add
        ((hdp.norm.add hdm.norm).const_mul _))
      intro x
      change ‖f (x - a) + f (x + a) + ((k * a : ℝ) : ℂ) *
        (deriv f (x + a) - deriv f (x - a))‖ ≤ _
      have hn := mul_le_mul_of_nonneg_left
        (norm_sub_le (deriv f (x + a)) (deriv f (x - a))) (abs_nonneg (k * a))
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
        (by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, Pi.add_apply] using hn))
    _ = _ := by
      have hsplit := integral_add (hm.norm.add hp.norm)
        ((hdp.norm.add hdm.norm).const_mul |k * a|)
      simp only [Pi.add_apply] at hsplit
      rw [hsplit,
        integral_add hm.norm hp.norm, integral_const_mul,
        integral_add hdp.norm hdm.norm,
        integral_sub_right_eq_self (μ := volume) (fun x => ‖f x‖) a,
        integral_add_right_eq_self (μ := volume) (fun x => ‖f x‖) a,
        integral_add_right_eq_self (μ := volume) (fun x => ‖deriv f x‖) a,
        integral_sub_right_eq_self (μ := volume) (fun x => ‖deriv f x‖) a]
      ring

private theorem budget_succ (a k : ℝ) (b : WeilTestFunction) (r s : ℕ) :
    binomialJetBudget a k b (r + 1) s =
      2 * (binomialJetBudget a k b r s +
        |k * a| * binomialJetBudget a k b r (s + 1)) := by
  unfold binomialJetBudget
  rw [show r + 1 + 1 = r + 2 by omega,
    Finset.sum_choose_succ_mul (fun j _ => |k * a| ^ j * jetL1 b (s + j)) r]
  have heq : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
      (|k * a| ^ (j + 1) * jetL1 b (s + (j + 1)))) =
      |k * a| * ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (|k * a| ^ j * jetL1 b (s + 1 + j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show s + (j + 1) = s + 1 + j by omega, pow_succ]
    ring
  rw [heq, pow_succ]
  ring

private theorem support_raw (a k R : ℝ) (b : WeilTestFunction)
    (hb : tsupport (b : ℝ → ℂ) ⊆ Icc (-R) R) :
    tsupport (pencil a k b : ℝ → ℂ) ⊆ Icc (-(R + |a|)) (R + |a|) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hdm := (tsupport_deriv_subset (f := (b : ℝ → ℂ))).trans hb
  by_contra h
  have hm : x - a ∉ Icc (-R) R := by
    intro hm
    apply h
    constructor <;> linarith [hm.1, hm.2, le_abs_self a, neg_abs_le a]
  have hp : x + a ∉ Icc (-R) R := by
    intro hp
    apply h
    constructor <;> linarith [hp.1, hp.2, le_abs_self a, neg_abs_le a]
  have h0m := image_eq_zero_of_notMem_tsupport (fun hh => hm (hb hh))
  have h0p := image_eq_zero_of_notMem_tsupport (fun hh => hp (hb hh))
  have h1m := image_eq_zero_of_notMem_tsupport (fun hh => hm (hdm hh))
  have h1p := image_eq_zero_of_notMem_tsupport (fun hh => hp (hdm hh))
  apply hx
  change rawPencil a k b x = 0
  simp [rawPencil, h0m, h0p, h1m, h1p]

/-- Every iterate has a closed binomial derivative budget and additive support
growth. No nonzero-scale, real-seed or sign assumption is required. -/
theorem krylov_support_and_binomial_jets (a k R : ℝ) (b : WeilTestFunction)
    (hb : tsupport (b : ℝ → ℂ) ⊆ Icc (-R) R) (r : ℕ) :
    tsupport (krylovTest a k b r : ℝ → ℂ) ⊆
        Icc (-(R + r * |a|)) (R + r * |a|) ∧
      ∀ s : ℕ, jetL1 (krylovTest a k b r) s ≤ binomialJetBudget a k b r s := by
  induction r with
  | zero =>
      refine ⟨by simpa [krylovTest] using hb, ?_⟩
      intro s
      simp [krylovTest, binomialJetBudget]
  | succ r ih =>
      have heq : krylovTest a k b (r + 1) = pencil a k (krylovTest a k b r) := by
        simp only [krylovTest, Function.iterate_succ_apply']
      rw [heq]
      constructor
      · have hrad : R + (r : ℝ) * |a| + |a| =
            R + ((r + 1 : ℕ) : ℝ) * |a| := by
          push_cast
          ring
        simpa only [hrad] using
          support_raw a k (R + r * |a|) (krylovTest a k b r) ih.1
      · intro s
        change (∫ x : ℝ, ‖iteratedDeriv s (pencil a k (krylovTest a k b r) : ℝ → ℂ) x‖) ≤ _
        rw [deriv_raw]
        have h := raw_L1 a k (smooth_iterated (krylovTest a k b r) s)
          (compact_iterated (krylovTest a k b r) s)
        rw [← iteratedDeriv_succ] at h
        calc
          _ ≤ 2 * (jetL1 (krylovTest a k b r) s +
              |k * a| * jetL1 (krylovTest a k b r) (s + 1)) := h
          _ ≤ 2 * (binomialJetBudget a k b r s +
              |k * a| * binomialJetBudget a k b r (s + 1)) := by
            gcongr <;> exact ih.2 _
          _ = _ := (budget_succ a k b r s).symm

private def rawFT (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, fourierKernel z x * f x

private theorem rawFT_paper (f : ℝ → ℂ) (z : ℂ) :
    rawFT f z = Zeta23.paperFT f (-z) := by
  simp only [rawFT, Zeta23.paperFT_def, fourierKernel]
  congr 1
  funext x
  rw [show Complex.I * -z * (x : ℂ) = -Complex.I * z * (x : ℂ) by ring]
  ring

private theorem rawFT_shift (f : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    rawFT (fun x => f (x - t)) z = fourierKernel z t * rawFT f z := by
  unfold rawFT
  rw [← Zeta23.integral_const_mul_C]
  calc
    _ = ∫ x : ℝ, (fun y => fourierKernel z t * (fourierKernel z y * f y)) (x - t) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold fourierKernel
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => fourierKernel z t * (fourierKernel z y * f y)) t

private theorem rawFT_deriv (b : WeilTestFunction) (z : ℂ) :
    rawFT (deriv (b : ℝ → ℂ)) z = Complex.I * z * fourierLaplace b z := by
  rw [rawFT_paper, Zeta23.paperFT_deriv (b.contDiff.of_le (by simp)) b.hasCompactSupport,
    ← rawFT_paper]
  change -(Complex.I * -z) * fourierLaplace b z = _
  ring

private theorem fourierLaplace_pencil (a k : ℝ) (b : WeilTestFunction) (z : ℂ) :
    fourierLaplace (pencil a k b) z = symbol a k z * fourierLaplace b z := by
  have integrable_twist (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
      Integrable (fun x => fourierKernel z x * f x) :=
    ((by unfold fourierKernel; fun_prop : Continuous (fun x : ℝ => fourierKernel z x)).mul
      hf).integrable_of_hasCompactSupport hc.mul_left
  have hd : ContDiff ℝ ∞ (deriv (b : ℝ → ℂ)) :=
    (contDiff_infty_iff_deriv.mp b.contDiff).2
  have hm : Integrable (fun x : ℝ => fourierKernel z x * b (x - a)) :=
    integrable_twist (fun x : ℝ => b (x - a))
      (b.continuous.comp (continuous_id.sub continuous_const))
      (compact_shift b.hasCompactSupport a)
  have hp : Integrable (fun x : ℝ => fourierKernel z x * b (x + a)) :=
    integrable_twist (fun x : ℝ => b (x + a))
      (b.continuous.comp (continuous_id.add continuous_const))
      (by simpa using compact_shift b.hasCompactSupport (-a))
  have hdm : Integrable (fun x : ℝ => fourierKernel z x * deriv (b : ℝ → ℂ) (x - a)) :=
    integrable_twist (fun x : ℝ => deriv (b : ℝ → ℂ) (x - a))
      (hd.continuous.comp (continuous_id.sub continuous_const))
      (compact_shift b.hasCompactSupport.deriv a)
  have hdp : Integrable (fun x : ℝ => fourierKernel z x * deriv (b : ℝ → ℂ) (x + a)) :=
    integrable_twist (fun x : ℝ => deriv (b : ℝ → ℂ) (x + a))
      (hd.continuous.comp (continuous_id.add continuous_const))
      (by simpa using compact_shift b.hasCompactSupport.deriv (-a))
  have hexpand : (fun x : ℝ => fourierKernel z x * pencil a k b x) =
      fun x => (fourierKernel z x * b (x - a) + fourierKernel z x * b (x + a)) +
        ((k * a : ℝ) : ℂ) *
          (fourierKernel z x * deriv (b : ℝ → ℂ) (x + a) -
            fourierKernel z x * deriv (b : ℝ → ℂ) (x - a)) := by
    funext x
    change fourierKernel z x * rawPencil a k b x = _
    unfold rawPencil
    ring
  change (∫ x : ℝ, fourierKernel z x * pencil a k b x) = _
  have hsplit := integral_add (hm.add hp)
    ((hdp.sub hdm).const_mul ((k * a : ℝ) : ℂ))
  simp only [Pi.add_apply, Pi.sub_apply] at hsplit
  rw [hexpand, hsplit,
    integral_add hm hp, Zeta23.integral_const_mul_C, integral_sub hdp hdm]
  change rawFT (fun x => b (x - a)) z + rawFT (fun x => b (x + a)) z +
    ((k * a : ℝ) : ℂ) * (rawFT (fun x => deriv (b : ℝ → ℂ) (x + a)) z -
      rawFT (fun x => deriv (b : ℝ → ℂ) (x - a)) z) = _
  simp_rw [show (fun x : ℝ => b (x + a)) = (fun x => b (x - -a)) by simp,
    show (fun x : ℝ => deriv (b : ℝ → ℂ) (x + a)) =
      (fun x => deriv (b : ℝ → ℂ) (x - -a)) by simp,
    rawFT_shift, rawFT_deriv]
  change fourierKernel z a * fourierLaplace b z + fourierKernel z (-a) * fourierLaplace b z +
    ((k * a : ℝ) : ℂ) * (fourierKernel z (-a) * (Complex.I * z * fourierLaplace b z) -
      fourierKernel z a * (Complex.I * z * fourierLaplace b z)) = _
  unfold symbol
  rw [Complex.two_cos]
  rw [show 2 * ((k * a : ℝ) : ℂ) * z * Complex.sin ((a : ℂ) * z) =
      ((k * a : ℝ) : ℂ) * z * (2 * Complex.sin ((a : ℂ) * z)) by ring,
    Complex.two_sin]
  simp only [fourierKernel, Complex.ofReal_neg]
  rw [show -Complex.I * z * (a : ℂ) = -((a : ℂ) * z) * Complex.I by ring,
    show -Complex.I * z * -(a : ℂ) = ((a : ℂ) * z) * Complex.I by ring]
  ring

private theorem transform_krylov (a k : ℝ) (b : WeilTestFunction) (r : ℕ) (z : ℂ) :
    fourierLaplace (krylovTest a k b r) z = symbol a k z ^ r * fourierLaplace b z := by
  induction r with
  | zero => simp [krylovTest]
  | succ r ih =>
      have heq : krylovTest a k b (r + 1) = pencil a k (krylovTest a k b r) := by
        simp only [krylovTest, Function.iterate_succ_apply']
      rw [heq, fourierLaplace_pencil, ih, pow_succ]
      ring

private theorem symbol_conj (a k : ℝ) (z : ℂ) :
    conj (symbol a k (conj z)) = symbol a k z := by
  have hz : (a : ℂ) * conj z = conj ((a : ℂ) * z) := by simp
  unfold symbol
  rw [hz, Complex.cos_conj, Complex.sin_conj]
  simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]

private theorem krylov_summand (Z : ZeroData) (a k : ℝ) (b : WeilTestFunction)
    (r s n : ℕ) :
    mixedWeilSummand Z (krylovTest a k b r) (krylovTest a k b s) n =
      (Z.multiplicity n : ℂ) *
        (fourierLaplace b (Z.gamma n) * conj (fourierLaplace b (conj (Z.gamma n)))) *
          symbol a k (Z.gamma n) ^ (r + s) := by
  rw [mixedWeilSummand_factorization, transform_krylov, transform_krylov]
  simp only [map_mul, map_pow, symbol_conj, pow_add]
  ring

private theorem decay_krylov (a k R : ℝ) (b : WeilTestFunction)
    (hb : tsupport (b : ℝ → ℂ) ⊆ Icc (-R) R) (r : ℕ) :
    0 ≤ decayBudget a k R b r ∧ ∀ z : ℂ, |z.im| ≤ (1 / 2 : ℝ) →
      ‖fourierLaplace (krylovTest a k b r) z‖ ≤ decayBudget a k R b r / (1 + z.re ^ 2) := by
  have hbudget := krylov_support_and_binomial_jets a k R b hb r
  have hC := closedStripJetBudget_le_support_jets (krylovTest a k b r)
    (R + r * |a|) (1 / 2) (binomialJetBudget a k b r 0)
    (binomialJetBudget a k b r 2) (by norm_num) hbudget.1
    (by simpa [jetL1] using hbudget.2 0)
    (by simpa [jetL1, iteratedDeriv_eq_iterate] using hbudget.2 2)
  have hs := closedStripJetBudget_spec (krylovTest a k b r) (1 / 2) (by norm_num)
  have hC' : closedStripJetBudget (krylovTest a k b r) (1 / 2) ≤ decayBudget a k R b r := by
    simpa [decayBudget, div_eq_mul_inv, mul_comm] using hC
  refine ⟨hs.1.trans hC', ?_⟩
  intro z hz
  exact (hs.2 z hz).trans (div_le_div_of_nonneg_right hC' (by positivity))

/-- The actual complete Gram is a summable weighted Hankel matrix. Every
entry's entire omitted complement has a rational, derivative-paid error bound.
The seed may be complex; no absolute-square replacement is made. -/
theorem full_gram_hankel_and_rational_tail (Z : ZeroData) (a k R : ℝ)
    (b : WeilTestFunction) (hb : tsupport (b : ℝ → ℂ) ⊆ Icc (-R) R)
    (K T : ℕ) (hT : 5 ≤ T) (E : Finset ℕ)
    (hE : Z.symmetricIndices ((T : ℝ) + 1) ⊆ E) :
    let G := fullWeilGram Z (fun r : Fin (K + 1) => krylovTest a k b r.val)
    ∀ r s : Fin (K + 1),
      (G r s = ∑' n : ℕ, (Z.multiplicity n : ℂ) *
        (fourierLaplace b (Z.gamma n) * conj (fourierLaplace b (conj (Z.gamma n)))) *
          symbol a k (Z.gamma n) ^ (r.val + s.val)) ∧
      ‖G r s - ∑ n ∈ E, mixedWeilSummand Z
        (krylovTest a k b s.val) (krylovTest a k b r.val) n‖ ≤
        decayBudget a k R b r.val * decayBudget a k R b s.val *
          (rationalFourthMomentTail T : ℝ) := by
  intro G r s
  have hr := decay_krylov a k R b hb r.val
  have hs := decay_krylov a k R b hb s.val
  constructor
  · change (∑' n : ℕ, mixedWeilSummand Z (krylovTest a k b s.val)
        (krylovTest a k b r.val) n) = _
    apply tsum_congr
    intro n
    rw [krylov_summand, Nat.add_comm s.val r.val]
  · let c := decayBudget a k R b r.val * decayBudget a k R b s.val
    have hc : 0 ≤ c := mul_nonneg hr.1 hs.1
    have hsum := mixedWeilSummand_summable Z (krylovTest a k b s.val) (krylovTest a k b r.val)
    have hsub := hsum.subtype (fun n => n ∉ E)
    have ht := zeroData_fourth_moment_tail_rational Z T hT E hE
    have hp (n : {n : ℕ // n ∉ E}) :
        ‖mixedWeilSummand Z (krylovTest a k b s.val) (krylovTest a k b r.val) n.val‖ ≤
          c * fourthMomentSummand Z n.val := by
      have him : |(Z.gamma n.val).im| ≤ (1 / 2 : ℝ) := by
        rw [ZeroData.gamma, ← gammaOf_eq_spectralParameter]
        exact (Zeta23.WeilEF.abs_gammaOf_im_lt (Z.zero_isNontrivial n.val).2).le
      have hsc := hs.2 (Z.gamma n.val) him
      have hrc := hr.2 (conj (Z.gamma n.val)) (by simpa using him)
      rw [mixedWeilSummand_factorization, norm_mul, norm_mul, Complex.norm_conj]
      simp only [Complex.norm_natCast]
      calc
        _ ≤ (Z.multiplicity n.val : ℝ) *
            (decayBudget a k R b s.val / (1 + (Z.gamma n.val).re ^ 2)) *
            (decayBudget a k R b r.val / (1 + (Z.gamma n.val).re ^ 2)) := by
          simpa only [Complex.conj_re] using
            mul_le_mul (mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg _)) hrc
              (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hs.1 (by positivity)))
        _ = c * fourthMomentSummand Z n.val := by
          unfold c fourthMomentSummand inverseQuadraticEnvelope
          ring
    have hsplit : G r s - ∑ n ∈ E, mixedWeilSummand Z
        (krylovTest a k b s.val) (krylovTest a k b r.val) n =
        ∑' n : {n : ℕ // n ∉ E}, mixedWeilSummand Z
          (krylovTest a k b s.val) (krylovTest a k b r.val) n.val := by
      have he := hsum.sum_add_tsum_subtype_compl E
      change (∑' n, mixedWeilSummand Z (krylovTest a k b s.val)
        (krylovTest a k b r.val) n) - _ = _
      linear_combination -he
    rw [hsplit]
    calc
      _ ≤ ∑' n : {n : ℕ // n ∉ E}, ‖mixedWeilSummand Z
          (krylovTest a k b s.val) (krylovTest a k b r.val) n.val‖ :=
        norm_tsum_le_tsum_norm hsub.norm
      _ ≤ ∑' n : {n : ℕ // n ∉ E}, c * fourthMomentSummand Z n.val :=
        hsub.norm.tsum_le_tsum hp (ht.1.mul_left c)
      _ = c * ∑' n : {n : ℕ // n ∉ E}, fourthMomentSummand Z n.val := by rw [tsum_mul_left]
      _ ≤ c * (rationalFourthMomentTail T : ℝ) := mul_le_mul_of_nonneg_left ht.2 hc

#print axioms krylov_support_and_binomial_jets
#print axioms full_gram_hankel_and_rational_tail

end D5.S3.Weil.BurnolGram.CosineJetWeilRealization
