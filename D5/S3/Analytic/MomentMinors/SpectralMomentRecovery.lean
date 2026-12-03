/- GID: D5/S3/Analytic/MomentMinors/SpectralMomentRecovery
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/SpectralMomentRecovery
   mirror-E: none(waiver:determinantal-spectral-moment-recovery)
   anchors: []
   utility: kind=none
   digest: Local power and coalescence curvature recover moments up to one reflection. -/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Spectral moment recovery from local power and curvature

The two observations determine the square of the imaginary part of the
logarithmic derivative after multiplication by the power. Smooth germs
have zero divisors, but their derivative sequences at zero do not.
-/

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ContDiff

@[expose] public section

noncomputable section

namespace D5.S3.Analytic.MomentMinors.SpectralMomentRecovery

private theorem flat_or_flat_of_mul
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f * g =ᶠ[𝓝 0] 0) :
    (∀ n, iteratedDeriv n f 0 = 0) ∨ (∀ n, iteratedDeriv n g 0 = 0) := by
  classical
  by_contra! hn
  obtain ⟨hfirst, hsecond⟩ := hn
  let m := Nat.find hfirst
  let n := Nat.find hsecond
  have hm : iteratedDeriv m f 0 ≠ 0 := Nat.find_spec hfirst
  have hgn : iteratedDeriv n g 0 ≠ 0 := Nat.find_spec hsecond
  have hz := h.iteratedDeriv_eq (m + n)
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp))
    (hg.contDiffAt.of_le (by simp))] at hz
  rw [Finset.sum_eq_single m] at hz
  · simp only [Nat.add_sub_cancel_left, Pi.zero_def, iteratedDeriv_const, ite_self] at hz
    have hc : (0 : ℝ) < ((m + n).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ m + n by omega)
    exact (mul_ne_zero (mul_ne_zero hc.ne' hm) hgn) hz
  · intro i himem hi
    have hib := Finset.mem_range.mp himem
    by_cases hil : i < m
    · have hzero : iteratedDeriv i f 0 = 0 := by
        exact not_not.mp (Nat.find_min hfirst hil)
      simp [hzero]
    · have hir : m + n - i < n := by
        have : m < i := by omega
        by_cases hn0 : n = 0
        · subst n
          omega
        · omega
      have hzero : iteratedDeriv (m + n - i) g 0 = 0 :=
        not_not.mp (Nat.find_min hsecond hir)
      simp [hzero]
  · intro hmout
    exact (hmout (Finset.mem_range.mpr (by omega))).elim

private def normPower (f : ℝ → ℂ) (t : ℝ) : ℝ := Complex.normSq (f t)

private def flux (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  (deriv f t * star (f t)).im

private theorem smooth_normPower {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (normPower f) := by
  have hr := Complex.reCLM.contDiff.comp hf
  have hi := Complex.imCLM.contDiff.comp hf
  change ContDiff ℝ ∞ (fun t => Complex.normSq (f t))
  simp only [Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

private theorem re_mul_star {f : ℝ → ℂ} (hf : Differentiable ℝ f) (t : ℝ) :
    (deriv f t * star (f t)).re = deriv (normPower f) t / 2 := by
  have hd := (hf t).hasDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have h := ((hre.mul hre).add (him.mul him)).deriv
  change deriv (fun x => (f x).re * (f x).re + (f x).im * (f x).im) t = _ at h
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h
  rw [show normPower f = fun x => (f x).re * (f x).re + (f x).im * (f x).im by
    funext x
    exact Complex.normSq_apply (f x), h]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem flux_square {f : ℝ → ℂ} (hf : Differentiable ℝ f) (t : ℝ) :
    flux f t ^ 2 =
      normPower f t * normPower (deriv f) t - (deriv (normPower f) t / 2) ^ 2 := by
  have h := re_mul_star hf t
  rw [← h]
  simp only [flux, normPower, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem smooth_flux {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flux f) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (show ContDiff ℝ (∞ + 1) f by simpa using hf).deriv'
  have hstar : ContDiff ℝ ∞ (fun t => star (f t)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf
  exact Complex.imCLM.contDiff.comp (hd.mul hstar)

private theorem flux_star (f : ℝ → ℂ) :
    flux (fun t => star (f t)) = -flux f := by
  funext t
  change (deriv (fun u => star (f u)) t * star (star (f t))).im = -flux f t
  rw [deriv.star, star_star]
  simp only [flux, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem power_star (f : ℝ → ℂ) :
    normPower (fun t => star (f t)) = normPower f := by
  funext t
  simp [normPower, Complex.normSq_apply]

private theorem normPower_deriv_relation {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    (fun t => (normPower f t : ℂ) * deriv f t) =
      f * (fun t => (deriv (normPower f) t / 2 : ℝ) + (flux f t : ℂ) * Complex.I) := by
  funext t
  simp only [Pi.mul_apply]
  rw [← re_mul_star hf t]
  apply Complex.ext <;>
    simp only [normPower, flux, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;> ring

private theorem iteratedDeriv_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x => L (f x)) t = L (iteratedDeriv n f t) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hderiv : deriv (fun x => L (f x)) = fun x => L (deriv f x) := by
        funext x
        exact (L.hasFDerivAt.comp_hasDerivAt x
          ((hf.differentiable (by simp)) x).hasDerivAt).deriv
      rw [hderiv]
      exact ih ((show ContDiff ℝ (∞ + 1) f by simpa using hf).deriv')

private def coefficient (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (deriv (normPower f) t / 2 : ℝ) + (flux f t : ℂ) * Complex.I

private theorem smooth_coefficient {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coefficient f) := by
  have hp : ContDiff ℝ ∞ (deriv (normPower f)) := (show ContDiff ℝ (∞ + 1) (normPower f) by
      simpa using smooth_normPower hf).deriv'
  have hq := smooth_flux hf
  have hr : ContDiff ℝ ∞ (fun t => (deriv (normPower f) t / 2 : ℝ)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hq).mul contDiff_const)

private theorem derivative_coefficient_eq {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : normPower f =ᶠ[𝓝 (0 : ℝ)] normPower g)
    (hq : ∀ n, iteratedDeriv n (flux f) 0 = iteratedDeriv n (flux g) 0)
    (n : ℕ) :
    iteratedDeriv n (coefficient f) 0 = iteratedDeriv n (coefficient g) 0 := by
  have hr : (fun t => ((deriv (normPower f) t / 2 : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => ((deriv (normPower g) t / 2 : ℝ) : ℂ)) := by
    filter_upwards [hp.deriv] with t ht
    rw [ht]
  have hpf : ContDiff ℝ ∞ (deriv (normPower f)) := (show ContDiff ℝ (∞ + 1) (normPower f) by
      simpa using smooth_normPower hf).deriv'
  have hpg : ContDiff ℝ ∞ (deriv (normPower g)) := (show ContDiff ℝ (∞ + 1) (normPower g) by
      simpa using smooth_normPower hg).deriv'
  have hqf := smooth_flux hf
  have hqg := smooth_flux hg
  have hrf : ContDiff ℝ ∞ (fun t => ((deriv (normPower f) t / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hpf.div_const 2)
  have hrg : ContDiff ℝ ∞ (fun t => ((deriv (normPower g) t / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hpg.div_const 2)
  have hif : ContDiff ℝ ∞ (fun t => (flux f t : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hqf).mul contDiff_const
  have hig : ContDiff ℝ ∞ (fun t => (flux g t : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hqg).mul contDiff_const
  unfold coefficient
  rw [iteratedDeriv_fun_add (hrf.contDiffAt.of_le (by simp)) (hif.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_add (hrg.contDiffAt.of_le (by simp)) (hig.contDiffAt.of_le (by simp)),
    hr.iteratedDeriv_eq n]
  congr 1
  simp only [← Complex.real_smul,
    iteratedDeriv_smul_const (hqf.contDiffAt.of_le (by simp)),
    iteratedDeriv_smul_const (hqg.contDiffAt.of_le (by simp)), hq n]

private theorem derivatives_eq_of_flux {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hp : normPower f =ᶠ[𝓝 (0 : ℝ)] normPower g)
    (hq : ∀ n, iteratedDeriv n (flux f) 0 = iteratedDeriv n (flux g) 0) :
    ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  let p : ℝ → ℂ := fun t => (normPower f t : ℂ)
  have hp_smooth : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.comp (smooth_normPower hf)
  have hp_zero : p 0 = 1 := by simp [p, normPower, hf0]
  have hf_rel : p * deriv f = f * coefficient f :=
    normPower_deriv_relation (hf.differentiable (by simp))
  have hg_rel : p * deriv g =ᶠ[𝓝 (0 : ℝ)] g * coefficient g := by
    filter_upwards [hp] with t ht
    have h := congrFun (normPower_deriv_relation (hg.differentiable (by simp))) t
    simpa [p, ht, coefficient] using h
  have hfd : ContDiff ℝ ∞ (deriv f) := (show ContDiff ℝ (∞ + 1) f by simpa using hf).deriv'
  have hgd : ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
  have hfa := smooth_coefficient hf
  have hga := smooth_coefficient hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa using hf0.trans hg0.symm
      | succ n =>
          have hright : iteratedDeriv n (f * coefficient f) 0 =
              iteratedDeriv n (g * coefficient g) 0 := by
            rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hfa.contDiffAt.of_le (by simp)),
              iteratedDeriv_mul (hg.contDiffAt.of_le (by simp)) (hga.contDiffAt.of_le (by simp))]
            apply Finset.sum_congr rfl
            intro i hi
            rw [ih i (Finset.mem_range.mp hi), derivative_coefficient_eq hf hg hp hq]
          have hleft : iteratedDeriv n (p * deriv f) 0 =
              iteratedDeriv n (p * deriv g) 0 :=
            (congrArg (fun k : ℝ → ℂ => iteratedDeriv n k 0) hf_rel).trans
              (hright.trans (hg_rel.iteratedDeriv_eq n).symm)
          rw [iteratedDeriv_mul (hp_smooth.contDiffAt.of_le (by simp))
              (hfd.contDiffAt.of_le (by simp)),
            iteratedDeriv_mul (hp_smooth.contDiffAt.of_le (by simp))
              (hgd.contDiffAt.of_le (by simp)),
            Finset.sum_range_succ', Finset.sum_range_succ'] at hleft
          have htail :
              (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p 0 *
                iteratedDeriv (n - (i + 1)) (deriv f) 0) =
              ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p 0 *
                iteratedDeriv (n - (i + 1)) (deriv g) 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            have hib := Finset.mem_range.mp hi
            simp only [← iteratedDeriv_succ']
            rw [ih (n - (i + 1) + 1) (by omega)]
          rw [htail] at hleft
          simpa [hp_zero, ← iteratedDeriv_succ'] using hleft

private theorem derivatives_eq_or_reflected {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hp : normPower f =ᶠ[𝓝 (0 : ℝ)] normPower g)
    (hs : normPower (deriv f) =ᶠ[𝓝 (0 : ℝ)] normPower (deriv g)) :
    (∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) ∨
      (∀ n, iteratedDeriv n f 0 = iteratedDeriv n (fun t => star (g t)) 0) := by
  have h : (flux f - flux g) * (flux f + flux g) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hp, hs, hp.deriv] with t ht ht' hd
    have hsq : flux f t ^ 2 = flux g t ^ 2 := by
      rw [flux_square (hf.differentiable (by simp)), flux_square (hg.differentiable (by simp)),
        ht, ht', hd]
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    nlinarith
  have hqf := smooth_flux hf
  have hqg := smooth_flux hg
  rcases flat_or_flat_of_mul (hqf.sub hqg) (hqf.add hqg) h with hsame | hflip
  · exact Or.inl (derivatives_eq_of_flux hf hg hf0 hg0 hp (fun n => by
      have hz := hsame n
      rw [iteratedDeriv_fun_sub (hqf.contDiffAt.of_le (by simp))
        (hqg.contDiffAt.of_le (by simp))] at hz
      exact sub_eq_zero.mp hz))
  · have hgstar : ContDiff ℝ ∞ (fun t => star (g t)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hg
    exact Or.inr (derivatives_eq_of_flux hf hgstar hf0 (by simp [hg0])
      (by simpa only [power_star] using hp) (fun n => by
        have hz := hflip n
        rw [iteratedDeriv_fun_add (hqf.contDiffAt.of_le (by simp))
          (hqg.contDiffAt.of_le (by simp))] at hz
        rw [flux_star, iteratedDeriv_neg]
        exact eq_neg_of_add_eq_zero_left hz))

/-- The ordinary Hamburger moment of natural order. -/
noncomputable def moment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ x, x ^ n ∂μ

/-- Equality of all moments identifies this law among probability laws with all moments. -/
def MomentDeterminate (μ : Measure ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ n : ℕ, MemLp id n ν) →
    (∀ n, moment μ n = moment ν n) → μ = ν

/-- The squared modulus of the characteristic function. -/
noncomputable def power (μ : Measure ℝ) (t : ℝ) : ℝ := Complex.normSq (charFun μ t)

/-- The value of the coalescing three-point Gram determinant after dividing by
the squared probe separation, in the centered characteristic-function convention. -/
noncomputable def coalescenceCurvature (μ : Measure ℝ) (t : ℝ) : ℝ :=
  moment μ 2 * (1 - power μ t) - Complex.normSq (deriv (charFun μ) t)

private theorem charFun_derivative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hm : MemLp id n μ) :
    iteratedDeriv n (charFun μ) 0 = Complex.I ^ n * (moment μ n : ℂ) := by
  rw [iteratedDeriv_charFun_zero hm]
  rfl

private theorem power_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ n : ℕ, MemLp id n μ) (hc : moment μ 1 = 0) :
    iteratedDeriv 2 (power μ) 0 = -2 * moment μ 2 := by
  let f := charFun μ
  have hf : ContDiff ℝ ∞ f := contDiff_charFun' hm
  have hs : ContDiff ℝ ∞ (fun t => star (f t)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf
  have hform : (fun t => (normPower f t : ℂ)) = f * (fun t => star (f t)) := by
    funext t
    apply Complex.ext
    · simp [normPower, Complex.normSq_apply, Complex.mul_re]
    · simp [Complex.mul_im]
      ring
  have hzero : f 0 = 1 := by simp [f, charFun_zero]
  have hone : iteratedDeriv 1 f 0 = 0 := by
    rw [charFun_derivative μ (hm 1), hc]
    simp
  have htwo : iteratedDeriv 2 f 0 = -(moment μ 2 : ℂ) := by
    rw [charFun_derivative μ (hm 2)]
    simp [pow_two, Complex.I_mul_I]
  have hstar (n : ℕ) : iteratedDeriv n (fun t => star (f t)) 0 =
      star (iteratedDeriv n f 0) :=
    iteratedDeriv_linear (Complex.conjCLE : ℂ →L[ℝ] ℂ) hf n 0
  have h := congrArg (fun g : ℝ → ℂ => iteratedDeriv 2 g 0) hform
  change iteratedDeriv 2 (fun t => Complex.ofRealCLM (normPower f t)) 0 =
    iteratedDeriv 2 (f * fun t => star (f t)) 0 at h
  rw [iteratedDeriv_linear _ (smooth_normPower hf),
    iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hs.contDiffAt.of_le (by simp))] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hstar] at h
  have hre := congrArg Complex.re h
  simp [f, hone, htwo, hzero] at hre
  change iteratedDeriv 2 (normPower (charFun μ)) 0 = _
  linarith

private theorem moments_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ n : ℕ, MemLp id n μ) (hn : ∀ n : ℕ, MemLp id n ν)
    (h : ∀ n, iteratedDeriv n (charFun μ) 0 = iteratedDeriv n (charFun ν) 0) :
    ∀ n, moment μ n = moment ν n := by
  intro n
  have hn' := h n
  rw [charFun_derivative μ (hm n), charFun_derivative ν (hn n)] at hn'
  have hI : Complex.I ^ n ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  exact_mod_cast mul_left_cancel₀ hI hn'

private theorem moments_reflected (ν : Measure ℝ) (hν : ∀ n : ℕ, MemLp id n ν)
    (n : ℕ) : MemLp id n (ν.map fun x : ℝ => -x) := by
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (hν n).neg

private theorem reflect_involution (ν : Measure ℝ) :
    (ν.map fun x : ℝ => -x).map (fun x : ℝ => -x) = ν := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp

/-- Local power and coalescence curvature determine all moments up to one
reflection. If either law is moment-determinate, they determine the law
up to that same reflection. -/
theorem moments_and_law_eq_or_reflected (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ n : ℕ, MemLp id n μ) (hn : ∀ n : ℕ, MemLp id n ν)
    (hcm : moment μ 1 = 0) (hcn : moment ν 1 = 0)
    (hp : power μ =ᶠ[𝓝 0] power ν)
    (hc : coalescenceCurvature μ =ᶠ[𝓝 0] coalescenceCurvature ν) :
    ((∀ n, moment μ n = moment ν n) ∧
      (MomentDeterminate μ ∨ MomentDeterminate ν → μ = ν)) ∨
    ((∀ n, moment μ n = moment (ν.map fun x : ℝ => -x) n) ∧
      (MomentDeterminate μ ∨ MomentDeterminate ν → μ = ν.map fun x : ℝ => -x)) := by
  have hv := hp.iteratedDeriv_eq 2
  rw [power_second μ hm hcm, power_second ν hn hcn] at hv
  have hvar : moment μ 2 = moment ν 2 := by linarith
  have hs : normPower (deriv (charFun μ)) =ᶠ[𝓝 0] normPower (deriv (charFun ν)) := by
    filter_upwards [hp, hc] with t hpt hct
    unfold coalescenceCurvature at hct
    rw [hpt, hvar] at hct
    change Complex.normSq (deriv (charFun μ) t) = Complex.normSq (deriv (charFun ν) t)
    linarith
  rcases derivatives_eq_or_reflected (contDiff_charFun' hm) (contDiff_charFun' hn)
    (by simp [charFun_zero]) (by simp [charFun_zero]) hp hs with hr | hr
  · have h := moments_eq μ ν hm hn hr
    refine Or.inl ⟨h, ?_⟩
    rintro (hd | hd)
    · exact hd ν inferInstance hn h
    · exact (hd μ inferInstance hm fun n => (h n).symm).symm
  · let νneg := ν.map fun x : ℝ => -x
    have hchar : charFun νneg = fun t => star (charFun ν t) := by
      funext t
      simpa [νneg, Complex.star_def, charFun_neg] using charFun_map_mul (μ := ν) (-1) t
    have h := moments_eq μ νneg hm (moments_reflected ν hn) (by simpa only [hchar] using hr)
    refine Or.inr ⟨h, ?_⟩
    rintro (hd | hd)
    · exact hd νneg inferInstance (moments_reflected ν hn) h
    · have hneg (ξ : Measure ℝ) (n : ℕ) :
          moment (ξ.map fun x : ℝ => -x) n = (-1 : ℝ)^n * moment ξ n := by
        change (∫ x : ℝ, x ^ n ∂(ξ.map fun x : ℝ => -x)) =
          (-1 : ℝ)^n * ∫ x : ℝ, x ^ n ∂ξ
        rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
        congr 1
        funext x
        exact neg_pow x n
      have hsigned (n : ℕ) : moment ν n = moment (μ.map fun x : ℝ => -x) n := by
        have hnneg := hneg νneg n
        rw [reflect_involution] at hnneg
        calc
          moment ν n = (-1 : ℝ)^n * moment νneg n := hnneg
          _ = moment (μ.map fun x : ℝ => -x) n := by rw [← h n, ← hneg]
      have hlaw := hd (μ.map fun x : ℝ => -x) inferInstance (moments_reflected μ hm) hsigned
      have hmap := congrArg (Measure.map (fun x : ℝ => -x)) hlaw
      rw [reflect_involution] at hmap
      exact hmap.symm

#print axioms moments_and_law_eq_or_reflected

end D5.S3.Analytic.MomentMinors.SpectralMomentRecovery
