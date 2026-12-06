/- GID: D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: [mathlib/module/Mathlib.Analysis.Complex.Basic]
   utility: none
   digest: Three unit phases bound the Fourier and reference energies of a classical ensemble. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

noncomputable section
open Complex
open scoped RealInnerProductSpace

namespace D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy

/-- Outer path phases in label order. -/
abbrev Triple := Fin 3 → ℂ

/-- The constant Fourier coefficient. -/
def mean (z : Triple) : ℂ := (z 0+z 1+z 2)/3

/-- The two normalized order-three Fourier coefficients, using the conjugate roots
(−1±i√3)/2. Swapping the two outer sites exchanges their labels. -/
def dark (sign : ℝ) (z : Triple) : ℂ :=
  (2*z 0-z 1-z 2 + (sign:ℂ)*I*(Real.sqrt 3:ℝ)*(z 1-z 2))/6

private theorem pair_poly (z : Triple) :
    (mean z)^2-dark 1 z*dark (-1) z = (z 0*z 1+z 1*z 2+z 2*z 0)/3 := by
  have h : ((Real.sqrt 3:ℝ):ℂ)^2=3 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  simp only [mean,dark,ofReal_one,ofReal_neg]
  ring_nf
  simp [Complex.I_sq,h]
  ring

private theorem parseval (z : Triple) :
    ‖mean z‖^2+‖dark 1 z‖^2+‖dark (-1) z‖^2 =
      (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)/3 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,mean,dark,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  norm_num
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

private theorem cofactor (z : Triple) (h : ∀ i, ‖z i‖=1) :
    ‖(mean z)^2-dark 1 z*dark (-1) z‖=‖mean z‖ := by
  have H (i : Fin 3) : z i * (star (z i))=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,h]; norm_num
  simp only [Complex.star_def] at H
  have hfac : (z 0*z 1+z 1*z 2+z 2*z 0)/3=z 0*z 1*z 2*star (mean z) := by
    simp [mean]
    linear_combination -(z 1*z 2/3)*H 0 - (z 0*z 2/3)*H 1 - (z 0*z 1/3)*H 2
  rw [pair_poly,hfac]; simp [h]

private theorem imbalance (z : Triple) (hz : ∀ i, ‖z i‖=1) :
    |‖dark 1 z‖-‖dark (-1) z‖| ≤ 1-‖mean z‖ := by
  have hc := cofactor z hz
  have hp := parseval z
  simp [hz] at hp
  have ht := norm_sub_le ((mean z)^2) (dark 1 z*dark (-1) z)
  rw [hc,norm_pow,norm_mul] at ht
  have hm : 0≤1-‖mean z‖ := by
    nlinarith [norm_nonneg (mean z),sq_nonneg ‖dark 1 z‖,sq_nonneg ‖dark (-1) z‖]
  apply (sq_le_sq₀ (abs_nonneg _) hm).mp
  rw [sq_abs]
  nlinarith

/-- Root-mean-square magnitude of a readout on finitely many weighted shots. -/
def rms {ι : Type*} [Fintype ι] (weight : ι → ℝ) (value : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, weight i * ‖value i‖^2)

private def amplitudes {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℂ) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (w i)*‖f i‖)

private theorem norm_amplitudes {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i,0≤w i)
    (f : ι → ℂ) : ‖amplitudes w f‖=rms w f := by
  rw [EuclideanSpace.norm_eq,rms]
  simp [amplitudes,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt,hw]

private theorem ensemble {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i,0≤w i)
    (z : ι → Triple) (hz : ∀ i j,‖z i j‖=1) (ref : ι → ℂ) (href : ∀ i,‖ref i‖=1) :
    |rms w (fun i => dark 1 (z i))-rms w (fun i => dark (-1) (z i))| ≤
      rms w (fun i => mean (z i)-ref i) := by
  let a := amplitudes w (fun i => dark 1 (z i))
  let b := amplitudes w (fun i => dark (-1) (z i))
  let c := amplitudes w (fun i => mean (z i)-ref i)
  have hpoint (i : ι) : |‖dark 1 (z i)‖-‖dark (-1) (z i)‖| ≤ ‖mean (z i)-ref i‖ := by
    apply (imbalance _ (hz i)).trans
    have h := norm_sub_norm_le (ref i) (mean (z i))
    simpa only [href,norm_sub_rev (ref i)] using h
  have hnorm : ‖a-b‖ ≤ ‖c‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    change (Real.sqrt (w i)*‖dark 1 (z i)‖-Real.sqrt (w i)*‖dark (-1) (z i)‖)^2 ≤
      (Real.sqrt (w i)*‖mean (z i)-ref i‖)^2
    rw [← mul_sub,mul_pow,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hpoint i)
  simpa only [a,b,c,norm_amplitudes w hw] using (abs_norm_sub_norm_le a b).trans hnorm

private theorem attain (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    ∃ z : Triple, (∀ j,‖z j‖=1) ∧ mean z=(x:ℂ) ∧
      |‖dark 1 z‖-‖dark (-1) z‖|=1-x := by
  let c := (3*x-1)/2
  let d := Real.sqrt (1-c^2)
  have hc : -1≤c ∧ c≤1 := by dsimp [c]; constructor <;> linarith
  have hd : d^2=1-c^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (show 0≤1+c by linarith [hc.1])])
  let z : Triple := ![1,⟨c,d⟩,⟨c,-d⟩]
  have hu : ∀ j,‖z j‖=1 := by
    intro j
    fin_cases j
    · simp [z]
    all_goals
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
      rw [Complex.sq_norm]
      simp [z,Complex.normSq_apply]
      nlinarith
  have hm : mean z=(x:ℂ) := by
    apply Complex.ext <;> simp [mean,z,c] <;> ring
  let l := (1-c-Real.sqrt 3*d)/3
  let r := (1-c+Real.sqrt 3*d)/3
  have hD : dark 1 z=(l:ℂ) ∧ dark (-1) z=(r:ℂ) := by
    constructor <;> apply Complex.ext <;>
      simp [dark,z,l,r,Complex.mul_re,Complex.mul_im] <;> ring
  have hs : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 3*d)^2=3*(1-c^2) := by rw [mul_pow,hs,hd]
  have hdpos : 0≤Real.sqrt 3*d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsign : 1-c≤Real.sqrt 3*d := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hc.2) hdpos).mp
    rw [hsq]
    have csmall : 0≤1+2*c := by dsimp [c];linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) csmall]
  have hl : l≤0 := by dsimp [l];linarith
  have hr : 0≤r := by dsimp [r];linarith [hc.2]
  refine ⟨z,hu,hm,?_⟩
  rw [hD.1,hD.2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos hl,abs_of_nonneg hr,abs_of_nonpos (by dsimp [l,r];linarith [hc.2])]
  dsimp [l,r,c];ring

/-- Every finite nonnegatively weighted ensemble of unit phases satisfies the dark-port
energy test. At every mean radius the single-shot bound has an explicit saturating input. -/
theorem sharp (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    (∃ z : Triple, (∀ j,‖z j‖=1) ∧ mean z=(x:ℂ) ∧ |‖dark 1 z‖-‖dark (-1) z‖|=1-x) ∧
    (∀ z : Triple, (∀ j,‖z j‖=1) → |‖dark 1 z‖-‖dark (-1) z‖|≤1-‖mean z‖) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ i,0≤w i) →
      ∀ z : ι → Triple, (∀ i j,‖z i j‖=1) → ∀ ref : ι → ℂ, (∀ i,‖ref i‖=1) →
        |rms w (fun i => dark 1 (z i))-rms w (fun i => dark (-1) (z i))|≤
          rms w (fun i => mean (z i)-ref i)) :=
  ⟨attain x hx hx',imbalance,fun w hw z hz ref href => ensemble w hw z hz ref href⟩

end D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy
