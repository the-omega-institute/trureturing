/- GID: D5/S3/Quantum/Analysis/Wigner/GaussianPackets
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/GaussianPackets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Position Gaussian packet overlaps and their cross Wigner transforms. -/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
import OmegaBuild.Commands
import Mathlib.Tactic

/-! # Position-space Gaussian packets

The quadratures use units with ℏ = 1. The complex phase-space coordinate is
\((q+ip)/\sqrt{2}\), so its area measure is \(dq\,dp/2\). The transform below
is half of the Wigner function in Arnhem et al., arXiv:2610.10073v1, Eq. (6),
and uses Lebesgue area measure in the real quadratures. The undisplaced packet
is the vacuum wavefunction from Eq. (121) at squeezing parameter zero.
-/

compile_only_with_mathlib

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate BigOperators

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

/-- The real wavefunction of the displaced oscillator vacuum. -/
def packet (a x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-(x - a) ^ 2 / 2)

/-- The Wigner transform of a position kernel, in the real quadratures. -/
def wigner (K : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ u : ℝ, Complex.exp (Complex.I * (z.2 : ℂ) * u) * K (z.1 - u / 2, z.1 + u / 2)

/-- The position kernel of the cross operator between two real Gaussian packets. -/
def crossKernel (a b : ℝ) (xy : ℝ × ℝ) : ℂ :=
  (packet a xy.1 * packet b xy.2 : ℝ)

private theorem packet_prefactor_sq :
    (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem packet_mul (a b x y : ℝ) :
    packet a x * packet b y =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x - a) ^ 2 / 2 - (y - b) ^ 2 / 2) := by
  unfold packet
  calc
    _ = (Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 *
        (Real.exp (-(x - a) ^ 2 / 2) * Real.exp (-(y - b) ^ 2 / 2)) := by ring
    _ = _ := by rw [packet_prefactor_sq, ← Real.exp_add]; congr 2; ring

theorem packet_overlap (a b : ℝ) :
    (∫ x : ℝ, packet a x * packet b x) = Real.exp (-(a - b) ^ 2 / 4) := by
  have h (x : ℝ) : packet a x * packet b x =
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(a - b) ^ 2 / 4)) *
        Real.exp (-(x - (a + b) / 2) ^ 2) := by
    rw [packet_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul]
  have hi := integral_add_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-1 * x ^ 2))
    (-(a + b) / 2)
  simp only [neg_div, ← sub_eq_add_neg, neg_mul, one_mul] at hi
  rw [hi]
  have hg := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at hg
  rw [hg]
  field_simp (disch := positivity)

/-- The Gaussian Fourier integral with angular frequency and a positive real width. -/
theorem gaussian_fourier {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * x) *
      (Real.exp (-b * x ^ 2) : ℂ)) =
      ((Real.sqrt (Real.pi / b) * Real.exp (-t ^ 2 / (4 * b))) : ℝ) := by
  have hc : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] using
      (Complex.ofReal_cpow (show 0 ≤ Real.pi / b by positivity) (1 / 2 : ℝ)).symm
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (t : ℂ)
  rw [hc] at h
  push_cast
  simpa only [Complex.ofReal_exp] using h

private theorem cross_integrand (a b q p u : ℝ) :
    Complex.exp (Complex.I * (p : ℂ) * u) * crossKernel a b (q - u / 2, q + u / 2) =
      (((Real.sqrt Real.pi)⁻¹ * Real.exp (-(q - (a + b) / 2) ^ 2) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (p : ℂ) * ((a - b : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (p : ℂ) * ((u + (a - b) : ℝ) : ℂ)) *
            (Real.exp (-(1 / 4 : ℝ) * (u + (a - b)) ^ 2) : ℂ))) := by
  have hs : -(q - u / 2 - a) ^ 2 / 2 - (q + u / 2 - b) ^ 2 / 2 =
      -(q - (a + b) / 2) ^ 2 + (-(1 / 4 : ℝ) * (u + (a - b)) ^ 2) := by ring
  have hp : -Complex.I * (p : ℂ) * ((a - b : ℝ) : ℂ) +
      Complex.I * (p : ℂ) * ((u + (a - b) : ℝ) : ℂ) = Complex.I * (p : ℂ) * u := by
    push_cast
    ring
  unfold crossKernel
  simp only [packet_mul, hs, Real.exp_add, Complex.ofReal_mul]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add, hp]
  ring

private theorem sqrt_pi_over_quarter :
    Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

theorem wigner_crossKernel (a b : ℝ) (z : ℝ × ℝ) :
    wigner (crossKernel a b) z =
      ((Real.pi⁻¹ * Real.exp (-(z.1 - (a + b) / 2) ^ 2 - z.2 ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (z.2 : ℂ) * ((a - b : ℝ) : ℂ)) := by
  unfold wigner
  simp_rw [cross_integrand]
  rw [integral_const_mul, integral_const_mul]
  have hs := integral_add_right_eq_self (μ := volume) (fun x : ℝ =>
    Complex.exp (Complex.I * (z.2 : ℂ) * x) * (Real.exp (-(1 / 4 : ℝ) * x ^ 2) : ℂ))
    (a - b)
  rw [hs, gaussian_fourier (by norm_num : (0 : ℝ) < 1 / 4), sqrt_pi_over_quarter]
  norm_num [Real.exp_add]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  ring_nf
  simp only [← Complex.exp_add, sub_eq_add_neg]

private theorem conj_wigner_crossKernel (a b : ℝ) (z : ℝ × ℝ) :
    conj (wigner (crossKernel a b) z) = wigner (crossKernel b a) z := by
  rw [wigner_crossKernel, wigner_crossKernel, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  · rw [add_comm a b]
  · congr 1
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    push_cast
    ring

/-- The integral for a single cross kernel has no nonintegrable sections. -/
theorem integrable_cross_integrand (a b : ℝ) (z : ℝ × ℝ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * (z.2 : ℂ) * u) *
      crossKernel a b (z.1 - u / 2, z.1 + u / 2)) := by
  let g (u : ℝ) := Complex.exp (Complex.I * (z.2 : ℂ) * u) *
    (Real.exp (-(1 / 4 : ℝ) * u ^ 2) : ℂ)
  have hg : Integrable g := by
    apply Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))
    · dsimp [g]
      fun_prop
    · filter_upwards with u
      simp [g, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow] <;> norm_cast
  simp_rw [cross_integrand]
  exact ((hg.comp_add_right (a - b)).const_mul _).const_mul _

/-- The pointwise kernel of a vector in position coordinates. -/
def pureKernel (ψ : ℝ → ℂ) (xy : ℝ × ℝ) : ℂ := ψ xy.1 * conj (ψ xy.2)

private theorem packet_sum_integrand_expand {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (r : ℝ) (z : ℝ × ℝ) (u : ℝ) :
      Complex.exp (Complex.I * (z.2 : ℂ) * u) *
        pureKernel (fun x => (r * ∑ i, packet (a i) x : ℝ))
          (z.1 - u / 2, z.1 + u / 2) =
        (r : ℂ) ^ 2 * ∑ i, ∑ j, Complex.exp (Complex.I * (z.2 : ℂ) * u) *
          crossKernel (a i) (a j) (z.1 - u / 2, z.1 + u / 2) := by
  simp only [pureKernel, Complex.conj_ofReal, crossKernel]
  push_cast
  let E := Complex.exp (Complex.I * (z.2 : ℂ) * u)
  change E * ((r * ∑ i, (packet (a i) (z.1 - u / 2) : ℂ)) *
    (r * ∑ j, (packet (a j) (z.1 + u / 2) : ℂ))) = _
  rw [show E * ((r * ∑ i, (packet (a i) (z.1 - u / 2) : ℂ)) *
      (r * ∑ j, (packet (a j) (z.1 + u / 2) : ℂ))) =
    (r : ℂ) ^ 2 * (E * ((∑ i, (packet (a i) (z.1 - u / 2) : ℂ)) *
      (∑ j, (packet (a j) (z.1 + u / 2) : ℂ)))) by ring]
  simp only [Finset.sum_mul, Finset.mul_sum, E]
  exact Finset.sum_comm

theorem integrable_packet_sum_integrand {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (r : ℝ) (z : ℝ × ℝ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * (z.2 : ℂ) * u) *
      pureKernel (fun x => (r * ∑ i, packet (a i) x : ℝ)) (z.1 - u / 2, z.1 + u / 2)) := by
  simp_rw [packet_sum_integrand_expand]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_cross_integrand (a i) (a j) z).const_mul _

theorem wigner_packet_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (r : ℝ) (z : ℝ × ℝ) :
    wigner (pureKernel (fun x => (r * ∑ i, packet (a i) x : ℝ))) z =
      (r : ℂ) ^ 2 * ∑ i, ∑ j, wigner (crossKernel (a i) (a j)) z := by
  classical
  unfold wigner
  simp_rw [packet_sum_integrand_expand]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_cross_integrand (a i) (a j) z)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => integrable_cross_integrand (a _) (a j) z),
    ← Finset.mul_sum]
  ring

/-- The Wigner transform of the packet projection kernel is real pointwise. -/
theorem wigner_packet_sum_real {ι : Type*} [Fintype ι] (a : ι → ℝ) (r : ℝ) (z : ℝ × ℝ) :
    let w := wigner (pureKernel (fun x => (r * ∑ i, packet (a i) x : ℝ))) z
    (w.re : ℂ) = w := by
  dsimp only
  apply Complex.conj_eq_iff_re.mp
  rw [wigner_packet_sum, map_mul, map_pow, Complex.conj_ofReal]
  simp only [map_sum, conj_wigner_crossKernel]
  rw [Finset.sum_comm]

theorem memLp_packet (a : ℝ) : MemLp (fun x => (packet a x : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (by unfold packet; fun_prop)).2 ?_
  have he (x : ℝ) : ‖(packet a x : ℂ)‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * (x - a) ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, packet_mul]
    congr 2
    ring
  simp_rw [he, sub_eq_add_neg]
  exact ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).comp_add_right _).const_mul _

/-- The honest Lebesgue L² vector of a packet. -/
def packetVector (a : ℝ) : Lp ℂ 2 (volume : Measure ℝ) := (memLp_packet a).toLp _

theorem inner_packetVector (a b : ℝ) : inner ℂ (packetVector a) (packetVector b) =
    (Real.exp (-(a - b) ^ 2 / 4) : ℝ) := by
  rw [L2.inner_def, ← packet_overlap, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(memLp_packet a).coeFn_toLp, (memLp_packet b).coeFn_toLp] with x ha hb
  change (packetVector a : ℝ → ℂ) x = _ at ha
  change (packetVector b : ℝ → ℂ) x = _ at hb
  rw [ha, hb]
  simp [RCLike.inner_apply, mul_comm]

end D5.S3.Quantum.Analysis.Wigner
