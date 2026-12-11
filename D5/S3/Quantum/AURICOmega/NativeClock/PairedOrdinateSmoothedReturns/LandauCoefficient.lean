/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/LandauCoefficient
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact rational enclosure for the quadratic Bell-return coefficient. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.ClosedForms
import D5.S3.Weil.ZetaGamma.FormCore.FiniteGaussianCap4.FiniteGaussianAnalyticCore
import D5.S3.Arith.GoldenResource.RobinRationalBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.NumericalPrimitives

open RHFiniteGaussian.AnalyticEndpoints
open D5.S3.Arith.GoldenResource.RobinRationalBasis

theorem tan_eighth : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  let t := Real.tan (Real.pi / 8)
  have ht : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have double := Real.tan_two_mul (x := Real.pi / 8)
  rw [show (2 : ℝ) * (Real.pi / 8) = Real.pi/4 by ring, Real.tan_pi_div_four] at double
  change (1 : ℝ) = 2 * t / (1 - t^2) at double
  have hn : 1 - t^2 ≠ 0 := by
    intro h
    simp [h] at double
  have equation := (div_eq_iff hn).1 double.symm
  have sq : (t+1)^2 = 2 := by nlinarith
  have takeRoot := congrArg Real.sqrt sq
  rw [Real.sqrt_sq (by linarith)] at takeRoot
  linarith

theorem tan_three_eighths : Real.tan (3 * Real.pi / 8) = Real.sqrt 2 + 1 := by
  rw [show (3 : ℝ) * Real.pi / 8 = Real.pi/2 - Real.pi/8 by ring,
    Real.tan_pi_div_two_sub, tan_eighth]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hn : Real.sqrt 2 - 1 ≠ 0 := by
    intro hn
    nlinarith
  rw [← one_div]
  apply (div_eq_iff hn).2
  nlinarith

/-- Verify a bracket for arctangent from rational bounds on its argument. -/
theorem arctan_rational_bracket (x : ℝ) (xl xu lo hi : ℚ) (k : ℕ)
    (xl0 : 0 ≤ xl) (xu1 : xu < 1)
    (xlx : (xl : ℝ) ≤ x) (xxu : x ≤ (xu : ℝ))
    (left : lo ≤ atanPrefixQ xl (2*k))
    (right : atanPrefixQ xu (2*k) + xu^(2*(2*k)+1)/(2*(2*k)+1 : ℕ) ≤ hi) :
    (lo : ℝ) ≤ Real.arctan x ∧ Real.arctan x ≤ (hi : ℝ) := by
  have hxl0 : (0 : ℝ) ≤ xl := by exact_mod_cast xl0
  have hxu1 : (xu : ℝ) < 1 := by exact_mod_cast xu1
  have hxl1 := (xlx.trans xxu).trans_lt hxu1
  have hxu0 := hxl0.trans (xlx.trans xxu)
  have low := (arctan_two_mul_bounds hxl0 hxl1 k).1
  have high := (arctan_two_mul_bounds hxu0 hxu1 k).2
  have leftR : (lo : ℝ) ≤ (atanPrefixQ xl (2*k) : ℝ) := by exact_mod_cast left
  have rightR :
      (atanPrefixQ xu (2*k) : ℝ) + (xu : ℝ)^(2*(2*k)+1)/(2*(2*k)+1 : ℕ) ≤ (hi : ℝ) := by
    exact_mod_cast right
  rw [cast_atanPrefixQ] at leftR rightR
  exact ⟨leftR.trans (low.trans (Real.arctan_mono xlx)),
    (Real.arctan_mono xxu).trans (high.trans rightR)⟩

private def atanhPrefixQ (t : ℚ) (K : ℕ) : ℚ :=
  2 * ∑ j ∈ Finset.range K, t ^ (2*j+1) / (2*j+1 : ℕ)

private theorem cast_atanhPrefixQ (t : ℚ) (K : ℕ) :
    (atanhPrefixQ t K : ℝ) = atanhPartial (t : ℝ) K := by
  unfold atanhPrefixQ atanhPartial
  push_cast
  rfl

/-- The exact atanh rational computation encloses a logarithm for arguments from one to two. -/
theorem log_rational_bracket (y lo hi : ℚ) (K : ℕ)
    (hy1 : 1 ≤ y) (hy2 : y < 2)
    (left : lo ≤ atanhPrefixQ ((y-1)/(y+1)) K)
    (right : atanhPrefixQ ((y-1)/(y+1)) K +
      2 * ((y-1)/(y+1))^(2*K+1) / ((2*K+1 : ℕ)*(1-((y-1)/(y+1))^2)) ≤ hi) :
    (lo : ℝ) ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ (hi : ℝ) := by
  have h1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have h2 : (y : ℝ) < 2 := by exact_mod_cast hy2
  have h := log_expansion_remainder_bound h1 h2 K
  have leftR : (lo : ℝ) ≤ (atanhPrefixQ ((y-1)/(y+1)) K : ℝ) := by exact_mod_cast left
  have rightR := (show ((atanhPrefixQ ((y-1)/(y+1)) K +
      2 * ((y-1)/(y+1))^(2*K+1) / ((2*K+1 : ℕ)*(1-((y-1)/(y+1))^2))) : ℝ) ≤ (hi : ℝ)
        by exact_mod_cast right)
  push_cast at leftR rightR
  rw [cast_atanhPrefixQ] at leftR rightR
  push_cast at leftR rightR
  unfold logRemainder at h
  simp only [atanhParameter] at h
  constructor <;> linarith [h.1, h.2]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.NumericalPrimitives

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.CertifiedIntervals

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.NumericalPrimitives

def Enclosed (x : ℝ) (lo hi : ℚ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

theorem enclosed_rat (x : ℚ) : Enclosed (x : ℝ) x x := ⟨le_rfl, le_rfl⟩

theorem enclosed_add {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B) :
    Enclosed (x+y) (a+b) (A+B) := by
  constructor
  · exact_mod_cast add_le_add hx.1 hy.1
  · exact_mod_cast add_le_add hx.2 hy.2

theorem enclosed_sub {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B) :
    Enclosed (x-y) (a-B) (A-b) := by
  constructor
  · exact_mod_cast sub_le_sub hx.1 hy.2
  · exact_mod_cast sub_le_sub hx.2 hy.1

theorem enclosed_mul {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Enclosed (x*y) (a*b) (A*B) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have hb : (0 : ℝ) ≤ b := by exact_mod_cast b0
  constructor
  · exact_mod_cast mul_le_mul hx.1 hy.1 hb (ha.trans hx.1)
  · exact_mod_cast mul_le_mul hx.2 hy.2 (hb.trans hy.1) (ha.trans (hx.1.trans hx.2))

theorem enclosed_div {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B)
    (a0 : 0 ≤ a) (b0 : 0 < b) : Enclosed (x/y) (a/B) (A/b) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have hb : (0 : ℝ) < b := by exact_mod_cast b0
  constructor
  · exact_mod_cast div_le_div₀ (ha.trans hx.1) hx.1 (hb.trans_le hy.1) hy.2
  · exact_mod_cast div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hb hy.1

theorem enclosed_widen {x : ℝ} {l u lo hi : ℚ}
    (h : Enclosed x l u) (lower : lo ≤ l) (upper : u ≤ hi) : Enclosed x lo hi := by
  exact ⟨(show (lo : ℝ) ≤ (l : ℝ) by exact_mod_cast lower).trans h.1,
    h.2.trans (show (u : ℝ) ≤ (hi : ℝ) by exact_mod_cast upper)⟩

theorem enclosed_sqrt (x lo hi : ℚ) (hx : 0 ≤ x) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (loSq : lo^2 ≤ x) (hiSq : x ≤ hi^2) : Enclosed (Real.sqrt (x : ℝ)) lo hi := by
  have x0 : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have lo0 : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hi0 : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  exact ⟨(Real.le_sqrt lo0 x0).2 (by exact_mod_cast loSq),
    (Real.sqrt_le_sqrt (show (x : ℝ) ≤ (hi : ℝ)^2 by exact_mod_cast hiSq)).trans_eq
      (Real.sqrt_sq hi0)⟩

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals (angleEnd)

theorem angleEnd_inv {p v : ℝ} (hp : 1 < p) (hv : 0 < Real.tan v) :
    angleEnd p v =
      1/2 - Real.arctan (((Real.sqrt p - 1) / (Real.sqrt p + 1)) / Real.tan v)/Real.pi := by
  have pp : 0 < p := zero_lt_one.trans hp
  have root : 1 < Real.sqrt p := (Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)).2 (by simpa using hp)
  have fpos : 0 < ((Real.sqrt p - 1) / (Real.sqrt p + 1)) / Real.tan v := by positivity
  have inv : ((((1 + (Real.sqrt p)⁻¹) / (1 - (Real.sqrt p)⁻¹))) * Real.tan v) =
      ((((Real.sqrt p - 1) / (Real.sqrt p + 1)) / Real.tan v))⁻¹ := by
    field_simp [show Real.sqrt p ≠ 0 by linarith, show Real.sqrt p - 1 ≠ 0 by linarith, hv.ne']
    <;> ring
  unfold angleEnd
  rw [inv, Real.arctan_inv_of_pos fpos]
  field_simp [Real.pi_ne_zero]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.CertifiedIntervals

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.NumericalPrimitives D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.CertifiedIntervals

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals (angleEnd)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics (biasSums)

noncomputable def coefficientAtPrime (p : ℝ) : ℝ :=
  let f := biasSums p
  (Real.log p / Real.pi)^2 * (f.1^2 + f.2.1^2 + f.2.2^2)

noncomputable def quadraticLandauCoefficient : ℝ :=
  (coefficientAtPrime 2 + coefficientAtPrime 3)/32

private lemma pi_bounds :
    Enclosed Real.pi (314159265358979323846 / 10^20) (314159265358979323847 / 10^20) := by
  constructor
  · convert Real.pi_gt_d20.le using 1 <;> norm_num
  · convert Real.pi_lt_d20.le using 1 <;> norm_num


private theorem enclosed_zero : Enclosed (0 : ℝ) (0) (0) := by norm_num [Enclosed]
private theorem enclosed_one : Enclosed (1 : ℝ) (1) (1) := by norm_num [Enclosed]
private theorem enclosed_half : Enclosed (1/2 : ℝ) (1/2) (1/2) := by norm_num [Enclosed]
private theorem enclosed_two : Enclosed (2 : ℝ) (2) (2) := by norm_num [Enclosed]
private theorem enclosed_32 : Enclosed (32 : ℝ) (32) (32) := by norm_num [Enclosed]

private theorem root_2 : Enclosed (Real.sqrt 2) (1767766952966368811/1250000000000000000) (141421356237309504881/100000000000000000000) := by
  exact enclosed_sqrt 2 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem root_3 : Enclosed (Real.sqrt 3) (21650635094610966169/12500000000000000000) (173205080756887729353/100000000000000000000) := by
  exact enclosed_sqrt 3 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log_a : Enclosed (Real.log (3/2)) (40546510810816438197/100000000000000000000) (20273255405408219099/50000000000000000000) := by
  rw [show (3/2:ℝ) = ((3/2:ℚ) : ℝ) by norm_num]
  exact log_rational_bracket (3/2) _ _ 24 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

private theorem log_b : Enclosed (Real.log (4/3)) (28768207245178092743/100000000000000000000) (3596025905647261593/12500000000000000000) := by
  rw [show (4/3:ℝ) = ((4/3:ℚ) : ℝ) by norm_num]
  exact log_rational_bracket (4/3) _ _ 24 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

private theorem log_2 : Enclosed (Real.log 2) (3465735902799726547/5000000000000000000) (34657359027997265471/50000000000000000000) := by
  rw [show (2:ℝ) = (3/2)*(4/3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact enclosed_widen (enclosed_add log_a log_b)
    (by norm_num) (by norm_num)

private theorem log_3 : Enclosed (Real.log 3) (109861228866810969137/100000000000000000000) (5493061443340548457/5000000000000000000) := by
  rw [show (3:ℝ) = 2*(3/2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact enclosed_widen (enclosed_add log_2 log_a)
    (by norm_num) (by norm_num)

private theorem q_2_0 : Enclosed (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(Real.sqrt 2 - 1)) (41421356237309504879/100000000000000000000) (20710678118654752441/50000000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_2 (enclosed_one))
      (enclosed_add root_2 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_sub root_2 (enclosed_one)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_2_0 : Enclosed (Real.arctan (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(Real.sqrt 2 - 1))) (39269908169872415479/100000000000000000000) (39269908169872415483/100000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_2_0).1 (q_2_0).2 (by decide +kernel) (by decide +kernel)

private theorem angle_2_0 : Enclosed (angleEnd 2 (Real.pi/8)) (58904862254808623220/157079632679489661923) (235619449019234492889/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), tan_eighth]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_2_0 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem q_2_1 : Enclosed (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(1)) (17157287525380990239/100000000000000000000) (17157287525380990241/100000000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_2 (enclosed_one))
      (enclosed_add root_2 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_one) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_2_1 : Enclosed (Real.arctan (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(1))) (8495922736353048427/50000000000000000000) (16991845472706096857/100000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_2_1).1 (q_2_1).2 (by decide +kernel) (by decide +kernel)

private theorem angle_2_1 : Enclosed (angleEnd 2 (Real.pi/4)) (70043893603391782533/157079632679489661923) (280175574413567130139/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), Real.tan_pi_div_four]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_2_1 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem q_2_2 : Enclosed (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(Real.sqrt 2 + 1)) (17766952966368811/250000000000000000) (7106781186547524401/100000000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_2 (enclosed_one))
      (enclosed_add root_2 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_add root_2 (enclosed_one)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_2_2 : Enclosed (Real.arctan (((Real.sqrt 2-1)/(Real.sqrt 2+1))/(Real.sqrt 2 + 1))) (7094852730208196139/100000000000000000000) (7094852730208196141/100000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_2_2).1 (q_2_2).2 (by decide +kernel) (by decide +kernel)

private theorem angle_2_2 : Enclosed (angleEnd 2 (3*Real.pi/8)) (74992389974640732891/157079632679489661923) (299969559898562931569/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), tan_three_eighths]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_2_2 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem term_2_0 : Enclosed ((biasSums 2).1) (123095941734077468209/314159265358979323846) (246191883468154936431/628318530717958647694) := by
  unfold biasSums
  dsimp only
  exact enclosed_widen (enclosed_sub (enclosed_mul (enclosed_two) angle_2_1 (by norm_num) (by norm_num)) (enclosed_half))
    (by norm_num) (by norm_num)

private theorem square_2_0 : Enclosed ((biasSums 2).1^2) (7676402343809709313/50000000000000000000) (3838201171904854657/25000000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_2_0 term_2_0 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem term_2_1 : Enclosed ((biasSums 2).2.1) (30892474941215977575394781813051120143693/98696044010893586188492980594290323555562) (30892474941215977581176361802258321389883/98696044010893586188492980594290323555562) := by
  unfold biasSums
  dsimp only
  exact enclosed_widen (enclosed_sub
    (enclosed_mul (enclosed_two) (enclosed_sub (enclosed_add angle_2_0 angle_2_2) angle_2_1)
      (by norm_num) (by norm_num)) enclosed_half) (by norm_num) (by norm_num)

private theorem square_2_1 : Enclosed ((biasSums 2).2.1^2) (489864445845473199/5000000000000000000) (1959457783381892797/20000000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_2_1 term_2_1 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem term_2_2 : Enclosed ((biasSums 2).2.2) (29131838445828107809471854742028309592767/98696044010893586188492980594290323555562) (29131838445828107813334495448136222702167/98696044010893586188492980594290323555562) := by
  unfold biasSums
  dsimp only
  have change :
      2 * (angleEnd 2 (Real.pi/8) - angleEnd 2 (3*Real.pi/8)) + 1/2 =
        1/2 - 2 * (angleEnd 2 (3*Real.pi/8) - angleEnd 2 (Real.pi/8)) := by ring
  rw [change]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_mul enclosed_two (enclosed_sub angle_2_2 angle_2_0)
      (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem square_2_2 : Enclosed ((biasSums 2).2.2^2) (8712369679515711943/100000000000000000000) (8712369679515711947/100000000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_2_2 term_2_2 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem coefficient_2 : Enclosed (coefficientAtPrime 2) (1648427017167773627/100000000000000000000) (412106754291943407/25000000000000000000) := by
  unfold coefficientAtPrime
  rw [pow_two]
  exact enclosed_widen
    (enclosed_mul
      (enclosed_mul (enclosed_div log_2 pi_bounds (by norm_num) (by norm_num))
        (enclosed_div log_2 pi_bounds (by norm_num) (by norm_num))
        (by norm_num) (by norm_num))
      (enclosed_add (enclosed_add square_2_0 square_2_1) square_2_2)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem q_3_0 : Enclosed (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(Real.sqrt 2 - 1)) (12937731487882694117/20000000000000000000) (64688657439413470589/100000000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_3 (enclosed_one))
      (enclosed_add root_3 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_sub root_2 (enclosed_one)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_3_0 : Enclosed (Real.arctan (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(Real.sqrt 2 - 1))) (57418340600154451503/100000000000000000000) (28709170300077225753/50000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_3_0).1 (q_3_0).2 (by decide +kernel) (by decide +kernel)

private theorem angle_3_0 : Enclosed (angleEnd 3 (Real.pi/8)) (99661292079335210417/314159265358979323846) (199322584158670420841/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), tan_eighth]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_3_0 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem q_3_1 : Enclosed (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(1)) (13397459621556135323/50000000000000000000) (3349364905389033831/12500000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_3 (enclosed_one))
      (enclosed_add root_3 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_one) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_3_1 : Enclosed (Real.arctan (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(1))) (6544984694978735913/25000000000000000000) (5235987755982988731/20000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_3_1).1 (q_3_1).2 (by decide +kernel) (by decide +kernel)

private theorem angle_3_1 : Enclosed (angleEnd 3 (Real.pi/4)) (65449846949787359134/157079632679489661923) (261799387799149436543/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), Real.tan_pi_div_four]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_3_1 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem q_3_2 : Enclosed (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(Real.sqrt 2 + 1)) (11098818953188929293/100000000000000000000) (5549409476594464647/50000000000000000000) := by
  exact enclosed_widen
    (enclosed_div (enclosed_div (enclosed_sub root_3 (enclosed_one))
      (enclosed_add root_3 (enclosed_one)) (by norm_num) (by norm_num))
      (enclosed_add root_2 (enclosed_one)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem arctan_3_2 : Enclosed (Real.arctan (((Real.sqrt 3-1)/(Real.sqrt 3+1))/(Real.sqrt 2 + 1))) (11053579700073839883/100000000000000000000) (2210715940014767977/20000000000000000000) := by
  exact arctan_rational_bracket _ _ _ _ _ 40 (by norm_num) (by norm_num)
    (q_3_2).1 (q_3_2).2 (by decide +kernel) (by decide +kernel)

private theorem angle_3_2 : Enclosed (angleEnd 3 (3*Real.pi/8)) (73013026489707911019/157079632679489661923) (292052105958831644081/628318530717958647694) := by
  rw [angleEnd_inv (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])), tan_three_eighths]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_div arctan_3_2 pi_bounds (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem term_3_0 : Enclosed ((biasSums 3).1) (104719755119659774613/314159265358979323846) (209439510239319549239/628318530717958647694) := by
  unfold biasSums
  dsimp only
  exact enclosed_widen (enclosed_sub (enclosed_mul (enclosed_two) angle_3_1 (by norm_num) (by norm_num)) (enclosed_half))
    (by norm_num) (by norm_num)

private theorem square_3_0 : Enclosed ((biasSums 3).1^2) (1111111111111111111/10000000000000000000) (1388888888888888889/12500000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_3_0 term_3_0 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem term_3_1 : Enclosed ((biasSums 3).2.1) (22775186315452451442823017415754919426611/98696044010893586188492980594290323555562) (22775186315452451448038869379658875078239/98696044010893586188492980594290323555562) := by
  unfold biasSums
  dsimp only
  exact enclosed_widen (enclosed_sub
    (enclosed_mul (enclosed_two) (enclosed_sub (enclosed_add angle_3_0 angle_3_2) angle_3_1)
      (by norm_num) (by norm_num)) enclosed_half) (by norm_num) (by norm_num)

private theorem square_3_1 : Enclosed ((biasSums 3).2.1^2) (5325058536091951031/100000000000000000000) (2662529268045975517/50000000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_3_1 term_3_1 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem term_3_2 : Enclosed ((biasSums 3).2.2) (20216183559618685281282586771307515550653/98696044010893586188492980594290323555562) (20216183559618685284561123265497765371895/98696044010893586188492980594290323555562) := by
  unfold biasSums
  dsimp only
  have change :
      2 * (angleEnd 3 (Real.pi/8) - angleEnd 3 (3*Real.pi/8)) + 1/2 =
        1/2 - 2 * (angleEnd 3 (3*Real.pi/8) - angleEnd 3 (Real.pi/8)) := by ring
  rw [change]
  exact enclosed_widen (enclosed_sub enclosed_half
    (enclosed_mul enclosed_two (enclosed_sub angle_3_2 angle_3_0)
      (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num)

private theorem square_3_2 : Enclosed ((biasSums 3).2.2^2) (4195646149429057109/100000000000000000000) (524455768678632139/12500000000000000000) := by
  rw [pow_two]
  exact enclosed_widen (enclosed_mul term_3_2 term_3_2 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private theorem coefficient_3 : Enclosed (coefficientAtPrime 3) (126152719113408631/5000000000000000000) (2523054382268172623/100000000000000000000) := by
  unfold coefficientAtPrime
  rw [pow_two]
  exact enclosed_widen
    (enclosed_mul
      (enclosed_mul (enclosed_div log_3 pi_bounds (by norm_num) (by norm_num))
        (enclosed_div log_3 pi_bounds (by norm_num) (by norm_num))
        (by norm_num) (by norm_num))
      (enclosed_add (enclosed_add square_3_0 square_3_1) square_3_2)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-- Each of the three even-mask Poisson means is strictly positive on both clocks. -/
theorem positive_even_biasSums :
    (0 < (biasSums 2).1 ∧ 0 < (biasSums 2).2.1 ∧ 0 < (biasSums 2).2.2) ∧
    (0 < (biasSums 3).1 ∧ 0 < (biasSums 3).2.1 ∧ 0 < (biasSums 3).2.2) := by
  exact ⟨⟨lt_of_lt_of_le (by norm_num) term_2_0.1,
    lt_of_lt_of_le (by norm_num) term_2_1.1, lt_of_lt_of_le (by norm_num) term_2_2.1⟩,
    ⟨lt_of_lt_of_le (by norm_num) term_3_0.1,
    lt_of_lt_of_le (by norm_num) term_3_1.1, lt_of_lt_of_le (by norm_num) term_3_2.1⟩⟩

theorem quadratic_landau_coefficient_interval :
    0.00130358793732373 < quadraticLandauCoefficient ∧
      quadraticLandauCoefficient < 0.00130358793732374 := by
  have h := enclosed_div (enclosed_add coefficient_2 coefficient_3) (enclosed_32)
    (by norm_num) (by norm_num)
  obtain ⟨hl,hr⟩ := h
  unfold quadraticLandauCoefficient
  norm_num at hl hr ⊢
  constructor <;> linarith

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient
