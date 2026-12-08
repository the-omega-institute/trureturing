/- GID: D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal signed diamond cap polynomial has a total collision and an exact affine root enclosure. -/

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DiamondGlobalCapZeros

def T (y : ℝ) := 14*y+8*y^2+16*y^3+8*y^6
def P (y : ℝ) := 18+20*y+4*y^2+4*y^3
def O (y : ℝ) := 4+10*y+16*y^2+16*y^3
def B (y : ℝ) := 18*y
def C (y : ℝ) := 3*y+5*y^2+10*y^3

theorem even_odd_gap (y : ℝ) : P y-O y = (1-y)*(12*y^2+24*y+14) := by
  unfold P O
  ring

theorem transfer_even_gap (y : ℝ) :
    T y-P y = (y-1)*(8*y^5+8*y^4+8*y^3+20*y^2+24*y+18) := by
  unfold T P
  ring

theorem transfer_odd_gap (y : ℝ) :
    T y-O y = (y-1)*(8*y^5+8*y^4+8*y^3+8*y^2+4) := by
  unfold T O
  ring

theorem lone_cap_gap (y : ℝ) : C y-B y = y*(y-1)*(10*y+15) := by
  unfold B C
  ring

noncomputable def weight (n : ℕ) (y : ℝ) (s : ℂ) : ℂ :=
  ((T y : ℂ)+(B y : ℂ)*s)^n - (T y : ℂ)^n +
    (n : ℂ)*s*((C y-B y : ℝ) : ℂ)*(T y : ℂ)^(n-1) +
    ((P y : ℂ)^n+(O y : ℂ)^n)/2

theorem uniform_total_collapse (n : ℕ) (s : ℂ) :
    weight n 1 s = (46+18*s)^n := by
  have ht : T 1 = 46 := by norm_num [T]
  have hp : P 1 = 46 := by norm_num [P]
  have ho : O 1 = 46 := by norm_num [O]
  have hb : B 1 = 18 := by norm_num [B]
  have hc : C 1 = 18 := by norm_num [C]
  simp only [weight, ht, hp, ho, hb, hc, sub_self, Complex.ofReal_ofNat, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero]
  ring

theorem affine_has_nonzero_on_disk (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (b : ℂ) + (a : ℂ)*(1-z) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  have hzr := (Complex.re_le_norm z).trans hz
  have hh := mul_nonneg ha (sub_nonneg.mpr hzr)
  linarith

/-- The exponential fixed point recovers its own seed, so distinct seeds
cannot enumerate the same physical zero even if their construction disks overlap. -/
theorem seed_recovered (x z ell : ℂ) (n : ℕ)
    (hx : x = z * Complex.exp (ell / (n : ℂ))) :
    x * Complex.exp (-(ell / (n : ℂ))) = z := by
  rw [hx, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- If the affine logarithm is evaluated at the constructed point, the point
is an exact polynomial zero, not only a perturbative approximation. -/
theorem seeded_power (x z ell u h : ℂ) (n : ℕ) (hn : n ≠ 0)
    (hz : z^n = u) (hl : Complex.exp ell = h)
    (hx : x = z * Complex.exp (ell / (n : ℂ))) :
    x^n = u*h := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hx, mul_pow, hz, ← Complex.exp_nat_mul]
  congr 2
  rw [mul_comm, div_mul_cancel₀ _ hnc, hl]

/-- Exact certificate for the entire closed-disk part of the unfolded root
cloud: the affine intercept is a hard inner exclusion, not an asymptotic mean. -/
theorem affine_radial_lower (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 < b)
    (x u : ℂ) (n : ℕ) (hx : ‖x‖ ≤ 1)
    (heq : x^n = u*((b : ℂ) + (a : ℂ)*(1-x))) :
    ‖u‖*b ≤ ‖x‖^n := by
  have hr : b ≤ ((b : ℂ) + (a : ℂ)*(1-x)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
    have h : x.re ≤ 1 := (Complex.re_le_norm x).trans hx
    linarith [mul_nonneg ha (sub_nonneg.mpr h)]
  have hnorm := hr.trans (Complex.re_le_norm _)
  calc
    ‖u‖*b ≤ ‖u‖*‖(b : ℂ) + (a : ℂ)*(1-x)‖ :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖x‖^n := by rw [← norm_mul, ← heq, norm_pow]

#print axioms affine_radial_lower
#print axioms seed_recovered
#print axioms seeded_power
#print axioms even_odd_gap
#print axioms transfer_even_gap
#print axioms transfer_odd_gap
#print axioms lone_cap_gap
#print axioms uniform_total_collapse
#print axioms affine_has_nonzero_on_disk

end DiamondGlobalCapZeros
