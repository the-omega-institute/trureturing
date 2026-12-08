/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf
   mirror-E: none(waiver:exact-half-chart-elimination-certificate)
   anchors: []
   utility: none
   digest: A literal Bezout certificate excludes the residual exact-half one-swap polynomial intersection. -/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RTExactHalf
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def M (s z : R) : R :=
  -16*s^4*z + 8*s^4 + 16*s^3*z^2 + 4*s^3 - 32*s^2*z^2 + 32*s*z^4 - 4*s*z^2 + 4*s*z - s - 4*z^3 + 2*z^2

def C (s z : R) : R :=
  6*s^2*z - 3*s^2 + 4*s*z^2 - 6*s*z - s + 6*z^3 + z^2

def BM (s z : R) : R :=
  1536*s^9 + 1024*s^8*z - 3328*s^8 + 1536*s^7*z^2 - 512*s^7*z + 8032*s^7 - 2304*s^6*z^2 + 2880*s^6*z - 7744*s^6 + 5472*s^5*z^2 + 192*s^5*z + 7904*s^5 - 3456*s^4*z^2 + 1840*s^4*z - 4104*s^4 + 3552*s^3*z^2 + 288*s^3*z + 2098*s^3 - 1248*s^2*z^2 + 368*s^2*z - 482*s^2 + 594*s*z^2 - 12*s*z + 46*s - 108*z^2 + 3

def BC (s z : R) : R :=
  4096*s^11 - 4096*s^10*z - 8192*s^10 + 14336*s^9*z + 19712*s^9 - 8192*s^8*z^3 - 4096*s^8*z^2 - 27904*s^8*z - 17024*s^8 + 12288*s^7*z^3 + 3072*s^7*z^2 + 35840*s^7*z + 17536*s^7 - 29184*s^6*z^3 - 9984*s^6*z^2 - 26944*s^6*z - 8928*s^6 + 18432*s^5*z^3 + 3392*s^5*z^2 + 17408*s^5*z + 4912*s^5 - 18944*s^4*z^3 - 5120*s^4*z^2 - 4944*s^4*z - 1864*s^4 + 6656*s^3*z^3 + 1408*s^3*z^2 + 640*s^3*z + 568*s^3 - 3168*s^2*z^3 - 624*s^2*z^2 + 716*s^2*z - 302*s^2 + 576*s*z^3 + 300*s*z^2 - 296*s*z + 52*s - 72*z^2 + 48*z - 6

def quartic (s : R) : R := 16*s^4-16*s^3+16*s^2-8*s+3

theorem exact_bezout (s z : R) :
    BM s z*M s z+BC s z*C s z = s*(12*s-1)^2*quartic s := by
  unfold BM M BC C quartic
  ring

theorem quartic_positive (s : R) : 0 < quartic s := by
  have he : quartic s=(4*s^2-2*s)^2+12*(s-1/3)^2+5/3 := by unfold quartic; ring
  rw [he]
  positivity

theorem no_exact_half_common (s z : R) (hs : 1/4<s)
    (hm : M s z=0) (hc : C s z=0) : False := by
  have h := exact_bezout s z
  rw [hm,hc,mul_zero,mul_zero,zero_add] at h
  have hpos : 0 < s*(12*s-1)^2*quartic s := by
    have h1 : 0 < s := by linarith
    have h2 : 0 < 12*s-1 := by linarith
    exact mul_pos (mul_pos h1 (pow_pos h2 2)) (quartic_positive s)
  linarith

end RTExactHalf
#print axioms RTExactHalf.exact_bezout
#print axioms RTExactHalf.no_exact_half_common

namespace RTExactHalf
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem square_coefficient_forces_factor (W f H A B C : R) (hW : W ≠ 0)
    (hH : H ≠ 0) (h0 : A^2=W^2) (h1 : 2*A*B=0)
    (h2 : B^2+2*A*C=2*W*f-4*H) (h4 : C^2=f^2) : H=W*f := by
  have hA : A ≠ 0 := by intro hh; rw [hh,zero_pow (by decide : (2:ℕ)≠0)] at h0; exact hW (by nlinarith)
  have hB : B=0 := by
    have he : (2*A)*B=0 := h1
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hA)
  have hsq : (A*C)^2=(W*f)^2 := by rw [mul_pow,mul_pow,h0,h4]
  have hsign : (A*C-W*f)*(A*C+W*f)=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hsign with hp|hn
  · rw [hB] at h2
    exfalso
    apply hH
    linarith
  · rw [hB] at h2
    linarith

end RTExactHalf
#print axioms RTExactHalf.square_coefficient_forces_factor
