/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/BoundedObstruction
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/BoundedObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourth complex moment cannot vanish for rational phases decoded from a bounded 64-way tree. -/

import D5.S3.Arith.Congruence.RationalTangentPanel
import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling.PrefixModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Complex
open D5.S3.Arith.Congruence.RationalTangentPanel (harmonic sharp_panel_size panelCount)
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling

private theorem clear_one (q : ℚ) (D : ℕ) (divisor : q.den ∣ D) :
    ∃ a : ℤ, (a:ℚ) = (D:ℚ)*q := by
  obtain ⟨j,rfl⟩ := divisor
  refine ⟨q.num*(j:ℤ),?_⟩
  push_cast
  have h : (q.den:ℚ)*q = (q.num:ℚ) := by
    calc
      _ = (q.den:ℚ)*((q.num:ℚ)/q.den) := congrArg ((q.den:ℚ)*·) (Rat.num_div_den q).symm
      _ = _ := by field_simp
  rw [← h]
  ring

private theorem clear_panel {n : ℕ} (x y : Fin n → ℚ) :
    ∃ (D : ℕ) (a b : Fin n → ℤ), 0 < D ∧
      (∀ i, (a i:ℚ) = (D:ℚ)*x i) ∧ (∀ i, (b i:ℚ) = (D:ℚ)*y i) := by
  let D := ∏ i, (x i).den*(y i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => Nat.mul_pos (x i).den_pos (y i).den_pos)
  have hd (i : Fin n) : ((x i).den*(y i).den) ∣ D :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose a ha using fun i => clear_one (x i) D ((dvd_mul_right _ _).trans (hd i))
  choose b hb using fun i => clear_one (y i) D ((dvd_mul_left _ _).trans (hd i))
  exact ⟨D,a,b,hD,ha,hb⟩

private theorem harmonic_components (a b : ℤ) :
    ((Complex.mk (a:ℝ) (b:ℝ))^4).re = ((harmonic a b).1:ℝ) ∧
    ((Complex.mk (a:ℝ) (b:ℝ))^4).im = ((harmonic a b).2:ℝ) := by
  constructor <;>
    norm_num [harmonic, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

/-- Clear the common coordinate denominator and apply the existing
integral panel theorem to the exact fourth complex moment. -/
theorem fourth_zero_implies_panel_count_dvd (N : ℕ) (x y : Fin N → ℚ)
    (unit : ∀ i, x i^2+y i^2=1)
    (zero : ∑ i, (Complex.mk (x i : ℝ) (y i : ℝ))^4 = 0) :
    2304 ∣ N := by
  obtain ⟨D,a,b,positive,ha,hb⟩ := clear_panel x y
  have circle (i : Fin N) : (a i)^2 + (b i)^2 = (D:ℤ)^2 := by
    suffices q : (a i:ℚ)^2 + (b i:ℚ)^2 = (D:ℚ)^2 by exact_mod_cast q
    rw [ha,hb]
    linear_combination (D:ℚ)^2 * unit i
  have point (i : Fin N) :
      Complex.mk (a i:ℝ) (b i:ℝ) = (D:ℂ) * Complex.mk (x i:ℝ) (y i:ℝ) := by
    have hax : (a i:ℝ) = (D:ℝ)*(x i:ℝ) := by exact_mod_cast ha i
    have hby : (b i:ℝ) = (D:ℝ)*(y i:ℝ) := by exact_mod_cast hb i
    exact Complex.ext (by simpa [Complex.mul_re] using hax) (by simpa [Complex.mul_im] using hby)
  have vanish : (∑ i, (Complex.mk (a i:ℝ) (b i:ℝ))^4) = 0 := by
    simp_rw [point,mul_pow]
    rw [← Finset.mul_sum,zero,mul_zero]
  have re := congrArg Complex.re vanish
  have im := congrArg Complex.im vanish
  rw [Complex.re_sum, Complex.zero_re] at re
  rw [Complex.im_sum, Complex.zero_im] at im
  simp_rw [(harmonic_components _ _).1] at re
  simp_rw [(harmonic_components _ _).2] at im
  have hre : ∑ i, (harmonic (a i) (b i)).1 = 0 := by exact_mod_cast re
  have him : ∑ i, (harmonic (a i) (b i)).2 = 0 := by exact_mod_cast im
  have bound := (sharp_panel_size (fun _ => 1) a b D positive circle
    (by simpa using hre) (by simpa using him)).1
  have count : panelCount (n := N) (fun _ => 1) = (N:ℤ) := by simp [panelCount]
  rw [count] at bound
  exact_mod_cast bound

/-- No equally weighted list of leaves of a bounded 64-way prefix
tree can have zero fourth moment on the rational unit circle. -/
theorem no_bounded_rational_phase_decoder (depth : ℕ) (x y : Fin (radix^depth) → ℚ)
    (unit : ∀ i, x i^2+y i^2=1) :
    (∑ i, (Complex.mk (x i : ℝ) (y i : ℝ))^4) ≠ 0 := by
  intro zero
  have full := fourth_zero_implies_panel_count_dvd _ x y unit zero
  have nine := (by decide : 9 ∣ 2304).trans full
  have cast := (ZMod.natCast_eq_zero_iff _ 9).mpr nine
  rw [Nat.cast_pow, show (radix:ZMod 9)=1 by decide, one_pow] at cast
  exact (by decide : (1:ZMod 9) ≠ 0) cast

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling
