/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/EqualWeightFourth
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/EqualWeightFourth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourth moment of 64 rational unit phases with equal weights cannot vanish. -/

import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.DyadicObstruction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Complex
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics

private theorem divisible_product {a b d : ℤ} (triple : PythagoreanTriple a b d)
    (coprime : a.gcd b = 1) : (4 : ℤ) ∣ a*b := by
  obtain ⟨u,v,legs,_,parity⟩ := triple.isPrimitiveClassified_of_coprime coprime
  have even_leg : (4 : ℤ) ∣ 2*u*v := by
    rcases parity with ⟨hu,_⟩ | ⟨_,hv⟩
    · obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero hu
      refine ⟨j*v,?_⟩
      rw [hj]
      ring
    · obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero hv
      refine ⟨u*j,?_⟩
      rw [hj]
      ring
  obtain ⟨j,hj⟩ := even_leg
  rcases legs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨(u^2-v^2)*j,?_⟩
    rw [hj]
    ring
  · refine ⟨j*(u^2-v^2),?_⟩
    rw [hj]
    ring

private theorem fourth_re (x y : ℝ) (unit : x^2+y^2=1) :
    (((⟨x,y⟩ : ℂ)^4).re) = 1 - 8*x^2*y^2 := by
  have square := congrArg (fun t : ℝ => t^2) unit
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
  simp only [pow_two, mul_re, mul_im]
  ring_nf at square ⊢
  linarith

private def admits_residue (q : ℚ) (size : ℕ) : Prop :=
  ∃ a b : ℤ, (b : ZMod 2) = 1 ∧ (a : ZMod 128) = size * (b : ZMod 128) ∧ q = (a : ℚ)/b

private theorem denominator_nonzero {b : ℤ} (h : (b : ZMod 2) = 1) : (b : ℚ) ≠ 0 := by
  have hb : b ≠ 0 := by
    intro z
    rw [z] at h
    norm_num at h
  exact_mod_cast hb

private theorem fourth_residue (x y : ℚ) (unit : x^2+y^2=1) :
    admits_residue (1 - 8*x^2*y^2) 1 := by
  obtain ⟨a,b,d,dpos,gcd,triple,hx,hy⟩ := primitive_coordinates x y unit
  obtain ⟨j,product⟩ := divisible_product triple gcd
  have dodd := (primitive_parity triple gcd).1
  have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
  refine ⟨d^4-8*(a*b)^2,d^4,?_,?_,?_⟩
  · simp [dodd]
  · have divisible : ((8*(a*b)^2 : ℤ) : ZMod 128) = 0 := by
      rw [product]
      push_cast
      ring_nf
      rw [show (128 : ZMod 128) = 0 by decide, mul_zero]
    simp only [Int.cast_sub, Nat.cast_one, one_mul, divisible, sub_zero]
  · rw [hx,hy]
    push_cast
    field_simp

private theorem admits_add {q r : ℚ} {m n : ℕ}
    (hq : admits_residue q m) (hr : admits_residue r n) :
    admits_residue (q+r) (m+n) := by
  obtain ⟨a,b,hb,ha,rfl⟩ := hq
  obtain ⟨c,d,hd,hc,rfl⟩ := hr
  have b0 := denominator_nonzero hb
  have d0 := denominator_nonzero hd
  refine ⟨a*d+c*b,b*d,by simp [hb,hd],?_,?_⟩
  · push_cast
    rw [ha,hc]
    ring
  · push_cast
    field_simp

private theorem admits_sum {K : Type*} [DecidableEq K] (f : K → ℚ)
    (h : ∀ i, admits_residue (f i) 1) (s : Finset K) :
    admits_residue (∑ i ∈ s, f i) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,1,by norm_num,by simp,by simp⟩
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm]
    exact admits_add (h k) ih

private theorem sixty_four_odd {b : ℤ} (h : (b : ZMod 2) = 1) :
    (64 : ZMod 128) * (b : ZMod 128) = 64 := by
  have odd : Odd b := by
    rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, h]
    exact one_ne_zero
  obtain ⟨j,rfl⟩ := odd
  push_cast
  ring_nf
  rw [show (128 : ZMod 128) = 0 by decide, mul_zero, add_zero]

def fourthSignal (x y : Fin 64 → ℚ) : ℂ :=
  ∑ i : Fin 64, (Complex.mk (x i : ℝ) (y i : ℝ))^4

/-- The fourth complex powers of 64 rational unit phases cannot sum to zero. -/
theorem equal_weight_fourth (x y : Fin 64 → ℚ) (unit : ∀ i, x i^2+y i^2=1) :
    fourthSignal x y ≠ 0 := by
  intro zero
  unfold fourthSignal at zero
  let f (i : Fin 64) : ℚ := 1-8*x i^2*y i^2
  have fourth (i : Fin 64) : ((Complex.mk (x i : ℝ) (y i : ℝ))^4).re = (f i : ℝ) := by
    have h : (x i : ℝ)^2 + (y i : ℝ)^2 = 1 := by exact_mod_cast unit i
    simpa [f] using fourth_re (x i : ℝ) (y i : ℝ) h
  have realZero := congrArg Complex.re zero
  change Complex.reCLM (∑ i : Fin 64, (Complex.mk (x i : ℝ) (y i : ℝ))^4) = 0 at realZero
  rw [map_sum] at realZero
  change (∑ i : Fin 64, ((Complex.mk (x i : ℝ) (y i : ℝ))^4).re) = 0 at realZero
  simp_rw [fourth] at realZero
  have ratZero : (∑ i : Fin 64, f i) = 0 := by exact_mod_cast realZero
  obtain ⟨a,b,hb,ha,ratio⟩ := admits_sum f (fun i => fourth_residue (x i) (y i) (unit i)) Finset.univ
  have a0 : a = 0 := by
    rw [ratZero, eq_comm, div_eq_zero_iff] at ratio
    exact_mod_cast ratio.resolve_right (denominator_nonzero hb)
  have residue : (a : ZMod 128) = (64 : ZMod 128) * (b : ZMod 128) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using ha
  rw [a0, Int.cast_zero, sixty_four_odd hb] at residue
  exact (by decide : (0 : ZMod 128) ≠ 64) residue

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics
