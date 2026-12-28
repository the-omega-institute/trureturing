/- GID: D5/S3/Arith/CyclotomicFields/GoldenEigenfieldNorm
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenEigenfieldNorm
   mirror-E: none(waiver:finite-eigenfield-grade-and-trace-arithmetic)
   anchors: []
   utility: none
   digest: Exact nonresonant valuation grade, finite closest-root margin, trace exponent and deep norm-ratio arithmetic. -/
import Mathlib.Tactic
open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenEigenfieldNorm

theorem interior_grade_gt (e m i v : ℕ) (hm : 0 < m) (hi : 0 < i) (hv : 1 ≤ v) :
    e < e*v+i*m := by
  have h1 := Nat.mul_le_mul_left e hv
  have h2 := Nat.mul_pos hi hm
  simp only [mul_one] at h1
  omega

theorem nonresonant_grade (e l m i v : ℕ) (hm : 0 < m) (hi : 0 < i) (hv : 1 ≤ v) :
    min e (l*m) < e*v+i*m :=
  lt_of_le_of_lt (min_le_left _ _) (interior_grade_gt e m i v hm hi hv)

theorem derivative_lower_grade (e i v : ℕ) (hv : 1 ≤ v) :
    e≤e*v+(i-1) := by
  have h := Nat.mul_le_mul_left e hv
  simpa using le_trans h (Nat.le_add_right (e*v) (i-1))

theorem derivative_tame_min (e i v : ℕ) (he : 0<e) (hv : 1 ≤ v) :
    e-1 < e*v+(i-1) := by
  exact lt_of_lt_of_le (by omega : e-1<e) (derivative_lower_grade e i v hv)

theorem trace_ideal_exponent (e j d s : ℕ) (he : 0<e) :
    e*s≤j+d ↔ s≤(j+d)/e := by
  rw [Nat.le_div_iff_mul_le he, mul_comm]

theorem norm_ratio_shift (e a d : ℕ) (he : 0<e) (ha : 0<a) (hd : 0<d) :
    (e*a-1+d)/e = a+(d-1)/e := by
  have hpos := Nat.mul_pos he ha
  have h : e*a-1+d=e*a+(d-1) := by omega
  rw [h,Nat.mul_add_div he]

theorem finite_cutoff (l e d : ℕ) (hl : 0<l) :
    2*e*d<l*((2*e*d)/l+1) := by
  have h := Nat.div_add_mod (2*e*d) l
  have hmod := Nat.mod_lt (2*e*d) hl
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem finite_cutoff_upper (l e d D : ℕ) (hl : 0<l) (h : d≤D) :
    2*e*d<l*((2*e*D)/l+1) :=
  lt_of_le_of_lt (Nat.mul_le_mul_left (2*e) h) (finite_cutoff l e D hl)

theorem closest_root_margin {I : Type*} [Fintype I] (t d : ℚ) (a b : I→ℚ)
    (hab : ∀ i, a i≤b i) (hb0 : ∀ i, 0≤b i)
    (hsum : ∑ i,b i=d) (h : 2*d<t+∑ i,a i) :
    ∀ i,b i<t := by
  have hle : ∑ i,a i≤∑ i,b i := Finset.sum_le_sum (fun i _=>hab i)
  rw [hsum] at hle
  have ht : d<t := by linarith
  intro i
  have hi : b i≤∑ j,b j := Finset.single_le_sum (fun j _=>hb0 j) (Finset.mem_univ i)
  rw [hsum] at hi
  exact lt_of_le_of_lt hi ht

theorem wild_different_gap (p : ℕ) (hp : 1<p) : p<2*p-1 := by omega

end D5.S3.Arith.CyclotomicFields.GoldenEigenfieldNorm
