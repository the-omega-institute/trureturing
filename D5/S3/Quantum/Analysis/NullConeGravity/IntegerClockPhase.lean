/- GID: D5/S3/Quantum/Analysis/NullConeGravity/IntegerClockPhase
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/IntegerClockPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed integer clock phases select a sharp odd-multiple lattice. -/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase

private theorem phase_one_iff (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = 1 ↔
      ∃ n : ℤ, x = (2 * Real.pi) * (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith only [him]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

private theorem phase_neg_one_iff (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = -1 ↔
      ∃ n : ℤ, x = Real.pi * (2 * (n : ℝ) + 1) := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith only [him]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

private theorem gcd_lattice (t period : ℝ) (x y : ℤ) :
    (∃ k : ℤ, t * (Int.gcd x y : ℝ) = period * (k : ℝ)) ↔
      (∃ m : ℤ, t * (x : ℝ) = period * (m : ℝ)) ∧
      (∃ n : ℤ, t * (y : ℝ) = period * (n : ℝ)) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left x y
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right x y
    have hxu : (x : ℝ) = (Int.gcd x y : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hyv : (y : ℝ) = (Int.gcd x y : ℝ) * (v : ℝ) := by exact_mod_cast hv
    refine ⟨⟨k * u, ?_⟩, ⟨k * v, ?_⟩⟩
    · rw [hxu, ← mul_assoc, hk, Int.cast_mul, mul_assoc]
    · rw [hyv, ← mul_assoc, hk, Int.cast_mul, mul_assoc]
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have bezout : (Int.gcd x y : ℝ) =
        (x : ℝ) * (Int.gcdA x y : ℝ) + (y : ℝ) * (Int.gcdB x y : ℝ) := by
      exact_mod_cast Int.gcd_eq_gcd_ab x y
    refine ⟨m * Int.gcdA x y + n * Int.gcdB x y, ?_⟩
    rw [bezout, Int.cast_add, Int.cast_mul, Int.cast_mul]
    linear_combination (Int.gcdA x y : ℝ) * hm + (Int.gcdB x y : ℝ) * hn

/-- Three pair phases return to one and the cubic phase changes sign exactly
at the odd multiples of π / h when g / h is even.
Here g is the positive pair gcd and h is its gcd with |B|.
Whenever a sign-changing hold exists, the least positive hold is π / h. -/
theorem integer_clock_phase_iff (a b c B : ℤ) (t : ℝ)
    (hg : 0 < Int.gcd (Int.gcd a b : ℤ) c) :
    let g := Int.gcd (Int.gcd a b : ℤ) c
    let h := Int.gcd (g : ℤ) B
    (Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp (((t * (b : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp (((t * (c : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp (((t * (B : ℝ) : ℝ) : ℂ) * Complex.I) = -1) ↔
        Even (g / h) ∧ ∃ k : ℤ, t = (Real.pi / (h : ℝ)) * (2 * (k : ℝ) + 1) := by
  dsimp only
  let g := Int.gcd (Int.gcd a b : ℤ) c
  let h := Int.gcd (g : ℤ) B
  let q := g / h
  let r := B / (h : ℤ)
  change _ ↔ Even q ∧ ∃ k : ℤ, t = (Real.pi / (h : ℝ)) * (2 * (k : ℝ) + 1)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hh : 0 < h := Int.gcd_pos_of_ne_zero_left B hg0
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hq : h * q = g := Nat.mul_div_cancel'
    (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (g : ℤ) B))
  have hr : r * (h : ℤ) = B := Int.ediv_mul_cancel (Int.gcd_dvd_right (g : ℤ) B)
  have hqr : (h : ℝ) * (q : ℝ) = (g : ℝ) := by exact_mod_cast hq
  have hrr : (r : ℝ) * (h : ℝ) = (B : ℝ) := by exact_mod_cast hr
  have pairLattice :
      (((∃ m : ℤ, t * (a : ℝ) = (2 * Real.pi) * (m : ℝ)) ∧
        (∃ n : ℤ, t * (b : ℝ) = (2 * Real.pi) * (n : ℝ))) ∧
        (∃ p : ℤ, t * (c : ℝ) = (2 * Real.pi) * (p : ℝ))) ↔
      (∃ k : ℤ, t * (g : ℝ) = (2 * Real.pi) * (k : ℝ)) := by
    rw [gcd_lattice t (2 * Real.pi) (Int.gcd a b : ℤ) c]
    rw [Int.cast_natCast, gcd_lattice t (2 * Real.pi) a b]
  simp only [phase_one_iff, phase_neg_one_iff, ← and_assoc, pairLattice]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hlattice : ∃ s : ℤ, t * (h : ℝ) = Real.pi * (s : ℝ) := by
      apply (gcd_lattice t Real.pi (g : ℤ) B).2
      refine ⟨⟨2 * m, ?_⟩, ⟨2 * n + 1, ?_⟩⟩
      · push_cast
        linarith only [hm]
      · push_cast
        exact hn
    obtain ⟨s, hs⟩ := hlattice
    have hsq : s * (q : ℤ) = 2 * m := by
      have hreal : Real.pi * ((s : ℝ) * (q : ℝ)) = Real.pi * (2 * (m : ℝ)) := by
        linear_combination (q : ℝ) * (-hs) + t * hqr + hm
      exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero hreal
    have hsr : s * r = 2 * n + 1 := by
      have hreal : Real.pi * ((s : ℝ) * (r : ℝ)) = Real.pi * (2 * (n : ℝ) + 1) := by
        linear_combination (r : ℝ) * (-hs) + t * hrr + hn
      exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero hreal
    have hodd : Odd (s * r) := ⟨n, hsr⟩
    have heven : Even (s * (q : ℤ)) := ⟨m, hsq.trans (two_mul m)⟩
    have hso := (Int.odd_mul.mp hodd).1
    have hqe : Even (q : ℤ) := (Int.even_mul.mp heven).resolve_left
      (Int.not_even_iff_odd.mpr hso)
    refine ⟨even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp (even_iff_two_dvd.mp hqe)), ?_⟩
    obtain ⟨k, hk⟩ := hso
    have hkr : (s : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have ht := (eq_div_iff hh0).2 hs
    refine ⟨k, ?_⟩
    rw [ht, hkr]
    ring
  · rintro ⟨hqe, k, rfl⟩
    have hqInt : Even (q : ℤ) := even_iff_two_dvd.mpr
      (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hqe))
    have hcop : Int.gcd (q : ℤ) r = 1 := by
      have hq' : (g : ℤ) / (h : ℤ) = (q : ℤ) := by
        simp [q, Int.natCast_ediv]
      rw [← hq']
      exact Int.gcd_div_gcd_div_gcd hh
    have hro : Odd r := by
      apply Int.not_even_iff_odd.mp
      intro hre
      have hd : (2 : ℤ) ∣ (Int.gcd (q : ℤ) r : ℤ) :=
        Int.dvd_coe_gcd (even_iff_two_dvd.mp hqInt) (even_iff_two_dvd.mp hre)
      rw [hcop] at hd
      norm_num at hd
    have hqe' : Even ((2 * k + 1 : ℤ) * q) := hqInt.mul_left _
    have hro' : Odd ((2 * k + 1 : ℤ) * r) := (show Odd (2 * k + 1) from ⟨k, rfl⟩).mul hro
    obtain ⟨m, hm⟩ := hqe'
    obtain ⟨n, hn⟩ := hro'
    have hm' : (2 * (k : ℝ) + 1) * (q : ℝ) = (m : ℝ) + (m : ℝ) := by
      exact_mod_cast hm
    have hn' : (2 * (k : ℝ) + 1) * (r : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
    · rw [← hqr]
      field_simp
      linear_combination hm'
    · rw [← hrr]
      field_simp
      linear_combination hn'

end D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase
