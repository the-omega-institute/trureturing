/- GID: D5/S3/Arith/CyclotomicFields/SynchronizedTraceGraphVariance
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/SynchronizedTraceGraphVariance
   mirror-E: none(waiver:exact-finite-mathematical-certificate)
   anchors: []
   utility: none
   digest: Exact two-edge same-channel trace agreement variance and literal golden trace counterexample. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.SynchronizedTraceGraphVariance
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def collision (p : ι → ℝ) : ℝ := ∑ i, (p i)^2

def pathAgreement (p : ι → ℝ) : ℝ := ∑ i, (p i)^3

theorem path_gap_identity (p : ι → ℝ) (hm : ∑ i, p i = 1) :
    pathAgreement p - collision p ^ 2 =
      ∑ i, p i * (p i - collision p)^2 := by
  classical
  have h : ∑ i, p i * (p i - collision p)^2 =
      (∑ i, (p i)^3) - (∑ i, (p i)^2 * (2 * collision p)) +
      (∑ i, p i * collision p ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h, ← Finset.sum_mul, ← Finset.sum_mul, hm]
  unfold collision pathAgreement
  ring

theorem path_gap_nonneg (p : ι → ℝ) (hm : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) : collision p ^ 2 ≤ pathAgreement p := by
  have hh : 0 ≤ ∑ i, p i * (p i - collision p)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) (sq_nonneg _))
  rwa [← path_gap_identity p hm, sub_nonneg] at hh

theorem path_gap_eq_iff (p : ι → ℝ) (hm : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) :
    pathAgreement p = collision p ^ 2 ↔
      ∀ i, p i = 0 ∨ p i = collision p := by
  classical
  rw [← sub_eq_zero, path_gap_identity p hm]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hn i) (sq_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hp | hp
    · exact Or.inl hp
    · right
      have hz : p i - collision p = 0 :=
        (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hp
      exact sub_eq_zero.mp hz
  · intro h i _
    rcases h i with hp | hp <;> simp [hp]

end

def goldenMul7 (x y : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
    (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)

def goldenPow7 : ℕ → ZMod 7 × ZMod 7
  | 0 => (1,0)
  | n+1 => goldenMul7 (goldenPow7 n) (2,3)

def goldenTrace7 (k : Fin 4) : ZMod 7 :=
    2*(goldenPow7 k.val).1+(goldenPow7 k.val).2

theorem goldenTrace7_period_endpoint : goldenPow7 4 = (1,0) := by decide

theorem goldenTrace7_values :
    ∀ k : Fin 4, goldenTrace7 k =
      (if k.val = 0 then 2 else if k.val = 2 then 5 else 0) := by decide

def pairAgree7 (x : Fin 4 × Fin 4) : Prop :=
    goldenTrace7 x.1 = goldenTrace7 x.2

def pathAgree7 (x : Fin 4 × Fin 4 × Fin 4) : Prop :=
    goldenTrace7 x.1 = goldenTrace7 x.2.1 ∧
      goldenTrace7 x.2.1 = goldenTrace7 x.2.2

theorem pairCount7 :
    (Finset.univ.filter (fun x : Fin 4 × Fin 4 =>
      goldenTrace7 x.1 = goldenTrace7 x.2)).card = 6 := by decide

theorem pathCount7 :
    (Finset.univ.filter (fun x : Fin 4 × Fin 4 × Fin 4 =>
      goldenTrace7 x.1 = goldenTrace7 x.2.1 ∧
      goldenTrace7 x.2.1 = goldenTrace7 x.2.2)).card = 10 := by decide

theorem literal_path_strict :
    ((Finset.univ.filter (fun x : Fin 4 × Fin 4 × Fin 4 =>
      goldenTrace7 x.1 = goldenTrace7 x.2.1 ∧
      goldenTrace7 x.2.1 = goldenTrace7 x.2.2)).card : ℚ) / 64 >
    (((Finset.univ.filter (fun x : Fin 4 × Fin 4 =>
      goldenTrace7 x.1 = goldenTrace7 x.2)).card : ℚ) / 16)^2 := by
  rw [pathCount7, pairCount7]
  norm_num

#print axioms path_gap_eq_iff
#print axioms literal_path_strict

end D5.S3.Arith.CyclotomicFields.SynchronizedTraceGraphVariance
