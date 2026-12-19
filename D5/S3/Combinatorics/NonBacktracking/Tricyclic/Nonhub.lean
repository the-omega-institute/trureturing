/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub
   generality: E
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.large_optimum; premises=D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_translated_upper,D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_gap
   digest: A uniform strict bound on the fourteen nonhub tricyclic cores. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Core

/-! A common homogeneous estimate gives a strict comparison after translation by the base lengths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- Core 12 in the one-based enumeration, with three pendant loops and a central hub. -/
def hub : Core := 11

def total (c : Core) (x : Edge c → ℕ) : ℕ := ∑ e, x e

def baseTotal (c : Core) : ℕ := total c (base c)

def lengthValue (c : Core) (x : Edge c → ℕ) : ℚ := W c (fun e => x e)

private theorem coefficient_symm (c : Core) (e f : Edge c) :
    coefficient c e f = coefficient c f e := by
  by_cases h : e = f
  · subst f
    rfl
  · simp [coefficient, h, Ne.symm h, B, min_comm, max_comm]

private def bilinear (c : Core) (x y : Edge c → ℚ) : ℚ :=
  ∑ e, ∑ f, coefficient c e f * x e * y f

private theorem bilinear_symm (c : Core) (x y : Edge c → ℚ) :
    bilinear c x y = bilinear c y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [coefficient_symm c e f]
  ring

private theorem bilinear_add_left (c : Core) (x y z : Edge c → ℚ) :
    bilinear c (fun e => x e + y e) z = bilinear c x z + bilinear c y z := by
  simp only [bilinear, mul_add, add_mul, Finset.sum_add_distrib]

private def gradient (c : Core) (e : Edge c) : ℚ :=
  ∑ f, coefficient c e f * (base c f : ℚ)

private theorem translated_identity (c : Core) (y : Edge c → ℚ) :
    W c (fun e => (base c e : ℚ) + y e) =
      lengthValue c (base c) + (∑ e, gradient c e * y e) + W c y := by
  let b : Edge c → ℚ := fun e => base c e
  change bilinear c (fun e => b e + y e) (fun e => b e + y e) / 2 =
    bilinear c b b / 2 + (∑ e, gradient c e * y e) + bilinear c y y / 2
  have hg : bilinear c y b = ∑ e, gradient c e * y e := by
    unfold bilinear gradient
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    dsimp [b]
    ring
  rw [bilinear_add_left, bilinear_symm c b, bilinear_symm c y (fun e => b e + y e),
    bilinear_add_left, bilinear_add_left, bilinear_symm c b y, hg]
  ring

-- Only the two exceptional loop pairs require a square term in the comparison.
private def exceptionalSign (c : Core) (e : Edge c) : ℚ :=
  if c.val = 6 ∧ e.val = 3 ∨ c.val = 10 ∧ e.val = 0 then 1
  else if c.val = 6 ∧ e.val = 4 ∨ c.val = 10 ∧ e.val = 5 then -1
  else 0

set_option maxRecDepth 10000 in
private theorem coefficient_le (c : Core) (hc : c ≠ hub) (e f : Edge c) :
    coefficient c e f ≤ 12 - 2 * exceptionalSign c e * exceptionalSign c f := by
  revert hc e f
  fin_cases c <;> decide +kernel

/-- The exceptional pairs contribute a nonpositive square in the common bound. -/
theorem nonhub_homogeneous (c : Core) (hc : c ≠ hub) (y : Edge c → ℚ)
    (hy : ∀ e, 0 ≤ y e) :
    W c y ≤ 6 * (∑ e, y e) ^ 2 := by
  have hsum :
      (∑ e, ∑ f, coefficient c e f * y e * y f) ≤
      ∑ e, ∑ f, (12 - 2 * exceptionalSign c e * exceptionalSign c f) * y e * y f := by
    exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coefficient_le c hc e f) (hy e)) (hy f)
  have hexp :
      (∑ e, ∑ f, (12 - 2 * exceptionalSign c e * exceptionalSign c f) * y e * y f) =
      12 * (∑ e, y e) ^ 2 - 2 * (∑ e, exceptionalSign c e * y e) ^ 2 := by
    simp only [pow_two]
    rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  rw [hexp] at hsum
  unfold W
  nlinarith [sq_nonneg (∑ e, exceptionalSign c e * y e)]

private def gradientBound (c : Core) : ℚ :=
  match c.val with
  | 0 => 71
  | 1 => 534 / 5
  | 2 => 1342 / 21
  | 3 => 315 / 4
  | 4 => 55
  | 5 => 526 / 5
  | 6 => 249 / 2
  | 7 => 275 / 4
  | 8 => 94
  | 9 => 824 / 15
  | 10 => 122
  | 11 => 410 / 3
  | 12 => 466 / 5
  | 13 => 197 / 3
  | _ => 139 / 3

set_option maxRecDepth 10000 in
private theorem gradient_le (c : Core) (e : Edge c) : gradient c e ≤ gradientBound c := by
  revert e
  fin_cases c <;> decide +kernel

def translatedUpper (c : Core) (m : ℚ) : ℚ :=
  let excess := m - (baseTotal c : ℚ)
  lengthValue c (base c) + gradientBound c * excess + 6 * excess ^ 2

theorem nonhub_translated_upper (c : Core) (hc : c ≠ hub) (x : Edge c → ℕ)
    (hx : ∀ e, base c e ≤ x e) :
    lengthValue c x ≤ translatedUpper c (total c x : ℚ) := by
  let y : Edge c → ℚ := fun e => (x e : ℚ) - (base c e : ℚ)
  have hy : ∀ e, 0 ≤ y e := fun e => sub_nonneg.mpr (by exact_mod_cast hx e)
  have he : (∑ e, y e) = (total c x : ℚ) - (baseTotal c : ℚ) := by
    simp [y, total, baseTotal, Finset.sum_sub_distrib]
  have hgrad : (∑ e, gradient c e * y e) ≤ gradientBound c * (∑ e, y e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (gradient_le c e) (hy e)
  have h := nonhub_homogeneous c hc y hy
  have hxy : (fun e => (x e : ℚ)) = fun e => (base c e : ℚ) + y e := by
    funext e
    dsimp [y]
    ring
  unfold lengthValue
  rw [hxy, translated_identity]
  unfold translatedUpper
  rw [← he]
  linarith

/-- A lower bound for the balanced hub, uniform over the three residue classes. -/
def hubFloor (m : ℚ) : ℚ := 55 / 9 * m ^ 2 - 10 * m - 37 / 9

set_option maxRecDepth 10000 in
private theorem gap_at_twelve (c : Core) (hc : c ≠ hub) :
    61 / 18 ≤ hubFloor 12 - translatedUpper c 12 ∧
    1 / 6 ≤ 2 * (55 / 9 : ℚ) * 12 - 10 -
      (gradientBound c + 12 * (12 - (baseTotal c : ℚ))) := by
  revert hc
  fin_cases c <;> decide +kernel

/-- The strict gap in the quadratic numerator for every edge count at least twelve. -/
theorem nonhub_gap (c : Core) (hc : c ≠ hub) (x : Edge c → ℕ)
    (hx : ∀ e, base c e ≤ x e) (hm : 12 ≤ total c x) :
    let m : ℚ := total c x
    0 < 61 / 18 + (m - 12) / 6 + (m - 12) ^ 2 / 9 ∧
    lengthValue c x + (61 / 18 + (m - 12) / 6 + (m - 12) ^ 2 / 9) ≤ hubFloor m := by
  let m : ℚ := total c x
  let t := m - 12
  have ht : 0 ≤ t := by
    apply sub_nonneg.mpr
    dsimp [m]
    exact_mod_cast hm
  obtain ⟨h₀, h₁⟩ := gap_at_twelve c hc
  have hexpand :
      hubFloor m - translatedUpper c m =
        (hubFloor 12 - translatedUpper c 12) +
          (2 * (55 / 9 : ℚ) * 12 - 10 -
            (gradientBound c + 12 * (12 - (baseTotal c : ℚ)))) * t + t ^ 2 / 9 := by
    dsimp [hubFloor, translatedUpper, t]
    ring
  have hlin := mul_le_mul_of_nonneg_right h₁ ht
  have hle := nonhub_translated_upper c hc x hx
  change 0 < 61 / 18 + t / 6 + t ^ 2 / 9 ∧
    lengthValue c x + (61 / 18 + t / 6 + t ^ 2 / 9) ≤ hubFloor m
  constructor <;> linarith [sq_nonneg t]

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
