/- GID: D5/S3/Geometry/AngularReadouts/SphericalCapStars
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SphericalCapStars
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In a uniform isosceles right spherical cap patch, paired hypotenuse rays force the interior vertex types and give the two possible closed face counts. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.SphericalCapStars
set_option autoImplicit false
open scoped BigOperators

/-- The flags are rays out of an interior vertex. A corner sees either no
    hypotenuse or exactly one of its two boundary rays as a hypotenuse. -/
structure Star (ι : Type*) where
  next : Equiv.Perm ι
  hypotenuse : ι → Bool
  disjoint : ∀ i, ¬ (hypotenuse i = true ∧ hypotenuse (next i) = true)

variable {ι : Type*} [Fintype ι]

def baseCorners (s : Star ι) : ℕ :=
  ∑ i, (s.hypotenuse i || s.hypotenuse (s.next i)).toNat

def pivots (s : Star ι) : ℕ :=
  ∑ i, (!(s.hypotenuse i || s.hypotenuse (s.next i))).toNat

theorem paired_base_count (s : Star ι) :
    baseCorners s = 2 * ∑ i, (s.hypotenuse i).toNat := by
  have split (i : ι) : (s.hypotenuse i || s.hypotenuse (s.next i)).toNat =
      (s.hypotenuse i).toNat + (s.hypotenuse (s.next i)).toNat := by
    have dis := s.disjoint i
    cases a : s.hypotenuse i <;> cases b : s.hypotenuse (s.next i) <;> simp_all
  unfold baseCorners
  simp_rw [split]
  rw [Finset.sum_add_distrib, Equiv.sum_comp s.next (fun i => (s.hypotenuse i).toNat), two_mul]

/-- The book's base angle is arctan(1/s) for s the step cosine. -/
theorem normalized_base_range {s : ℝ} (hs : 0 < s) (small : s < 1) :
    1/2 < 2 * Real.arctan (1/s) / Real.pi ∧ 2 * Real.arctan (1/s) / Real.pi < 1 := by
  have inv : (1 : ℝ) < 1/s := (lt_div_iff₀ hs).2 (by linarith)
  have lower := Real.arctan_strictMono inv
  rw [Real.arctan_one] at lower
  constructor
  · apply (lt_div_iff₀ Real.pi_pos).2
    linarith
  · apply (div_lt_iff₀ Real.pi_pos).2
    linarith [Real.arctan_lt_pi_div_two (1/s)]

/-- Angles are measured in units of π/2.  The strict bound 1/2 < t < 1
    is the nondegenerate acute-step range for an isosceles right cap. -/
theorem angle_cases (r b : ℕ) (t : ℝ) (lo : 1/2 < t) (hi : t < 1)
    (evenBase : Even b) (angles : (r : ℝ) + b*t = 4) :
    (b = 0 ∧ r = 4) ∨ (b = 4 ∧ r = 1 ∧ t = 3/4) ∨ (b = 6 ∧ r = 0 ∧ t = 2/3) := by
  obtain ⟨k,rfl⟩ := evenBase
  have hr : r ≤ 4 := by
    have := mul_nonneg (show (0 : ℝ) ≤ ↑(k+k) by positivity) (le_of_lt (by linarith : 0 < t))
    exact_mod_cast (show (r : ℝ) ≤ 4 by linarith)
  have hk : k ≤ 3 := by
    by_contra! bad
    have four : (4 : ℝ) ≤ k := by exact_mod_cast bad
    push_cast at angles
    nlinarith [mul_nonneg (sub_nonneg.mpr four) (show 0 ≤ 2*t by linarith)]
  push_cast at angles
  interval_cases k <;> interval_cases r <;> norm_num at * <;> linarith

theorem interior_cases (s : Star ι) (t : ℝ) (lo : 1/2 < t) (hi : t < 1)
    (angles : (pivots s : ℝ) + (baseCorners s : ℝ)*t = 4) :
    (baseCorners s = 0 ∧ pivots s = 4) ∨
    (baseCorners s = 4 ∧ pivots s = 1 ∧ t = 3/4) ∨
    (baseCorners s = 6 ∧ pivots s = 0 ∧ t = 2/3) := by
  apply angle_cases _ _ t lo hi _ angles
  exact ⟨_,(paired_base_count s).trans (two_mul _)⟩

/-- In the same units the excess per face is 2t−1 and total unit-sphere
    area is 8. A closed tiling has a vertex carrying a base corner. -/
theorem closed_counts (F : ℕ) (s : Star ι) (t : ℝ) (lo : 1/2 < t) (hi : t < 1)
    (hasBase : 0 < baseCorners s) (angles : (pivots s : ℝ) + (baseCorners s : ℝ)*t = 4)
    (area : (F : ℝ)*(2*t-1) = 8) :
    (t = 3/4 ∧ F = 16) ∨ (t = 2/3 ∧ F = 24) := by
  rcases interior_cases s t lo hi angles with h | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · omega
  · exact Or.inl ⟨rfl,by exact_mod_cast (show (F : ℝ) = 16 by linarith)⟩
  · exact Or.inr ⟨rfl,by exact_mod_cast (show (F : ℝ) = 24 by linarith)⟩

/-- A patch containing a base at an interior vertex already has bounded
    size, even if it has boundary or free cap labels. -/
theorem patch_bound (F : ℕ) (s : Star ι) (t : ℝ) (lo : 1/2 < t) (hi : t < 1)
    (hasBase : 0 < baseCorners s) (angles : (pivots s : ℝ) + (baseCorners s : ℝ)*t = 4)
    (area : (F : ℝ)*(2*t-1) ≤ 8) : F ≤ 24 := by
  rcases interior_cases s t lo hi angles with h | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · omega
  · exact_mod_cast (show (F : ℝ) ≤ 24 by linarith)
  · exact_mod_cast (show (F : ℝ) ≤ 24 by linarith)

end D5.S3.Geometry.AngularReadouts.SphericalCapStars
