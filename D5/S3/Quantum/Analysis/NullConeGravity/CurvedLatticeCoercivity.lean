/- GID: D5/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fundamental lattice axis attains the sharp curvature-to-momentum ratio. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity

/-- Angular lapse coefficient after factoring out the common curvature scale. -/
def angularWeight (y : ℝ) : ℝ := 4 - 11 * y + 8 * y ^ 2

/-- The dimensionless curvature contribution divided by squared momentum. -/
noncomputable def curvatureRatio (r t : ℝ) : ℝ := angularWeight (t / (r + t)) / (r + t)

def horizontal (r₀ : ℝ) (x y : ℤ) : ℝ := r₀ * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)

def vertical (t₀ : ℝ) (z : ℤ) : ℝ := t₀ * (z : ℝ) ^ 2

private theorem cast_sq_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ (n : ℝ) ^ 2 := by
  have habs : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (one_le_sq_iff_one_le_abs _).2 habs

private theorem gap_bound (r₀ t₀ r t : ℝ) (hr₀ : 0 < r₀) (ht₀ : 0 < t₀)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hR : 0 < r + t)
    (hrgap : r = 0 ∨ r₀ ≤ r) (htgap : t = 0 ∨ t₀ ≤ t) :
    curvatureRatio r t ≤ max (4 / r₀) (1 / t₀) ∧
      (0 < r → 0 < t → curvatureRatio r t < max (4 / r₀) (1 / t₀)) := by
  let m := max (4 / r₀) (1 / t₀)
  have hm : 0 < m := (div_pos (by norm_num) hr₀).trans_le (le_max_left _ _)
  have hy0 : 0 ≤ t / (r + t) := div_nonneg ht hR.le
  have hy1 : t / (r + t) ≤ 1 := (div_le_one hR).2 (by linarith)
  have chord : angularWeight (t / (r + t)) ≤ 4 - 3 * (t / (r + t)) := by
    unfold angularWeight
    nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  have hweight : angularWeight (t / (r + t)) * (r + t) ≤ 4 * r + t := by
    calc
      _ ≤ (4 - 3 * (t / (r + t))) * (r + t) := mul_le_mul_of_nonneg_right chord hR.le
      _ = 4 * r + t := by
        field_simp [hR.ne']
        ring
  have hleft : 4 * r ≤ m * r ^ 2 := by
    rcases hrgap with h | h
    · simp [h]
    · have hmax : 4 ≤ m * r₀ := (div_le_iff₀ hr₀).1 (le_max_left _ _)
      have hscaled := mul_le_mul_of_nonneg_right
        (hmax.trans (mul_le_mul_of_nonneg_left h hm.le)) hr
      nlinarith only [hscaled]
  have hright : t ≤ m * t ^ 2 := by
    rcases htgap with h | h
    · simp [h]
    · have hmax : 1 ≤ m * t₀ := (div_le_iff₀ ht₀).1 (le_max_right _ _)
      have hscaled := mul_le_mul_of_nonneg_right
        (hmax.trans (mul_le_mul_of_nonneg_left h hm.le)) ht
      simpa [pow_two, mul_assoc] using hscaled
  have hsharp : angularWeight (t / (r + t)) * (r + t) ≤ m * (r ^ 2 + t ^ 2) := by
    linarith only [hweight, hleft, hright, mul_add m (r ^ 2) (t ^ 2)]
  have hmix : m * (r ^ 2 + t ^ 2) ≤ m * (r + t) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hm.le
    nlinarith only [mul_nonneg hr ht]
  constructor
  · apply (div_le_iff₀ hR).2
    apply le_of_mul_le_mul_right _ hR
    simpa [m, pow_two, mul_assoc] using hsharp.trans hmix
  · intro hr' ht'
    have hmix' : m * (r ^ 2 + t ^ 2) < m * (r + t) ^ 2 := by
      apply mul_lt_mul_of_pos_left _ hm
      nlinarith only [mul_pos hr' ht']
    apply (div_lt_iff₀ hR).2
    apply lt_of_mul_lt_mul_right _ hR.le
    simpa [m, pow_two, mul_assoc] using hsharp.trans_lt hmix'

/-- A fundamental axis attains the sharp curvature ratio, while every mixed
integer mode has a strict gap below it. -/
theorem sharp_lattice_bound (r₀ t₀ : ℝ) (hr₀ : 0 < r₀) (ht₀ : 0 < t₀) :
    let sample : ℝ → ℝ → ℝ := curvatureRatio
    let m := max (4 / r₀) (1 / t₀)
    (∀ x y z : ℤ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      let r := horizontal r₀ x y
      let t := vertical t₀ z
      sample r t ≤ m ∧ (0 < r → 0 < t → sample r t < m)) ∧
    (sample (horizontal r₀ 1 0) (vertical t₀ 0) = m ∨
      sample (horizontal r₀ 0 0) (vertical t₀ 1) = m) := by
  dsimp only
  constructor
  · intro x y z h
    let r := horizontal r₀ x y
    let t := vertical t₀ z
    have hr : 0 ≤ r := mul_nonneg hr₀.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have ht : 0 ≤ t := mul_nonneg ht₀.le (sq_nonneg _)
    have hrx (hx : x ≠ 0) : r₀ ≤ r := by
      have hs : 1 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 :=
        le_add_of_le_of_nonneg (cast_sq_ge_one hx) (sq_nonneg _)
      simpa [r, horizontal] using mul_le_mul_of_nonneg_left hs hr₀.le
    have hry (hy : y ≠ 0) : r₀ ≤ r := by
      have hs : 1 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
        linarith only [cast_sq_ge_one hy, sq_nonneg (x : ℝ)]
      simpa [r, horizontal] using mul_le_mul_of_nonneg_left hs hr₀.le
    have htz (hz : z ≠ 0) : t₀ ≤ t := by
      simpa [t, vertical] using mul_le_mul_of_nonneg_left (cast_sq_ge_one hz) ht₀.le
    have hrG : r = 0 ∨ r₀ ≤ r := by
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · simp [r, horizontal, hx, hy]
        · exact Or.inr (hry hy)
      · exact Or.inr (hrx hx)
    have htG : t = 0 ∨ t₀ ≤ t := by
      by_cases hz : z = 0
      · simp [t, vertical, hz]
      · exact Or.inr (htz hz)
    have hR : 0 < r + t := by
      rcases h with hx | hy | hz
      · exact add_pos_of_pos_of_nonneg (hr₀.trans_le (hrx hx)) ht
      · exact add_pos_of_pos_of_nonneg (hr₀.trans_le (hry hy)) ht
      · exact add_pos_of_nonneg_of_pos hr (ht₀.trans_le (htz hz))
    exact gap_bound r₀ t₀ r t hr₀ ht₀ hr ht hR hrG htG
  · have left_axis : curvatureRatio (horizontal r₀ 1 0) (vertical t₀ 0) = 4 / r₀ := by
      norm_num [horizontal, vertical, curvatureRatio, angularWeight]
    have right_axis : curvatureRatio (horizontal r₀ 0 0) (vertical t₀ 1) = 1 / t₀ := by
      norm_num [horizontal, vertical, curvatureRatio, angularWeight, ht₀.ne']
    rw [left_axis, right_axis]
    exact (le_total (4 / r₀) (1 / t₀)).elim
      (fun h => Or.inr (max_eq_right h).symm) (fun h => Or.inl (max_eq_left h).symm)

end D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity
