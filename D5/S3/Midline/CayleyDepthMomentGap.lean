/- GID: D5/S3/Midline/CayleyDepthMomentGap
   digest: The first two centered fidelity moments distinguish one and two
     applications of a conjugate-paired phase on the small Cayley arc. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Midline.CayleyDepthMomentGap

open MeasureTheory

/-- The cosine of a doubled phase, written in its original cosine coordinate. -/
noncomputable def twiceCos (c : ℝ) : ℝ := 2 * c ^ 2 - 1

/-- Both successive doubling gaps are positive throughout the open short arc. -/
theorem doubling_gaps_pos {c : ℝ} (hlo : 1 / 2 < c) (hhi : c < 1) :
    0 < c - twiceCos c ∧ 0 < twiceCos c - twiceCos (twiceCos c) := by
  have factor (x : ℝ) : x - twiceCos x = (1 - x) * (2 * x + 1) := by
    unfold twiceCos
    ring
  have hleft : 0 < 1 - twiceCos c := by
    unfold twiceCos
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + c by linarith)]
  have hright : 0 < 2 * twiceCos c + 1 := by
    unfold twiceCos
    nlinarith [mul_pos (show 0 < 2 * c - 1 by linarith) (show 0 < 2 * c + 1 by linarith)]
  constructor
  · rw [factor c]
    exact mul_pos (sub_pos.mpr hhi) (by linarith)
  · rw [factor (twiceCos c)]
    exact mul_pos hleft hright

/-- The short phase interval gives strictly ordered first, second and fourth harmonics. -/
theorem cosine_depth_gaps_pos {θ : ℝ} (hpos : 0 < θ) (hshort : θ < Real.pi / 3) :
    0 < Real.cos θ - Real.cos (2 * θ) ∧
      0 < Real.cos (2 * θ) - Real.cos (4 * θ) := by
  have hlo := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hshort
  rw [Real.cos_pi_div_three] at hlo
  have hhi := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
    (show θ ≤ Real.pi by linarith [Real.pi_pos]) hpos
  rw [Real.cos_zero] at hhi
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ]
  exact doubling_gaps_pos hlo hhi

/-- Averaging two conjugate phases cancels the sine component at any reference. -/
theorem conjugate_pair_observation (θ α : ℝ) :
    (Real.cos (θ - α) + Real.cos (-θ - α)) / 2 = Real.cos θ * Real.cos α := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg]
  ring

/-- In any integrable preparation on positive short angles, the two mean gaps are positive. -/
theorem mean_depth_gaps_pos {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] (θ : ι → ℝ) (hpos : ∀ x, 0 < θ x)
    (hshort : ∀ x, θ x < Real.pi / 3)
    (h₁ : Integrable (fun x => Real.cos (θ x)) μ)
    (h₂ : Integrable (fun x => Real.cos (2 * θ x)) μ)
    (h₄ : Integrable (fun x => Real.cos (4 * θ x)) μ) :
    0 < (∫ x, Real.cos (θ x) ∂μ) - (∫ x, Real.cos (2 * θ x) ∂μ) ∧
    0 < (∫ x, Real.cos (2 * θ x) ∂μ) - (∫ x, Real.cos (4 * θ x) ∂μ) := by
  have positive_gap {f g : ι → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
      (hfg : ∀ x, 0 < f x - g x) : 0 < (∫ x, f x ∂μ) - (∫ x, g x ∂μ) := by
    rw [← integral_sub hf hg]
    apply (integral_pos_iff_support_of_nonneg (fun x => (hfg x).le) (hf.sub hg)).2
    have hs : Function.support (fun x => f x - g x) = Set.univ := by
      ext x
      simp [Function.mem_support, (hfg x).ne']
    change 0 < μ (Function.support (fun x => f x - g x))
    simp [hs]
  exact ⟨positive_gap h₁ h₂ (fun x => (cosine_depth_gaps_pos (hpos x) (hshort x)).1),
    positive_gap h₂ h₄ (fun x => (cosine_depth_gaps_pos (hpos x) (hshort x)).2)⟩

/-- For phase reference α (twice the spinor reference angle), the two absolute
    depth contrasts have a uniform positive lower bound when both gaps are positive. -/
theorem reference_gap_bound (A B α : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    min A B / 2 ≤ max |A * Real.cos α| |B * Real.cos (2 * α)| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
  by_cases hc : (1 : ℝ) / 2 ≤ |Real.cos α|
  · calc
      min A B / 2 ≤ A / 2 := by linarith [min_le_left A B]
      _ = A * (1 / 2) := by ring
      _ ≤ A * |Real.cos α| := mul_le_mul_of_nonneg_left hc hA
      _ ≤ _ := le_max_left _ _
  · have hs := (sq_le_sq₀ (abs_nonneg (Real.cos α)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)).2
        (le_of_lt (lt_of_not_ge hc))
    rw [sq_abs] at hs
    have hd : Real.cos (2 * α) ≤ -(1 / 2) := by
      rw [Real.cos_two_mul]
      nlinarith
    have hdabs : (1 : ℝ) / 2 ≤ |Real.cos (2 * α)| := by
      rw [abs_of_nonpos (show Real.cos (2 * α) ≤ 0 by linarith)]
      linarith
    calc
      min A B / 2 ≤ B / 2 := by linarith [min_le_right A B]
      _ = B * (1 / 2) := by ring
      _ ≤ B * |Real.cos (2 * α)| := mul_le_mul_of_nonneg_left hdabs hB
      _ ≤ _ := le_max_right _ _

theorem at_least_one_reference_gap_ne_zero (A B α : ℝ) (hA : 0 < A) (hB : 0 < B) :
    A * Real.cos α ≠ 0 ∨ B * Real.cos (2 * α) ≠ 0 := by
  by_cases h : A * Real.cos α = 0
  · right
    intro h'
    have hbound := reference_gap_bound A B α hA.le hB.le
    rw [h, h', abs_zero, max_self] at hbound
    linarith [lt_min hA hB]
  · exact Or.inl h

/-- Cosine of a reference at which the two absolute depth contrasts agree. -/
noncomputable def balancingCosine (A B : ℝ) : ℝ :=
  2 * B / (A + Real.sqrt (A ^ 2 + 8 * B ^ 2))

theorem balancingCosine_spec (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < balancingCosine A B ∧ balancingCosine A B < 1 ∧
      A * balancingCosine A B = B * (1 - 2 * balancingCosine A B ^ 2) := by
  let D := Real.sqrt (A ^ 2 + 8 * B ^ 2)
  let x := 2 * B / (A + D)
  change 0 < x ∧ x < 1 ∧ A * x = B * (1 - 2 * x ^ 2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = A ^ 2 + 8 * B ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < A + D := add_pos_of_pos_of_nonneg hA hD
  have hlarge : 2 * B < D := by
    apply (sq_lt_sq₀ (show 0 ≤ 2 * B by linarith) hD).mp
    nlinarith [sq_nonneg A, mul_pos hB hB]
  have hxsum : x * (A + D) = 2 * B := (eq_div_iff hden.ne').mp rfl
  have hxlinear : 4 * B * x = D - A := by
    dsimp only [x]
    field_simp [hden.ne']
    nlinarith only [hDsq]
  have hxprod : (4 * B * x) * x = (D - A) * x :=
    congrArg (fun y : ℝ => y * x) hxlinear
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  nlinarith only [hxsum, hxprod]

/-- The least possible larger absolute contrast is attained at the arccosine of
    the balancing cosine. The bound quantifies over all real reference phases. -/
theorem reference_gap_minimax (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∀ α : ℝ, A * balancingCosine A B ≤ max |A * Real.cos α| |B * Real.cos (2 * α)|) ∧
    max |A * Real.cos (Real.arccos (balancingCosine A B))|
      |B * Real.cos (2 * Real.arccos (balancingCosine A B))| = A * balancingCosine A B := by
  let x := balancingCosine A B
  obtain ⟨hx, hx1, hcross⟩ : 0 < x ∧ x < 1 ∧ A * x = B * (1 - 2 * x ^ 2) :=
    balancingCosine_spec A B hA hB
  have hbranch : 0 < 1 - 2 * x ^ 2 := by
    have hp : 0 < B * (1 - 2 * x ^ 2) := hcross ▸ mul_pos hA hx
    exact pos_of_mul_pos_right hp hB.le
  change (∀ α : ℝ, A * x ≤ max |A * Real.cos α| |B * Real.cos (2 * α)|) ∧
    max |A * Real.cos (Real.arccos x)| |B * Real.cos (2 * Real.arccos x)| = A * x
  simp only [abs_mul, abs_of_nonneg hA.le, abs_of_nonneg hB.le]
  constructor
  · intro α
    by_cases h : x ≤ |Real.cos α|
    · exact (mul_le_mul_of_nonneg_left h hA.le).trans (le_max_left _ _)
    · have hs := (sq_le_sq₀ (abs_nonneg (Real.cos α)) hx.le).mpr (lt_of_not_ge h).le
      rw [sq_abs] at hs
      have hd : Real.cos (2 * α) ≤ 0 := by
        rw [Real.cos_two_mul]
        linarith
      calc
        A * x = B * (1 - 2 * x ^ 2) := hcross
        _ ≤ B * |Real.cos (2 * α)| := by
          apply mul_le_mul_of_nonneg_left _ hB.le
          rw [abs_of_nonpos hd, Real.cos_two_mul]
          linarith
        _ ≤ _ := le_max_right _ _
  · rw [Real.cos_two_mul, Real.cos_arccos (by linarith : -1 ≤ x) hx1.le,
      abs_of_nonneg hx.le, abs_of_nonpos (by linarith : 2 * x ^ 2 - 1 ≤ 0),
      show -(2 * x ^ 2 - 1) = 1 - 2 * x ^ 2 by ring, ← hcross, max_self]

#print axioms mean_depth_gaps_pos
#print axioms reference_gap_bound
#print axioms reference_gap_minimax

end D5.S3.Midline.CayleyDepthMomentGap
