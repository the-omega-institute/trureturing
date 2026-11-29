/- GID: D5/S3/HilbertOperators/SchurQuadraticRange
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/SchurQuadraticRange
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two actual operator ranges classify boundedness and attainment of Schur energy. -/

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import OmegaBuild.Commands

/-! Range conditions for variational elimination on complete inner-product spaces. -/

compile_only_with_mathlib

open RCLike
open scoped ComplexConjugate

namespace D5.S3.HilbertOperators.SchurQuadraticRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem inner_le_of_quadratic_lower_bound (T : E →L[𝕜] F) (b : E) {M : ℝ}
    (hM : ∀ x : E, -M ≤ ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)) :
    ∀ x : E, (re (inner 𝕜 b x)) ^ 2 ≤ M * ‖T x‖ ^ 2 := by
  intro x
  have hq : ∀ t : ℝ, 0 ≤ ‖T x‖ ^ 2 * (t * t) + (-2 * re (inner 𝕜 b x)) * t + M := by
    intro t
    have h := hM ((t : 𝕜) • x)
    rw [map_smul, norm_smul, norm_ofReal, mul_pow, sq_abs, inner_smul_right,
      re_ofReal_mul] at h
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

private theorem inner_norm_le_of_quadratic_lower_bound (T : E →L[𝕜] F) (b : E) {M : ℝ}
    (hM : ∀ x : E, -M ≤ ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)) :
    ∀ x : E, ‖inner 𝕜 b x‖ ≤ Real.sqrt M * ‖T x‖ := by
  have hnonneg : 0 ≤ M := by simpa using hM 0
  intro x
  let z := inner 𝕜 b x
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    positivity
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hphase := inner_le_of_quadratic_lower_bound T b hM (conj z • x)
    rw [map_smul, norm_smul, norm_conj, inner_smul_right] at hphase
    change (re (conj z * z)) ^ 2 ≤ M * (‖z‖ * ‖T x‖) ^ 2 at hphase
    rw [mul_comm (conj z) z, re_eq_norm_of_mul_conj, norm_mul, norm_conj, mul_pow] at hphase
    have hsq : ‖z‖ ^ 2 ≤ M * ‖T x‖ ^ 2 := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hpos)).mp
      calc
        ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ M * (‖z‖ * ‖T x‖) ^ 2 := hphase
        _ = ‖z‖ ^ 2 * (M * ‖T x‖ ^ 2) := by ring
    change ‖z‖ ≤ _
    by_contra! h
    have hr : 0 ≤ Real.sqrt M * ‖T x‖ := by positivity
    have hm : (Real.sqrt M * ‖T x‖) ^ 2 = M * ‖T x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]
    nlinarith [sq_nonneg (‖z‖ - Real.sqrt M * ‖T x‖),
      mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hr hpos)]

private theorem mem_adjoint_range_of_lower_bound (T : E →L[𝕜] F) (b : E) {M : ℝ}
    (hM : ∀ x : E, -M ≤ ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)) :
    b ∈ T.adjoint.range := by
  let S : Submodule 𝕜 F := T.range.topologicalClosure
  let e : E →ₗ[𝕜] S := LinearMap.codRestrict S T.toLinearMap
    (fun x => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))
  have hdense : DenseRange e := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hy : (y : F) ∈ closure (T.range : Set F) := y.property
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hw
    refine ⟨e x, ⟨x, rfl⟩, ?_⟩
    rw [Subtype.dist_eq]
    exact (show (e x : F) = w from hx) ▸ hdist
  let f := (innerSL 𝕜 b).toLinearMap
  have hbound : ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c * ‖e x‖ :=
    ⟨Real.sqrt M, inner_norm_le_of_quadratic_lower_bound T b hM⟩
  have : CompleteSpace S := Submodule.topologicalClosure.completeSpace _
  let u : S := (InnerProductSpace.toDual 𝕜 S).symm (f.extendOfNorm e)
  refine ⟨(u : F), ext_inner_right 𝕜 fun x => ?_⟩
  change inner 𝕜 (T.adjoint (u : F)) x = inner 𝕜 b x
  rw [T.adjoint_inner_left x (u : F)]
  change inner 𝕜 u (e x) = inner 𝕜 b x
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq hdense hbound x

private theorem residual_sq (T : E →L[𝕜] F) (y : F) (x : E) :
    ‖y - T x‖ ^ 2 =
      ‖T x‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint y) x) + ‖y‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := 𝕜), T.adjoint_inner_left]
  ring

/-- A Schur quadratic has a finite lower bound exactly for data in the adjoint range,
and attains a minimum exactly for data in the Gram operator range. -/
theorem bounded_and_attained_iff (T : E →L[𝕜] F) (b : E) :
    let q := fun x : E => ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)
    (BddBelow (Set.range q) ↔ b ∈ T.adjoint.range) ∧
      ((∃ x₀ : E, ∀ x, q x₀ ≤ q x) ↔ b ∈ (T.adjoint ∘L T).range) := by
  dsimp only
  have hbounded :
      BddBelow (Set.range fun x => ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)) ↔
        b ∈ T.adjoint.range := by
    constructor
    · rintro ⟨m, hm⟩
      exact mem_adjoint_range_of_lower_bound T b (M := -m)
        (fun x => by simpa using hm ⟨x, rfl⟩)
    · rintro ⟨y, rfl⟩
      refine ⟨-‖y‖ ^ 2, ?_⟩
      rintro _ ⟨x, rfl⟩
      change -‖y‖ ^ 2 ≤ ‖T x‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint y) x)
      linarith only [residual_sq T y x, sq_nonneg ‖y - T x‖]
  refine ⟨hbounded, ?_⟩
  constructor
  · rintro ⟨x₀, hx₀⟩
    obtain ⟨y, rfl⟩ := hbounded.mp ⟨_, by rintro _ ⟨x, rfl⟩; exact hx₀ x⟩
    have hnorm : ∀ x, ‖y - T x₀‖ ≤ ‖y - T x‖ := by
      intro x
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have h := hx₀ x
      change ‖T x₀‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint y) x₀) ≤
        ‖T x‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint y) x) at h
      linarith only [residual_sq T y x₀, residual_sq T y x, h]
    have hn := (T.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero y x₀).mp hnorm
    rw [map_sub, sub_eq_zero] at hn
    exact ⟨x₀, hn.symm⟩
  · rintro ⟨x₀, rfl⟩
    refine ⟨x₀, fun x => ?_⟩
    change ‖T x₀‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint (T x₀)) x₀) ≤
      ‖T x‖ ^ 2 - 2 * re (inner 𝕜 (T.adjoint (T x₀)) x)
    have h₀ := residual_sq T (T x₀) x₀
    rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h₀
    linarith only [h₀, residual_sq T (T x₀) x, sq_nonneg ‖T x₀ - T x‖]

end D5.S3.HilbertOperators.SchurQuadraticRange
