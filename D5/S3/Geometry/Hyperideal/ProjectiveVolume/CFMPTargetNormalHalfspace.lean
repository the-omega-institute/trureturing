/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetNormalHalfspace
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetNormalHalfspace
   mirror-E: none(waiver:exact-geometric-certificate)
   anchors: []
   utility: none
   digest: Exact scoped geometric target and determinant certificate. -/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTargetNormalHalfspace
variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem symmetric_dot_move (C : Matrix E E ℝ) (hc : C.IsSymm) (a v : E→ℝ) :
    (C *ᵥ a) ⬝ᵥ v=a ⬝ᵥ (C *ᵥ v) := by
  rw [dotProduct_comm (C *ᵥ a) v]
  have hh := Matrix.dotProduct_transpose_mulVec C a v
  rw [hc] at hh
  exact hh.symm

/-- Exact target halfspace for the rank-one shared flat boundary when
the ordinary stiffness is invertible. The geometric signed-square-root
chart supplies the cone on the left; this proves its precise linear
halfspace description without any coordinate assumption. -/
theorem single_normal_halfspace (B C : Matrix E E ℝ)
    (hBC : B*C=1) (hCB : C*B=1) (hc : C.IsSymm) (a v : E→ℝ)
    (hp : 0<a ⬝ᵥ (C *ᵥ a)) :
    (∃ z : E→ℝ,∃ r : ℝ,a ⬝ᵥ z=0 ∧ 0≤r ∧
      v=B *ᵥ z+r • a) ↔ 0≤(C *ᵥ a) ⬝ᵥ v := by
  rw [symmetric_dot_move C hc]
  constructor
  · rintro ⟨z,r,hz,hr,rfl⟩
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hCB,Matrix.one_mulVec,
      Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,hz,zero_add]
    exact mul_nonneg hr hp.le
  · intro hv
    let r := (a ⬝ᵥ (C *ᵥ v))/(a ⬝ᵥ (C *ᵥ a))
    let z := C *ᵥ (v-r • a)
    have hr : 0≤r := div_nonneg hv hp.le
    have he : r*(a ⬝ᵥ (C *ᵥ a))=a ⬝ᵥ (C *ᵥ v) :=
      div_mul_cancel₀ _ hp.ne'
    refine ⟨z,r,?_,hr,?_⟩
    · unfold z
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul]
      simp only [smul_eq_mul,he,sub_self]
    · unfold z
      rw [Matrix.mulVec_mulVec,hBC,Matrix.one_mulVec]
      abel

#print axioms single_normal_halfspace
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTargetNormalHalfspace
