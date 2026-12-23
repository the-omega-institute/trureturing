/- GID: D5/S3/Quantum/Analysis/NullConeGravity/ResonantCommutator
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/ResonantCommutator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded commutator has vanishing cross-channel forms at a shared approximate energy. -/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

public section

open Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator

/-- A bounded change of the code projector cannot contribute a nonzero limiting
commutator along bounded test sequences localized at the same real energy. -/
theorem tendsto_commutator_entry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F)
    (x dx : ℕ → E) (y dy : ℕ → F) (energy boundX boundY : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ boundX) (hy : ∀ n, ‖y n‖ ≤ boundY)
    (hix : Tendsto (fun n => ‖dx n - (energy : ℂ) • x n‖) atTop (𝓝 0))
    (hfy : Tendsto (fun n => ‖dy n - (energy : ℂ) • y n‖) atTop (𝓝 0)) :
    let difference : ℂ → ℂ → ℂ := HSub.hSub
    Tendsto (fun n => difference ⟪dy n, A (x n)⟫_ℂ ⟪y n, A (dx n)⟫_ℂ) atTop (𝓝 0) := by
  dsimp only
  have hbound (n : ℕ) :
      ‖⟪dy n, A (x n)⟫_ℂ - ⟪y n, A (dx n)⟫_ℂ‖ ≤
        ‖A‖ * (boundY * ‖dx n - (energy : ℂ) • x n‖ +
          boundX * ‖dy n - (energy : ℂ) • y n‖) := by
    have cancel :
        ⟪dy n, A (x n)⟫_ℂ - ⟪y n, A (dx n)⟫_ℂ =
          ⟪dy n - (energy : ℂ) • y n, A (x n)⟫_ℂ -
            ⟪y n, A (dx n - (energy : ℂ) • x n)⟫_ℂ := by
      simp only [inner_sub_left, map_sub, inner_sub_right, map_smul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      abel
    rw [cancel]
    have hAx : ‖A (x n)‖ ≤ ‖A‖ * boundX :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))
    have hleft : ‖⟪dy n - (energy : ℂ) • y n, A (x n)⟫_ℂ‖ ≤
        ‖dy n - (energy : ℂ) • y n‖ * (‖A‖ * boundX) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAx (norm_nonneg _))
    have hright : ‖⟪y n, A (dx n - (energy : ℂ) • x n)⟫_ℂ‖ ≤
        boundY * (‖A‖ * ‖dx n - (energy : ℂ) • x n‖) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hy n) (A.le_opNorm _) (norm_nonneg _)
          ((norm_nonneg _).trans (hy n)))
    exact (norm_sub_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))
  have weighted := (tendsto_const_nhds (x := boundY)).mul hix |>.add
    ((tendsto_const_nhds (x := boundX)).mul hfy)
  exact squeeze_zero_norm hbound (by simpa using (tendsto_const_nhds (x := ‖A‖)).mul weighted)

end D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator
