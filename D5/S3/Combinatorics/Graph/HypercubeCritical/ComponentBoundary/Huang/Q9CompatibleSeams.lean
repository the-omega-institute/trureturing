/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Compatible Q9 seams have an explicit lift and unique affine coordinates. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9Mod3QuartetChart

/-! The simultaneous boundary image and its entire rank-four affine fiber.
Source registration: https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7643332580 -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9CompatibleSeams

open Q9Mod3QuartetChart

def lift (Y Z : Word) : Word := v1 Y + h0 (Z - U (v1 Y))

theorem boundary_compatible (F : Word) :
    D (D F) = 0 ∧ U (U F) = 0 ∧ U (D F) + D (U F) = 0 :=
  ⟨D_D F, U_U F, by simpa only [add_comm] using D_U F⟩

/-- The residual is jointly closed, so its axis-zero contraction supplies
the missing upper boundary without changing the lower boundary. -/
theorem lift_boundary {Y Z : Word} (hY : D Y = 0) (hZ : U Z = 0)
    (hYZ : U Y + D Z = 0) : D (lift Y Z) = Y ∧ U (lift Y Z) = Z := by
  have hv : D (v1 Y) = Y := by simpa only [hY, map_zero, add_zero] using D_v1 Y
  have hC_U : U (Z - U (v1 Y)) = 0 := by simp only [map_sub, hZ, U_U, sub_self]
  have hC_D : D (Z - U (v1 Y)) = 0 := by
    have heq : D Z = D (U (v1 Y)) := by
      have h₁ : D Z = -U Y := eq_neg_iff_add_eq_zero.mpr (by
        simpa only [add_comm] using hYZ)
      have h₂ : D (U (v1 Y)) = -U Y := eq_neg_iff_add_eq_zero.mpr (by
        simpa only [hv] using D_U (v1 Y))
      exact h₁.trans h₂.symm
    rw [map_sub, heq, sub_self]
  have hd : D (h0 (Z - U (v1 Y))) = 0 := by
    simpa only [hC_D, map_zero, add_zero] using D_h0 (Z - U (v1 Y))
  have hu : U (h0 (Z - U (v1 Y))) = Z - U (v1 Y) := by
    simpa only [hC_U, map_zero, zero_add] using h0_U (Z - U (v1 Y))
  constructor
  · simp only [lift, map_add, hv, hd, add_zero]
  · simp only [lift, map_add, hu]; abel

theorem lift_boundary_iff (Y Z : Word) :
    (D (lift Y Z) = Y ∧ U (lift Y Z) = Z) ↔
      D Y = 0 ∧ U Z = 0 ∧ U Y + D Z = 0 := by
  constructor
  · rintro ⟨hD, hU⟩
    simpa only [hD, hU] using boundary_compatible (lift Y Z)
  · rintro ⟨hY, hZ, hYZ⟩; exact lift_boundary hY hZ hYZ

theorem lift_hasRank {k : ℕ} {Y Z : Word}
    (hY : HasRank k Y) (hZ : HasRank (k + 2) Z) : HasRank (k + 1) (lift Y Z) :=
  hasRank_add (E_hasRank 1 hY)
    (I_hasRank 0 (hasRank_sub hZ (U_hasRank (E_hasRank 1 hY))))

/-- Natural adjacent degrees use no truncated subtraction. The statement also
includes degree-zero lower data and empty degrees above the nine axes. -/
theorem exists_boundary_iff {k : ℕ} {Y Z : Word}
    (hY : HasRank k Y) (hZ : HasRank (k + 2) Z) :
    (∃ F, HasRank (k + 1) F ∧ D F = Y ∧ U F = Z) ↔
      D Y = 0 ∧ U Z = 0 ∧ U Y + D Z = 0 := by
  constructor
  · rintro ⟨F, _, hD, hU⟩
    simpa only [hD, hU] using boundary_compatible F
  · rintro ⟨hd, hu, hc⟩
    exact ⟨lift Y Z, lift_hasRank hY hZ, lift_boundary hd hu hc⟩

/-- All rank-four solutions, with unique coordinates read from the displacement
from the simultaneous lift, rather than from an assumed homogeneous solution. -/
theorem affine_fiber_iff {Y Z F : Word} (hY : HasRank 3 Y) (hZ : HasRank 5 Z)
    (hd : D Y = 0) (hu : U Z = 0) (hc : U Y + D Z = 0) :
    (HasRank 4 F ∧ D F = Y ∧ U F = Z) ↔
      ∃! x : Parameters, F = lift Y Z + homogeneous x := by
  have hb := lift_boundary hd hu hc
  have hr : HasRank 4 (lift Y Z) := lift_hasRank hY hZ
  constructor
  · rintro ⟨hF, hD, hU⟩
    have hK := homogeneous_chart (hasRank_sub hF hr)
      (show U (F - lift Y Z) = 0 by simp only [map_sub, hU, hb.2, sub_self])
      (show D (F - lift Y Z) = 0 by simp only [map_sub, hD, hb.1, sub_self])
    refine ⟨chart (F - lift Y Z), ?_, ?_⟩
    · change F = lift Y Z + homogeneous (chart (F - lift Y Z))
      rw [hK]
      abel
    · intro x hx
      have heq : F - lift Y Z = homogeneous x := by rw [hx]; abel
      rw [heq, chart_homogeneous]
  · rintro ⟨x, hx, _⟩
    rw [hx]
    have hh := homogeneous_boundary x
    exact ⟨hasRank_add hr (homogeneous_hasRank x),
      by simp only [map_add, hb.1, hh.2, add_zero],
      by simp only [map_add, hb.2, hh.1, add_zero]⟩

end Q9CompatibleSeams
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
