/- GID: D5/S3/Geometry/ProjectionRange/SightProjectionOperators
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/SightProjectionOperators
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ranks and traces of the complementary finite-coordinate sightline projectors. -/

import D5.S3.Geometry.ProjectionRange.SightProjection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix BigOperators
open Matrix

noncomputable section
namespace SightProjectionOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def longitudinal (v : ι → K) : Matrix ι ι K :=
  (SightProjection.squareSum v)⁻¹ • Matrix.vecMulVec v v

private def transverse (v : ι → K) : Matrix ι ι K := 1 - longitudinal v

omit [DecidableEq ι] in
private theorem squareSum_dot (v : ι → K) : v ⬝ᵥ v = SightProjection.squareSum v := by
  simp [dotProduct, SightProjection.squareSum, pow_two]

omit [DecidableEq ι] in
private theorem longitudinal_apply (v x : ι → K) :
    (longitudinal v).mulVecLin x = ((v ⬝ᵥ x) / SightProjection.squareSum v) • v := by
  rw [Matrix.mulVecLin_apply, longitudinal, Matrix.smul_mulVec, vecMulVec_mulVec]
  funext j
  change (SightProjection.squareSum v)⁻¹ * (v j * (v ⬝ᵥ x)) =
    (v ⬝ᵥ x / SightProjection.squareSum v) * v j
  rw [div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
private theorem longitudinal_fix (v : ι → K) (hv : SightProjection.squareSum v ≠ 0) :
    (longitudinal v).mulVecLin v = v := by
  rw [longitudinal_apply, squareSum_dot, div_self hv, one_smul]

private theorem long_range (v : ι → K) (hv : SightProjection.squareSum v ≠ 0) :
    LinearMap.range (longitudinal v).mulVecLin = K ∙ v := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [longitudinal_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨v, longitudinal_fix v hv⟩

private theorem transverse_apply (v x : ι → K) :
    (transverse v).mulVecLin x = x - (longitudinal v).mulVecLin x := by
  simp [transverse]

private theorem trans_ker (v : ι → K) (hv : SightProjection.squareSum v ≠ 0) :
    LinearMap.ker (transverse v).mulVecLin = K ∙ v := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, transverse_apply] at hx
    have hx' : x ∈ LinearMap.range (longitudinal v).mulVecLin := ⟨x, (sub_eq_zero.mp hx).symm⟩
    rwa [long_range v hv] at hx'
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, transverse_apply,
      longitudinal_fix v hv, sub_self]

/-- Each column of the transverse operator is the projected coordinate axis. -/
private theorem screen_columns (v : ι → K) (j : ι) :
    (transverse v).mulVecLin (SightProjection.basisAxis j) = SightProjection.screenAxis v j := by
  rw [transverse_apply, longitudinal_apply, dotProduct_single_one]
  rfl

private theorem longitudinal_zero (v : ι → K) (hv : SightProjection.squareSum v = 0) :
    longitudinal v = 0 := by
  simp [longitudinal, hv]

private theorem complementary_projections (v : ι → K) :
    longitudinal v * longitudinal v = longitudinal v ∧
    transverse v * transverse v = transverse v ∧
    longitudinal v * transverse v = 0 ∧ transverse v * longitudinal v = 0 ∧
    longitudinal v + transverse v = 1 := by
  have hL : longitudinal v * longitudinal v = longitudinal v := by
    by_cases hv : SightProjection.squareSum v = 0
    · rw [longitudinal_zero v hv, zero_mul]
    apply Matrix.ext_of_mulVec_single
    intro j
    change ((longitudinal v * longitudinal v).mulVecLin (Pi.single j 1)) =
      (longitudinal v).mulVecLin (Pi.single j 1)
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have mem : (longitudinal v).mulVecLin (Pi.single j 1) ∈ K ∙ v := by
      rw [← long_range v hv]
      exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    rw [← hc, map_smul, longitudinal_fix v hv]
  have hCrossL : longitudinal v * transverse v = 0 := by
    rw [transverse, mul_sub, mul_one, hL, sub_self]
  have hCrossR : transverse v * longitudinal v = 0 := by
    rw [transverse, sub_mul, one_mul, hL, sub_self]
  refine ⟨hL, ?_, hCrossL, hCrossR, ?_⟩
  · nth_rewrite 1 [transverse]
    rw [sub_mul, one_mul, hCrossL, sub_zero]
  · simp [transverse, add_sub_cancel]

private theorem nonisotropic_rank_trace (v : ι → K) (hv : SightProjection.squareSum v ≠ 0) :
    (longitudinal v).rank = 1 ∧
    (transverse v).rank = Fintype.card ι - 1 ∧
    (longitudinal v).trace = 1 ∧
    (transverse v).trace = (Fintype.card ι : K) - 1 := by
  have hvne : v ≠ 0 := by
    rintro rfl
    simp [SightProjection.squareSum] at hv
  have hspan := finrank_span_singleton (K := K) hvne
  have longrank : (longitudinal v).rank = 1 := by rw [Matrix.rank, long_range v hv, hspan]
  have dimensions := (transverse v).mulVecLin.finrank_range_add_finrank_ker
  rw [trans_ker v hv, hspan, Module.finrank_pi, ← Matrix.rank] at dimensions
  have longtrace : (longitudinal v).trace = 1 := by
    rw [longitudinal, Matrix.trace_smul, Matrix.trace_vecMulVec, squareSum_dot, smul_eq_mul,
      inv_mul_cancel₀ hv]
  exact ⟨longrank, by omega, longtrace, by rw [transverse, Matrix.trace_sub, Matrix.trace_one, longtrace]⟩


open scoped Classical in
/-- The normalized outer product and its complement give the two sightline projectors.
Their ranks and traces depend only on the coordinate count and whether the square sum vanishes. -/
theorem sightline_split (v : ι → K) :
    let L := longitudinal v
    let P := 1 - L
    let r : ℕ := if SightProjection.squareSum v = 0 then 0 else 1
    (∀ j, P.mulVecLin (SightProjection.basisAxis j) = SightProjection.screenAxis v j) ∧
    Lᵀ = L ∧ Pᵀ = P ∧ L * L = L ∧ P * P = P ∧ L * P = 0 ∧ P * L = 0 ∧ L + P = 1 ∧
    (SightProjection.squareSum v = 0 → L = 0) ∧
    L.rank = r ∧ P.rank = Fintype.card ι - r ∧
    L.trace = (r : K) ∧ P.trace = (Fintype.card ι : K) - (r : K) ∧
    (SightProjection.squareSum v ≠ 0 →
      LinearMap.range L.mulVecLin = Submodule.span K {v} ∧
      LinearMap.ker P.mulVecLin = Submodule.span K {v}) := by
  have longSymm : (longitudinal v)ᵀ = longitudinal v := by
    rw [longitudinal, transpose_smul, transpose_vecMulVec]
  have transSymm : (transverse v)ᵀ = transverse v := by
    rw [transverse, transpose_sub, transpose_one, longSymm]
  obtain ⟨longIdem, transIdem, crossLeft, crossRight, sum⟩ := complementary_projections v
  refine ⟨screen_columns v, longSymm, transSymm, longIdem, transIdem, crossLeft, crossRight,
    sum, longitudinal_zero v, ?_⟩
  by_cases hv : SightProjection.squareSum v = 0
  · simp [longitudinal_zero v hv, hv]
  · obtain ⟨rankL, rankP, traceL, traceP⟩ := nonisotropic_rank_trace v hv
    simpa only [ite_eq_right hv, Nat.cast_one, transverse] using
      (⟨rankL, rankP, traceL, traceP, fun h => ⟨long_range v h, trans_ker v h⟩⟩ :
        (longitudinal v).rank = 1 ∧ (transverse v).rank = Fintype.card ι - 1 ∧
        (longitudinal v).trace = 1 ∧ (transverse v).trace = (Fintype.card ι : K) - 1 ∧
        (SightProjection.squareSum v ≠ 0 →
          LinearMap.range (longitudinal v).mulVecLin = K ∙ v ∧
          LinearMap.ker (transverse v).mulVecLin = K ∙ v))

end SightProjectionOperators
