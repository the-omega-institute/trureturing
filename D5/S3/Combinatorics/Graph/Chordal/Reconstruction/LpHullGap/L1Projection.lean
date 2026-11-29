/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/L1Projection
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite sign cube realizes the exact absolute projection constant of real ell-one. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection
import Mathlib.Tactic.FieldSimp

/-! # The absolute projection constant in ell-one -/

namespace SimpleGraph.LpHullGap
open scoped BigOperators ENNReal

noncomputable section

local instance l1Exponent : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

variable {d : ℕ}

private theorem norm_l1 (x : CoordinateSpace 1 d) : ‖x‖ = ∑ i, |x i| := by
  simpa only [Real.rpow_one] using coordinate_norm_rpow (p := 1) (by norm_num) x

private theorem choose_signs (x : CoordinateSpace 1 d) :
    ∃ η : Fin d → Bool, ∀ i, cubeSign (η i) * x i = |x i| := by
  refine ⟨fun i => decide (0 ≤ x i), ?_⟩
  intro i
  by_cases h : 0 ≤ x i
  · simp [cubeSign, h, abs_of_nonneg h]
  · simp [cubeSign, h, abs_of_neg (lt_of_not_ge h)]

private def signEmbLp (d : ℕ) : CoordinateSpace 1 d →ₗᵢ[ℝ] lp (fun _ : Fin d → Bool => ℝ) ∞ where
  toLinearMap :=
    { toFun := fun x => boundedRealFunction (fun η => signDot η x) ‖x‖
        (fun η => by rw [Real.norm_eq_abs, norm_l1]; exact abs_signDot_le_sum_abs η x)
      map_add' x y := by
        ext η
        exact (rawSign (p := 1) η).map_add x y
      map_smul' c x := by
        ext η
        exact (rawSign (p := 1) η).map_smul c x }
  norm_map' x := by
    apply le_antisymm
    · apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro η
      change |signDot η x| ≤ ‖x‖
      rw [norm_l1]
      exact abs_signDot_le_sum_abs η x
    obtain ⟨η, hη⟩ := choose_signs x
    have he : signDot η x = ‖x‖ := by rw [norm_l1]; simp [signDot, hη]
    exact (by simp only [boundedRealFunction_apply, he, norm_norm] :
      ‖boundedRealFunction (fun η => signDot η x) ‖x‖ (fun η => by
        rw [Real.norm_eq_abs, norm_l1]
        exact abs_signDot_le_sum_abs η x) η‖ = ‖x‖).symm.le.trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ η)

/-- The finite sign embedding into the supremum norm. -/
def signEmb (d : ℕ) : CoordinateSpace 1 d →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin d → Bool => ℝ) :=
  (lpPiLpₗᵢ _ ℝ).toLinearIsometry.comp (signEmbLp d)

@[simp] theorem signEmb_apply (x : CoordinateSpace 1 d) (η : Fin d → Bool) :
    signEmb d x η = signDot η x := rfl

private abbrev CubeSup (d : ℕ) := lp (fun _ : Fin d → Bool => ℝ) ∞

private def synthesisLin (d : ℕ) : CubeSup d →ₗ[ℝ] CoordinateSpace 1 d :=
  (WithLp.linearEquiv (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d → ℝ)).symm.toLinearMap.comp <|
    LinearMap.pi fun i =>
      ((2 : ℝ) ^ d)⁻¹ • ∑ η, cubeSign (η i) • lp.evalₗ (fun _ : Fin d → Bool => ℝ) ∞ η

private theorem synthesisLin_apply (f : CubeSup d) (i : Fin d) :
    synthesisLin d f i = cubeMean (fun η => cubeSign (η i) * f η) := by
  simp [synthesisLin, cubeMean, div_eq_inv_mul]

private theorem norm_synthesisLin (hd : 0 < d) (f : CubeSup d) :
    ‖synthesisLin d f‖ ≤ signMean (fun _ : Fin d => 1) * ‖f‖ := by
  obtain ⟨s, hs⟩ := choose_signs (synthesisLin d f)
  have he : ‖synthesisLin d f‖ = cubeMean (fun η => signDot η (fun i => cubeSign (s i)) * f η) := by
    rw [norm_l1]
    calc
      _ = ∑ i, cubeSign (s i) * synthesisLin d f i :=
        Finset.sum_congr rfl fun i _ => (hs i).symm
      _ = _ := by
        simp only [synthesisLin_apply, ← cubeMean_mul, ← cubeMean_sum]
        congr 1
        funext η
        simp only [signDot, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  calc
    _ ≤ cubeMean (fun η => ‖f‖ * |signDot η (fun i => cubeSign (s i))|) := by
      apply cubeMean_mono
      intro η
      apply (le_abs_self _).trans
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero f η) (abs_nonneg _)
    _ = _ := by
      rw [cubeMean_mul, mul_comm]
      congr 1
      exact (signMean_cubeSign hd s).trans (signMean_ones_eq_signConstant hd).symm

private def synthesis (d : ℕ) (hd : 0 < d) : CubeSup d →L[ℝ] CoordinateSpace 1 d :=
  (synthesisLin d).mkContinuous (signMean (fun _ : Fin d => 1)) (norm_synthesisLin hd)

private theorem synthesis_left (hd : 0 < d) (x : CoordinateSpace 1 d) : synthesis d hd (signEmbLp d x) = x := by
  ext i
  change synthesisLin d (signEmbLp d x) i = x i
  rw [synthesisLin_apply]
  change cubeMean (fun η => cubeSign (η i) * signDot η x) = x i
  exact cubeMean_signDot_coordinate x i

/-- The absolute projection constant in ell-one equals the first absolute
moment of the uniform sign sum. -/
theorem l1_absProjConst_eq (hd : 0 < d) :
    absProjConst (CoordinateSpace 1 d) = signConstant d := by
  rw [← signMean_ones_eq_signConstant hd]
  apply le_antisymm
  · rw [absProjConst_eq_relProjConst_lp (signEmbLp d)]
    let P := (signEmbLp d).toContinuousLinearMap.comp (synthesis d hd)
    have hP : IsProjectionOnto (signEmbLp d) P := by
      exact ⟨fun x => congrArg (signEmbLp d) (synthesis_left hd x), fun f => ⟨synthesis d hd f, rfl⟩⟩
    apply (relProjConst_le_norm _ hP).trans
    apply P.opNorm_le_bound (cubeMean_nonneg fun _ => abs_nonneg _)
    intro f
    change ‖signEmbLp d (synthesis d hd f)‖ ≤ signMean (fun _ : Fin d => 1) * ‖f‖
    rw [(signEmbLp d).norm_map]
    exact norm_synthesisLin hd f
  · have hA : 0 < signMean (fun _ : Fin d => 1) := by
      rw [signMean_ones_eq_signConstant hd]
      unfold signConstant
      have hchoose : 0 < Nat.choose (d - 1) ((d - 1) / 2) :=
        Nat.choose_pos (Nat.div_le_self _ _)
      positivity
    apply sign_bound_le_absProjConst hd (by norm_num : (1 : ℝ) ≤ 1) hA
    intro x
    rw [one_div_one, Real.rpow_one, norm_l1, mul_comm (d : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hd)).mp (signMean_ge_uniform_mul_sum_abs hd x)

private theorem relProjConst_le_of_equiv {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : X →ₗᵢ[ℝ] Y) (f : Y ≃ₗᵢ[ℝ] Z) :
    relProjConst (f.toLinearIsometry.comp e) ≤ relProjConst e := by
  apply le_relProjConst e
  intro P hP
  let Q := f.toLinearIsometry.toContinuousLinearMap.comp
    (P.comp f.symm.toLinearIsometry.toContinuousLinearMap)
  have hQ : IsProjectionOnto (f.toLinearIsometry.comp e) Q := by
    constructor
    · intro x
      change f (P (f.symm (f (e x)))) = f (e x)
      rw [f.symm_apply_apply, hP.1 x]
    · intro z
      obtain ⟨x, hx⟩ := hP.2 (f.symm z)
      exact ⟨x, congrArg f hx⟩
  refine (relProjConst_le_norm _ hQ).trans (Q.opNorm_le_bound (norm_nonneg _) ?_)
  intro z
  change ‖f (P (f.symm z))‖ ≤ ‖P‖ * ‖z‖
  simpa only [f.norm_map, f.symm.norm_map] using P.le_opNorm (f.symm z)

/-- Both the finite sign superspace and the full dual-ball superspace compute
the absolute projection constant of ell-one. -/
theorem relProjConst_signEmb_eq_absProjConst (d : ℕ) :
    relProjConst (signEmb d) = absProjConst (CoordinateSpace 1 d) := by
  have he := absProjConst_eq_relProjConst_lp (signEmbLp d)
  apply le_antisymm (relProjConst_le_absProjConst (signEmb d))
  rw [he]
  let f : CubeSup d ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin d → Bool => ℝ) := lpPiLpₗᵢ _ ℝ
  convert relProjConst_le_of_equiv (signEmb d) f.symm using 1
  congr 1

end

end SimpleGraph.LpHullGap
