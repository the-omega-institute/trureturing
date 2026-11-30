/- GID: D5/S3/Quantum/Semigroups/WuColdFullHessian
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuColdFullHessian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform weighted variation of Wu's full cold cubic deficit Hessian. -/

import D5.S3.Quantum.Semigroups.WuColdLogHessianBound
import D5.S3.Quantum.Semigroups.WuColdMassHessian
import D5.S3.Quantum.Semigroups.WuColdTransverseBase

/-! The directional Hessian of the full cold deficit in relative Gibbs coordinates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuColdFullHessian

open D5.S3.Quantum.Semigroups
open WuCubicOperatorBridge (Mat)
open WuUniformGibbsWeightedCubic
open WuRepeatedMiddleCubic (alpha)
open WuTwoTemperatureCubicDeficit (operatorDeficit)
open WuColdLogHessianBound (coldLog coldLogHessian)
open WuColdMassHessian (mass massLog massLogHessian)
open private cubicForm_add cubicForm_smul from
  D5.S3.Quantum.Semigroups.WuWeightedCubicForms
open private alpha_nonneg_le_quarter from D5.S3.Quantum.Semigroups.WuClosedResolventCycles
open private cold_floor E physicalPlane sandwich_hermitian trace_cubic_log_reindex
  occupationBasis reindex_smul from D5.S3.Quantum.Semigroups.WuColdLogHessianBound
open private integrate_first_second spectralTrace secondMatrix from
  D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation
open private hasDerivAt_cubicTrace_deriv from D5.S3.Quantum.Semigroups.WuColdTransverseBase
open private hasDerivAt_massLog_deriv mass_near mass_line g_hasDerivAt from
  D5.S3.Quantum.Semigroups.WuColdMassHessian

/-- The full physical deficit at a relative increment from the Gibbs base. -/
def deficit (t : ℝ) (H : Mat) : ℝ := operatorDeficit (1 / t) 1 (M t (1 + H))

/-- The second derivative of the full deficit along a physical line. -/
def deficitHessian (t : ℝ) (H Y : Mat) : ℝ :=
  deriv (deriv fun y : ℝ => deficit t (H + y • Y)) 0

private theorem cubic_derivatives (t : ℝ) (X Y : Mat) :
    HasDerivAt (deriv fun y : ℝ => cubic t (c₀At t) (qAt t) (X + y • Y))
      (2 * cubicQuadratic t (c₀At t) (qAt t) X Y) 0 ∧
    (∀ b : ℝ, DifferentiableAt ℝ (fun y : ℝ => cubic t (c₀At t) (qAt t) (X + y • Y)) b) := by
  let F := cubicForm t (c₀At t) (qAt t)
  let c := F X X X
  let l := F Y X X + F X Y X + F X X Y
  let q := quadratic F X Y
  let k := F Y Y Y
  have hpoly : (fun b : ℝ => cubic t (c₀At t) (qAt t) (X + b • Y)) =
      fun b => c + b * l + b ^ 2 * q + b ^ 3 * k := by
    funext b
    change F (X + b • Y) (X + b • Y) (X + b • Y) = _
    have add₁ := fun A B C D => (cubicForm_add t (c₀At t) (qAt t) A B C D).1
    have add₂ := fun A B C D => (cubicForm_add t (c₀At t) (qAt t) A B C D).2.1
    have add₃ := fun A B C D => (cubicForm_add t (c₀At t) (qAt t) A B C D).2.2
    have smul₁ := fun A B C => (cubicForm_smul t (c₀At t) (qAt t) b A B C).1
    have smul₂ := fun A B C => (cubicForm_smul t (c₀At t) (qAt t) b A B C).2.1
    have smul₃ := fun A B C => (cubicForm_smul t (c₀At t) (qAt t) b A B C).2.2
    simp only [F, c, l, q, k, quadratic, add₁, add₂, add₃, smul₁, smul₂, smul₃]
    ring
  have hfirst (b : ℝ) : HasDerivAt (fun u : ℝ => c + u * l + u ^ 2 * q + u ^ 3 * k)
      (l + 2 * b * q + 3 * b ^ 2 * k) b := by
    have hi := hasDerivAt_id b
    refine ((((hi.mul_const l).const_add c).add ((hi.fun_pow 2).mul_const q)).add
      ((hi.fun_pow 3).mul_const k)).congr_deriv ?_
    norm_num [id_eq] <;> ring
  have hsecond : HasDerivAt (fun b : ℝ => l + 2 * b * q + 3 * b ^ 2 * k)
      (2 * q) 0 := by
    have hi := hasDerivAt_id (0 : ℝ)
    refine ((((hi.const_mul 2).mul_const q).const_add l).add
      (((hi.fun_pow 2).const_mul 3).mul_const k)).congr_deriv ?_
    norm_num [id_eq]
  rw [hpoly]
  exact ⟨hsecond.congr_of_eventuallyEq (Eventually.of_forall fun b => (hfirst b).deriv),
    fun b => (hfirst b).differentiableAt⟩

private theorem physical_line_floor {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian) (hn : ‖H‖ ≤ 1 / 16) :
    ∀ᶠ b : ℝ in 𝓝 0, (7 * t / 8 : ℝ) • (1 : Mat) ≤ M t (1 + (H + b • Y)) := by
  have hcont : Continuous (fun b : ℝ => ‖H + b • Y‖) := by fun_prop
  have hn' : ∀ᶠ b : ℝ in 𝓝 0, ‖H + b • Y‖ < 1 / 8 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by
      simp only [zero_smul, add_zero]
      linarith)
  exact hn'.mono fun b hb => cold_floor ht ht1 (hH.add (hY.smul (IsSelfAdjoint.all b))) hb.le

private theorem spectral_derivatives {t : ℝ} (ht : 0 < t) {H Y : Mat}
    (hH : H.IsHermitian) (hY : Y.IsHermitian)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 0,
      (7 * t / 8 : ℝ) • (1 : Mat) ≤ M t (1 + (H + b • Y))) :
    HasDerivAt (deriv fun b : ℝ => coldLog t (H + b • Y)) (coldLogHessian t H Y) 0 ∧
      (∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ (fun y : ℝ => coldLog t (H + y • Y)) b) := by
  let A := E (M t (1 + H))
  let Z := E (M t Y)
  let c : ℝ := 7 * t / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have hline (b : ℝ) : E (M t (1 + (H + b • Y))) = A + b • Z := by
    simpa only [A, Z, zero_smul, add_zero] using physicalPlane t H 0 Y 0 b
  have hfloor' : ∀ᶠ b : ℝ in 𝓝 0, c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ≤ A + b • Z := by
    filter_upwards [hfloor] with b hb
    have hOne : E (c • (1 : Mat)) = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [reindex_smul, map_one]
    rw [← hline, ← hOne, Matrix.le_iff, ← map_sub]
    exact (Matrix.posSemidef_submatrix_equiv occupationBasis.symm).2 (Matrix.le_iff.mp hb)
  have hfun : (fun b : ℝ => spectralTrace (A + b • Z)) =
      fun b : ℝ => coldLog t (H + b • Y) := by
    funext b
    rw [← hline]
    exact trace_cubic_log_reindex _ (sandwich_hermitian t
      (Matrix.isHermitian_one.add (hH.add (hY.smul (IsSelfAdjoint.all b)))))
  have hSecond := hasDerivAt_cubicTrace_deriv A Z hc hfloor'
  obtain ⟨U, hU, hOpen, h0⟩ := mem_nhds_iff.mp hfloor'
  have hFirst : ∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ (fun y => spectralTrace (A + y • Z)) b := by
    filter_upwards [show ∀ᶠ b : ℝ in 𝓝 0, b ∈ U from hOpen.mem_nhds h0] with b hb
    exact (integrate_first_second A Z b c hc
      (Filter.mem_of_superset (hOpen.mem_nhds hb) hU)).1.differentiableAt
  rw [hfun] at hSecond hFirst
  exact ⟨hSecond.congr_deriv hSecond.deriv.symm, hFirst⟩

private theorem deficit_derivatives {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian) (hn : ‖H‖ ≤ 1 / 16) :
    HasDerivAt (deriv fun b : ℝ => deficit t (H + b • Y))
      (2 * cubicQuadratic t (c₀At t) (qAt t) (1 + H) Y -
         alpha (1 / t) * coldLogHessian t H Y + alpha (1 / t) * massLogHessian t H Y) 0 ∧
      DifferentiableAt ℝ (fun b : ℝ => deficit t (H + b • Y)) 0 := by
  let P := fun b : ℝ => cubic t (c₀At t) (qAt t) ((1 + H) + b • Y)
  let L := fun b : ℝ => coldLog t (H + b • Y)
  let G := fun b : ℝ => massLog t (H + b • Y)
  let a := alpha (1 / t)
  let F := fun b : ℝ => deficit t (H + b • Y)
  have hFloor := physical_line_floor ht (by linarith) hH hY hn
  obtain ⟨hP, hPd⟩ := cubic_derivatives t (1 + H) Y
  obtain ⟨hL, hLd⟩ := spectral_derivatives ht hH hY hFloor
  have hm : mass t H ≠ 0 := by
    have h := (WuColdMassHessian.mass_mem_Icc ht.le ht32 hH hn).1
    linarith
  have hG : HasDerivAt (deriv G) (massLogHessian t H Y) 0 := by
    have h := hasDerivAt_massLog_deriv (Y := Y) hm
    exact h.congr_deriv h.deriv.symm
  have hGd : ∀ᶠ b : ℝ in 𝓝 0, DifferentiableAt ℝ G b := by
    filter_upwards [mass_near (K := Y) hm] with b hb
    exact ((g_hasDerivAt hb).comp b (mass_line t H Y b)).differentiableAt
  have hSum : F =ᶠ[𝓝 0] (fun b => P b - a * L b + a * G b) := by
    filter_upwards [hFloor] with b hb
    let N := M t (1 + (H + b • Y))
    have hN : IsStrictlyPositive N :=
      (IsStrictlyPositive.smul (by positivity : 0 < 7 * t / 8) isStrictlyPositive_one).of_le hb
    have hlog : cfc Real.log (N ^ 3) = (3 : ℝ) • CFC.log N := by
      simpa only [CFC.log, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using CFC.log_pow' 3 N hN
    change operatorDeficit (1 / t) 1 N = _
    rw [operatorDeficit_relativeRoot ht, hlog]
    simp only [P, L, G, a, coldLog, massLog, mass, WuColdMassHessian.g,
      add_assoc, Matrix.mul_smul]
    rfl
  have hNear : ∀ᶠ b : ℝ in 𝓝 0,
      HasDerivAt F (deriv P b - a * deriv L b + a * deriv G b) b := by
    filter_upwards [hSum.eventuallyEq_nhds, hLd, hGd] with b hb hLb hGb
    exact (((hPd b).hasDerivAt.sub (hLb.hasDerivAt.const_mul a)).add
      (hGb.hasDerivAt.const_mul a)).congr_of_eventuallyEq hb
  exact ⟨((hP.sub (hL.const_mul a)).add (hG.const_mul a)).congr_of_eventuallyEq
    (hNear.mono fun _ hb => hb.deriv), hNear.self_of_nhds.differentiableAt⟩

/-- Variation of the full physical directional Hessian from the Gibbs base. -/
theorem deficitHessian_variation {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian) (hn : ‖H‖ ≤ 1 / 16) :
    |deficitHessian t H Y - deficitHessian t 0 Y| ≤ 1799952 * ‖H‖ * weightedSq t Y := by
  have h₁ := (deficit_derivatives ht ht32 hH hY hn).1.deriv
  have h₀ := (deficit_derivatives ht ht32 (Matrix.isHermitian_zero (n := _)) hY
    (by simp : ‖(0 : Mat)‖ ≤ 1 / 16)).1.deriv
  change deficitHessian t H Y = _ at h₁
  change deficitHessian t 0 Y = _ at h₀
  rw [h₁, h₀, add_zero]
  have ha := (alpha_nonneg_le_quarter ht ht32).1
  have hpoly := physical_cubic_variation ht ht32 H Y
  have hlog := WuColdLogHessianBound.hessian_variation ht ht32 hH hY hn
  have hmass := WuColdMassHessian.hessian_variation ht ht32 hH hY hn
  rw [show
    2 * cubicQuadratic t (c₀At t) (qAt t) (1 + H) Y - alpha (1 / t) * coldLogHessian t H Y +
      alpha (1 / t) * massLogHessian t H Y -
        (2 * cubicQuadratic t (c₀At t) (qAt t) 1 Y - alpha (1 / t) * coldLogHessian t 0 Y +
          alpha (1 / t) * massLogHessian t 0 Y) =
      (2 * cubicQuadratic t (c₀At t) (qAt t) (1 + H) Y -
        2 * cubicQuadratic t (c₀At t) (qAt t) 1 Y) -
        alpha (1 / t) * (coldLogHessian t H Y - coldLogHessian t 0 Y) +
        alpha (1 / t) * (massLogHessian t H Y - massLogHessian t 0 Y) by ring]
  rw [← abs_of_nonneg ha, ← abs_mul] at hlog hmass
  exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    ((add_le_add (add_le_add hpoly hlog) hmass).trans (by ring_nf; rfl)))

end WuColdFullHessian
