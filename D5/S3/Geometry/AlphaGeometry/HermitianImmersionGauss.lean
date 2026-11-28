/- GID: D5/S3/Geometry/AlphaGeometry/HermitianImmersionGauss
   generality: G
   mirror-B: D5/B/S3/Geometry/AlphaGeometry/HermitianImmersionGauss
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate Gauss curvature of an oriented real Hermitian hypersurface immersion. -/

import D5.S3.Geometry.AlphaGeometry.HermitianCubeDerivative
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The coordinate Gauss identity for regular immersions into the real Hermitian subspace. -/

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder Matrix Topology Matrix.Norms.Elementwise
open Filter

namespace D5.S3.Geometry.AlphaGeometry.HermitianImmersionGauss

open HermitianCubeDerivative HermitianCubeDerivative.Traces EuclideanHypersurfaceGauss

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.longLine false

abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)
abbrev Coordinates (n : ℕ) := Fin (n ^ 2 - 1) → ℝ

/-- An immersion with a differentiable unit normal on an open set of coordinates. -/
structure OrientedImmersion (n : ℕ) where
  immersion : Coordinates n → Herm n
  normal : Coordinates n → Herm n
  region : Set (Coordinates n)
  open_region : IsOpen region
  smooth : ∀ x ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) immersion x
  normal_differentiable : ∀ x ∈ region, DifferentiableAt ℝ normal x
  injective_derivative : ∀ x ∈ region, Function.Injective (fderiv ℝ immersion x)
  unit : ∀ x ∈ region, herm_inner (normal x).val (normal x).val = 1
  orthogonal : ∀ x ∈ region, ∀ v, herm_inner (normal x).val (fderiv ℝ immersion x v).val = 0

namespace OrientedImmersion

private def hermBilinearLin (n : ℕ) : Herm n →ₗ[ℝ] Herm n →ₗ[ℝ] ℝ :=
  (((LinearMap.mul ℝ (A := (Matrix (Fin n) (Fin n) ℂ))).compr₂
    (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ))).compl₁₂
    (Herm n).subtype
    (Herm n).subtype)
private def hermBilinear (n : ℕ) : Herm n →L[ℝ] Herm n →L[ℝ] ℝ := (hermBilinearLin n).toContinuousBilinearMap

private def frameMetric {n m : ℕ} (e : Fin m → (Fin m → ℝ) → Herm n) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := fun i j => herm_inner (e i x).val (e j x).val
private lemma frameMetric_posdef {n m : ℕ} (e : Fin m → (Fin m → ℝ) → Herm n) (x : Fin m → ℝ)
    (he : LinearIndependent ℝ (fun i => e i x)) : (frameMetric e x).PosDef := by
  let : NormedAddCommGroup ((Matrix (Fin n) (Fin n) ℂ)) := Matrix.toMatrixNormedAddCommGroup 1 Matrix.PosDef.one
  let : SeminormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup 1 Matrix.PosSemidef.one
  let : InnerProductSpace ℂ ((Matrix (Fin n) (Fin n) ℂ)) := Matrix.toMatrixInnerProductSpace 1 Matrix.PosSemidef.one
  let : InnerProductSpace ℝ ((Matrix (Fin n) (Fin n) ℂ)) := InnerProductSpace.rclikeToReal ℂ ((Matrix (Fin n) (Fin n) ℂ))
  have hi (A B : Herm n) : inner ℝ A B = herm_inner A.val B.val := by
    change (B.val*1*A.valᴴ).trace.re = (A.val*B.val).trace.re
    rw [Matrix.mul_one,A.property.isHermitian.eq,Matrix.trace_mul_comm]
  have hg : Matrix.gram ℝ (fun i => e i x) = frameMetric e x := by ext i j; exact hi _ _
  rw [← hg]
  exact Matrix.posDef_gram_of_linearIndependent he

private def tangentFrame {n : ℕ} (C : OrientedImmersion n) (i : Fin (n ^ 2 - 1)) (x : (Coordinates n)) : Herm n :=
  fderiv ℝ C.immersion x (Pi.single i 1)
def rootMetric {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) : Matrix (Fin (n ^ 2 - 1)) (Fin (n ^ 2 - 1)) ℝ :=
  frameMetric (tangentFrame C) x
private lemma tangentFrame_independent {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    LinearIndependent ℝ (fun i => tangentFrame C i x) := by
  simpa only [tangentFrame,Function.comp_def,Pi.basisFun_apply,ContinuousLinearMap.coe_coe] using (Pi.basisFun ℝ (Fin (n ^ 2 - 1))).linearIndependent.map'
    (fderiv ℝ C.immersion x).toLinearMap (LinearMap.ker_eq_bot.mpr (C.injective_derivative x hx))
private lemma rootMetric_posdef {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    (rootMetric C x).PosDef := frameMetric_posdef _ _ (tangentFrame_independent C x hx)

private def fullFrame {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) : (Coordinates n) × ℝ →L[ℝ] Herm n :=
  (fderiv ℝ C.immersion x).comp (ContinuousLinearMap.fst ℝ ((Coordinates n)) ℝ) +
    (ContinuousLinearMap.snd ℝ ((Coordinates n)) ℝ).smulRight (C.normal x)
private lemma fullFrame_apply {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (v : (Coordinates n) × ℝ) :
    fullFrame C x v = fderiv ℝ C.immersion x v.1 + v.2 • C.normal x := rfl

private lemma fullFrame_injective {n : ℕ} (C : OrientedImmersion n) (x : Coordinates n) (hx : x ∈ C.region) :
    Function.Injective (fullFrame C x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fullFrame C x v = 0 at hv
  have hinner := congrArg (hermBilinear n (C.normal x)) hv
  rw [fullFrame_apply C, map_add, map_smul,
    show hermBilinear n (C.normal x) (fderiv ℝ C.immersion x v.1) = 0
      from C.orthogonal x hx _, show hermBilinear n (C.normal x) (C.normal x) = 1 from C.unit x hx]
    at hinner
  have ht : v.2 = 0 := by simpa using hinner
  rw [fullFrame_apply C, ht, zero_smul, add_zero] at hv
  have hv1 : v.1 = 0 := (C.injective_derivative x hx) (hv.trans (map_zero _).symm)
  exact Prod.ext hv1 ht

private lemma fullFrame_finrank {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ((Coordinates n) × ℝ) = Module.finrank ℝ (Herm n) := by
  have hH := (readoutEquiv n).finrank_eq
  have hdim : Module.finrank ℝ (Herm n) = n^2 := by
    rw [hH]
    simp
    ring
  rw [hdim]
  simp only [Module.finrank_prod,Module.finrank_self]
  have hc : Module.finrank ℝ ((Coordinates n)) = n ^ 2 - 1 := by simp
  rw [hc]
  have hn2 : 1 ≤ n^2 := by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt hn))
  omega
private def fullFrameEquiv {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    ((Coordinates n) × ℝ) ≃L[ℝ] Herm n :=
  (LinearMap.linearEquivOfInjective (fullFrame C x).toLinearMap
    (fullFrame_injective C x hx) (fullFrame_finrank hn)).toContinuousLinearEquiv

private def de {n : ℕ} (C : OrientedImmersion n) (i j : (Fin (n ^ 2 - 1))) (x : (Coordinates n)) : Herm n :=
  fderiv ℝ (tangentFrame C i) x (Pi.single j 1)
private def secondForm {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (i j : (Fin (n ^ 2 - 1))) : ℝ :=
  hermBilinear n (C.normal x) (de C i j x)
private lemma B_symm {n : ℕ} (V W : Herm n) : hermBilinear n V W = hermBilinear n W V :=
  herm_inner_symm _ _
private lemma B_smooth {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → Herm n) (x : E)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => hermBilinear n (f t) (g t)) x := by
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun V : Herm n => V.val) := (Herm n).subtypeL.contDiff
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Matrix (Fin n) (Fin n) ℂ) × (Matrix (Fin n) (Fin n) ℂ) => (LinearMap.mul ℝ (A := Matrix (Fin n) (Fin n) ℂ)).toContinuousBilinearMap p.1 p.2) :=
    ((LinearMap.mul ℝ (A := Matrix (Fin n) (Fin n) ℂ)).toContinuousBilinearMap).isBoundedBilinearMap.contDiff
  exact ((Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap)).contDiff.contDiffAt.comp x
    (hm.contDiffAt.comp x ((hv.contDiffAt.comp x hf).prodMk (hv.contDiffAt.comp x hg)))
private lemma B_fderiv {n : ℕ} (f g : (Coordinates n) → Herm n) (x v : (Coordinates n))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun t => hermBilinear n (f t) (g t)) x v =
      hermBilinear n (f x) (fderiv ℝ g x v) + hermBilinear n (fderiv ℝ f x v) (g x) := by
  rw [(hermBilinear n).fderiv_of_bilinear hf hg]
  rfl
private lemma frame_smooth {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i : (Fin (n ^ 2 - 1))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (tangentFrame C i) x := by
  exact ((C.smooth x hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
private lemma de_smooth {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (de C i j) x := by
  exact ((frame_smooth C x hx i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

private lemma b_differentiable {n : ℕ} (C : OrientedImmersion n) (x : Coordinates n) (hx : x ∈ C.region)
    (i j : Fin (n ^ 2 - 1)) : DifferentiableAt ℝ (fun t => secondForm C t i j) x :=
  ((hermBilinear n).hasFDerivAt_of_bilinear (C.normal_differentiable x hx).hasFDerivAt
    ((de_smooth C x hx i j).differentiableAt (by simp)).hasFDerivAt).differentiableAt

private lemma metric_entry_smooth {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => rootMetric C t i j) x :=
  B_smooth (tangentFrame C i) (tangentFrame C j) x (frame_smooth C x hx i) (frame_smooth C x hx j)
private lemma frame_second {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    de C i j x = fderiv ℝ (fderiv ℝ C.immersion) x (Pi.single j 1) (Pi.single i 1) := by
  unfold de tangentFrame
  rw [fderiv_clm_apply ((C.smooth x hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp))
    (differentiableAt_const _)]
  simp
private lemma de_symm {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    de C i j x = de C j i x := by
  rw [frame_second C x hx i j,frame_second C x hx j i]
  exact (C.smooth x hx).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _
private lemma de_mixed {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j k : (Fin (n ^ 2 - 1))) :
    fderiv ℝ (de C i j) x (Pi.single k 1) = fderiv ℝ (de C i k) x (Pi.single j 1) := by
  unfold de
  rw [fderiv_clm_apply ((frame_smooth C x hx i).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)) (differentiableAt_const _),
    fderiv_clm_apply ((frame_smooth C x hx i).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)) (differentiableAt_const _)]
  simpa using (frame_smooth C x hx i).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) (Pi.single k 1) (Pi.single j 1)

private lemma N_orthogonal {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i : (Fin (n ^ 2 - 1))) :
    hermBilinear n (C.normal x) (tangentFrame C i x) = 0 :=
  C.orthogonal x hx _
private lemma DN_orthogonal {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (v : (Coordinates n)) :
    hermBilinear n (C.normal x) (fderiv ℝ C.normal x v) = 0 := by
  have he : (fun t => hermBilinear n (C.normal t) (C.normal t)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [C.open_region.mem_nhds hx] with t ht
    exact C.unit t ht
  have hh := congrArg (fun L : (Coordinates n) →L[ℝ] ℝ => L v) (he.fderiv_eq (𝕜 := ℝ))
  rw [B_fderiv C.normal C.normal x v (C.normal_differentiable x hx)
    (C.normal_differentiable x hx)] at hh
  rw [B_symm (fderiv ℝ C.normal x v) (C.normal x)] at hh
  have hc : fderiv ℝ (fun _ : (Coordinates n) => (1 : ℝ)) x v = 0 := by simp
  rw [hc] at hh
  linarith
private lemma DN_frame {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    hermBilinear n (tangentFrame C i x) (fderiv ℝ C.normal x (Pi.single j 1)) = - secondForm C x i j := by
  have he : (fun t => hermBilinear n (C.normal t) (tangentFrame C i t)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [C.open_region.mem_nhds hx] with t ht
    exact N_orthogonal C t ht i
  have hh := congrArg (fun L : (Coordinates n) →L[ℝ] ℝ => L (Pi.single j 1)) (he.fderiv_eq (𝕜 := ℝ))
  rw [B_fderiv C.normal (tangentFrame C i) x _ (C.normal_differentiable x hx)
    ((frame_smooth C x hx i).differentiableAt (by simp))] at hh
  rw [B_symm (fderiv ℝ C.normal x (Pi.single j 1)) (tangentFrame C i x)] at hh
  have hc : fderiv ℝ (fun _ : (Coordinates n) => (0 : ℝ)) x (Pi.single j 1) = 0 := by simp
  rw [hc] at hh
  change secondForm C x i j + _ = 0 at hh
  linarith
private lemma christoffel_frame {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (k i j : (Fin (n ^ 2 - 1))) :
    EuclideanHypersurfaceGauss.christoffel (rootMetric C) x k i j =
      ∑ l, (rootMetric C x)⁻¹ k l * hermBilinear n (tangentFrame C l x) (de C i j x) := by
  unfold EuclideanHypersurfaceGauss.christoffel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (1/2 : ℝ) * ((rootMetric C x)⁻¹ k l *
    (fderiv ℝ (fun t => hermBilinear n (tangentFrame C l t) (tangentFrame C j t)) x (Pi.single i 1) +
    fderiv ℝ (fun t => hermBilinear n (tangentFrame C l t) (tangentFrame C i t)) x (Pi.single j 1) -
    fderiv ℝ (fun t => hermBilinear n (tangentFrame C i t) (tangentFrame C j t)) x (Pi.single l 1))) = _
  rw [B_fderiv _ _ x _ ((frame_smooth C x hx l).differentiableAt (by simp)) ((frame_smooth C x hx j).differentiableAt (by simp)),
    B_fderiv _ _ x _ ((frame_smooth C x hx l).differentiableAt (by simp)) ((frame_smooth C x hx i).differentiableAt (by simp)),
    B_fderiv _ _ x _ ((frame_smooth C x hx i).differentiableAt (by simp)) ((frame_smooth C x hx j).differentiableAt (by simp))]
  change _ * ( _ * (hermBilinear n (tangentFrame C l x) (de C j i x) + hermBilinear n (de C l i x) (tangentFrame C j x) +
    (hermBilinear n (tangentFrame C l x) (de C i j x) + hermBilinear n (de C l j x) (tangentFrame C i x)) -
    (hermBilinear n (tangentFrame C i x) (de C j l x) + hermBilinear n (de C i l x) (tangentFrame C j x)))) = _
  rw [de_symm C x hx j i,de_symm C x hx l i,de_symm C x hx l j,B_symm (de C j l x) (tangentFrame C i x)]
  ring
private def dual {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (k : (Fin (n ^ 2 - 1))) : Herm n →L[ℝ] ℝ :=
  ∑ l, (rootMetric C x)⁻¹ k l • hermBilinear n (tangentFrame C l x)
private lemma dual_apply {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (k : (Fin (n ^ 2 - 1))) (V : Herm n) :
    dual C x k V = ∑ l, (rootMetric C x)⁻¹ k l * hermBilinear n (tangentFrame C l x) V := by
  simp [dual]
private lemma metric_isUnit {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    IsUnit (rootMetric C x).det := isUnit_iff_ne_zero.mpr (ne_of_gt (rootMetric_posdef C x hx).det_pos)
private lemma metric_symmetric {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) : (rootMetric C x).IsSymm := by
  ext i j
  exact B_symm _ _
private lemma dual_frame {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (k i : (Fin (n ^ 2 - 1))) :
    dual C x k (tangentFrame C i x) = if k=i then 1 else 0 := by
  rw [dual_apply C]
  change (∑ l, (rootMetric C x)⁻¹ k l * rootMetric C x l i) = _
  have hh := congrArg (fun A : Matrix ((Fin (n ^ 2 - 1))) ((Fin (n ^ 2 - 1))) ℝ => A k i)
    (Matrix.nonsing_inv_mul (rootMetric C x) (metric_isUnit C x hx))
  simpa only [Matrix.mul_apply,Matrix.one_apply] using hh
private lemma dual_N {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (k : (Fin (n ^ 2 - 1))) :
    dual C x k (C.normal x) = 0 := by
  rw [dual_apply C]
  have hh (l : (Fin (n ^ 2 - 1))) : hermBilinear n (tangentFrame C l x) (C.normal x) = 0 :=
    (B_symm _ _).trans (N_orthogonal C x hx l)
  simp_rw [hh]
  simp
private lemma immersion_derivative_expansion {n : ℕ} (C : OrientedImmersion n) (x v : (Coordinates n)) :
    fderiv ℝ C.immersion x v = ∑ i, v i • tangentFrame C i x := by
  have he : (∑ i : (Fin (n ^ 2 - 1)), v i • Pi.single i (1 : ℝ)) = v := by
    ext k
    simp [Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← he]
  rw [map_sum]
  simp only [map_smul,tangentFrame]
private lemma dual_derivative {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (k : (Fin (n ^ 2 - 1))) (v : (Coordinates n)) :
    dual C x k (fderiv ℝ C.immersion x v) = v k := by
  rw [immersion_derivative_expansion C,map_sum]
  simp [map_smul,dual_frame C hn x hx]
private lemma frame_decomposition {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (V : Herm n) :
    V = (∑ k, dual C x k V • tangentFrame C k x) + hermBilinear n (C.normal x) V • C.normal x := by
  obtain ⟨v,hv⟩ := (fullFrameEquiv C hn x hx).surjective V
  change fullFrame C x v = V at hv
  subst V
  rw [fullFrame_apply C]
  change fderiv ℝ C.immersion x v.1 + v.2 • C.normal x =
    (∑ k, dual C x k (fderiv ℝ C.immersion x v.1 + v.2 • C.normal x) • tangentFrame C k x) +
    hermBilinear n (C.normal x) (fderiv ℝ C.immersion x v.1 + v.2 • C.normal x) • C.normal x
  have hd : ∀ k, dual C x k (fderiv ℝ C.immersion x v.1 + v.2 • C.normal x) = v.1 k := by
    intro k
    rw [map_add,map_smul,dual_derivative C hn x hx,dual_N C x hx]
    simp
  simp_rw [hd]
  have hN : hermBilinear n (C.normal x) (fderiv ℝ C.immersion x v.1 + v.2 • C.normal x) = v.2 := by
    rw [map_add,map_smul]
    have hz : hermBilinear n (C.normal x) (fderiv ℝ C.immersion x v.1) = 0 := C.orthogonal x hx _
    rw [hz, show hermBilinear n (C.normal x) (C.normal x) = 1 from C.unit x hx]
    simp
  rw [hN,immersion_derivative_expansion C]
private lemma inverse_metric_smooth {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (rootMetric C t)⁻¹ i j) x :=
  EuclideanHypersurfaceGauss.inverse_entry_contDiffAt (rootMetric C) x (metric_entry_smooth C x hx)
    (isUnit_iff_ne_zero.mp (metric_isUnit C x hx)) i j
private lemma christoffel_smooth {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (k i j : (Fin (n ^ 2 - 1))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => EuclideanHypersurfaceGauss.christoffel (rootMetric C) t k i j) x := by
  have he : (fun t => EuclideanHypersurfaceGauss.christoffel (rootMetric C) t k i j) =ᶠ[𝓝 x]
    (fun t => ∑ l, (rootMetric C t)⁻¹ k l * hermBilinear n (tangentFrame C l t) (de C i j t)) := by
    filter_upwards [C.open_region.mem_nhds hx] with t ht
    exact christoffel_frame C t ht k i j
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.sum
  intro l _
  exact (inverse_metric_smooth C hn x hx k l).mul
    (B_smooth _ _ x (frame_smooth C x hx l) (de_smooth C x hx i j))
private lemma frame_structure {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    de C i j x = structureRHS (tangentFrame C) C.normal (EuclideanHypersurfaceGauss.christoffel (rootMetric C)) (secondForm C) i j x := by
  rw [frame_decomposition C hn x hx (de C i j x)]
  unfold structureRHS secondForm
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [christoffel_frame C x hx,dual_apply C]
private lemma b_symm {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    secondForm C x i j = secondForm C x j i := by
  unfold secondForm
  rw [de_symm C x hx]
private lemma DN_dual {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) (hx : x ∈ C.region) (k j : (Fin (n ^ 2 - 1))) :
    dual C x k (fderiv ℝ C.normal x (Pi.single j 1)) = -∑ l, (rootMetric C x)⁻¹ k l * Matrix.of (secondForm C x) j l := by
  rw [dual_apply C]
  simp_rw [DN_frame C x hx,← b_symm C x hx j]
  simp [Finset.sum_neg_distrib]
private lemma coordinate_ricci {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (i j : (Fin (n ^ 2 - 1))) :
    EuclideanHypersurfaceGauss.ricci (rootMetric C) x i j =
      secondForm C x i j * (∑ k, ∑ l, (rootMetric C x)⁻¹ k l * Matrix.of (secondForm C x) k l) -
      ∑ k, ∑ l, secondForm C x i k * (rootMetric C x)⁻¹ k l * Matrix.of (secondForm C x) j l := by
  apply ricci_of_structure (rootMetric C) (tangentFrame C) C.normal (secondForm C) x (dual C x)
  · intro l; exact (frame_smooth C x hx l).differentiableAt (by simp)
  · exact C.normal_differentiable x hx
  · intro l i j; exact (christoffel_smooth C hn x hx l i j).differentiableAt (by simp)
  · intro i j; exact b_differentiable C x hx i j
  · exact dual_frame C hn x hx
  · exact dual_N C x hx
  · intro i j
    filter_upwards [C.open_region.mem_nhds hx] with t ht
    exact frame_structure C hn t ht i j
  · exact de_mixed C x hx
  · intro k i j; rw [christoffel_frame C x hx,christoffel_frame C x hx,de_symm C x hx]
  · exact DN_dual C x hx
private lemma ricci_matrix_gauss {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    (Matrix.of (fun i j => ricci (rootMetric C) x i j)) = ((rootMetric C x)⁻¹ * Matrix.of (secondForm C x)).trace • Matrix.of (secondForm C x) -
      Matrix.of (secondForm C x) * (rootMetric C x)⁻¹ * Matrix.of (secondForm C x) := by
  ext i j
  simp only [Matrix.of_apply]
  rw [coordinate_ricci C hn x hx]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  have ht : (∑ k : (Fin (n ^ 2 - 1)), ∑ l : (Fin (n ^ 2 - 1)), (rootMetric C x)⁻¹ k l * secondForm C x k l) =
      ∑ k : (Fin (n ^ 2 - 1)), ∑ l : (Fin (n ^ 2 - 1)), (rootMetric C x)⁻¹ k l * secondForm C x l k := by
    simp_rw [b_symm C x hx]
  rw [ht,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [b_symm C x hx j k]
private lemma coordinate_gauss_scalar {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) :
    EuclideanHypersurfaceGauss.scalarCurvature (rootMetric C) x =
      ((rootMetric C x)⁻¹ * Matrix.of (secondForm C x)).trace^2 - (((rootMetric C x)⁻¹ * Matrix.of (secondForm C x))^2).trace :=
  coordinate_gauss_scalar_of_ricci (rootMetric C) x (secondForm C x) (metric_symmetric C x)
    (ricci_matrix_gauss C hn x hx)

private def shapeMatrix {n : ℕ} (C : OrientedImmersion n) (x : (Coordinates n)) : Matrix ((Fin (n ^ 2 - 1))) ((Fin (n ^ 2 - 1))) ℝ :=
  - ((rootMetric C x)⁻¹ * Matrix.of (secondForm C x))

private lemma pi_derivative_expansion {n : ℕ} (L : (Coordinates n) →L[ℝ] Herm n) (v : (Coordinates n)) :
    L v = ∑ j : (Fin (n ^ 2 - 1)), v j • L (Pi.single j 1) := by
  have he : (∑ j : (Fin (n ^ 2 - 1)), v j • Pi.single j (1 : ℝ)) = v := by
    ext k
    simp [Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← he]
  rw [map_sum]
  simp only [map_smul]
private lemma DN_dual_vector {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (k : (Fin (n ^ 2 - 1))) (v : (Coordinates n)) :
    dual C x k (fderiv ℝ C.normal x v) = (shapeMatrix C x).toLin' v k := by
  rw [pi_derivative_expansion,map_sum]
  simp only [map_smul,smul_eq_mul]
  simp_rw [DN_dual C x hx]
  change (∑ j : (Fin (n ^ 2 - 1)), v j * (-∑ l : (Fin (n ^ 2 - 1)), (rootMetric C x)⁻¹ k l * Matrix.of (secondForm C x) j l)) =
    ∑ j : (Fin (n ^ 2 - 1)), (-(∑ l : (Fin (n ^ 2 - 1)), (rootMetric C x)⁻¹ k l * Matrix.of (secondForm C x) l j)) * v j
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.of_apply]
  rw [b_symm C x hx]
private lemma DN_fullFrame {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (v : (Coordinates n)) :
    fderiv ℝ C.normal x v = fullFrame C x ((shapeMatrix C x).toLin' v,0) := by
  rw [frame_decomposition C hn x hx (fderiv ℝ C.normal x v),DN_orthogonal C x hx,
    zero_smul,add_zero,fullFrame_apply C,zero_smul,add_zero,immersion_derivative_expansion C]
  simp_rw [DN_dual_vector C hn x hx]

private lemma shape_conjugate {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (S : Module.End ℝ (Herm n))
    (hSN : S (C.normal x) = 0)
    (hS : ∀ v, S (fderiv ℝ C.immersion x v) = fderiv ℝ C.normal x v) :
    (fullFrameEquiv C hn x hx).symm.toLinearEquiv.conj (S) =
      ((shapeMatrix C x).toLin').prodMap (0 : ℝ →ₗ[ℝ] ℝ) := by
  apply LinearMap.ext
  intro v
  apply (fullFrameEquiv C hn x hx).injective
  simp (config := { congrConsts := false }) only [LinearEquiv.conj_apply,LinearMap.comp_apply]
  change (fullFrameEquiv C hn x hx) ((fullFrameEquiv C hn x hx).symm
    (S ((fullFrameEquiv C hn x hx) v))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change S (fullFrame C x v) = fullFrame C x ((shapeMatrix C x).toLin' v.1,0)
  rw [fullFrame_apply C,map_add,map_smul,
    hSN,smul_zero,add_zero,
    hS, DN_fullFrame C hn x hx]
private lemma shape_trace {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (S : Module.End ℝ (Herm n))
    (hSN : S (C.normal x) = 0)
    (hS : ∀ v, S (fderiv ℝ C.immersion x v) = fderiv ℝ C.normal x v) :
    LinearMap.trace ℝ (Herm n) (S) = (shapeMatrix C x).trace := by
  rw [← LinearMap.trace_conj' (S) (fullFrameEquiv C hn x hx).symm.toLinearEquiv,
    shape_conjugate C hn x hx S hSN hS,LinearMap.trace_prodMap']
  simp
private lemma shape_square_trace {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (S : Module.End ℝ (Herm n))
    (hSN : S (C.normal x) = 0)
    (hS : ∀ v, S (fderiv ℝ C.immersion x v) = fderiv ℝ C.normal x v) :
    LinearMap.trace ℝ (Herm n) ((S)^2) = ((shapeMatrix C x)^2).trace := by
  let e := (fullFrameEquiv C hn x hx).symm.toLinearEquiv
  have hp : e.conj ((S)^2) =
      (((shapeMatrix C x).toLin')^2).prodMap (0 : ℝ →ₗ[ℝ] ℝ) := by
    have he : e.conj ((S)^2) = (e.conj (S))^2 :=
      e.conjRingEquiv.map_pow _ 2
    rw [he, shape_conjugate C hn x hx S hSN hS]
    ext v <;> simp [pow_two,Module.End.mul_apply]
  rw [← LinearMap.trace_conj' _ e,hp,LinearMap.trace_prodMap']
  simp only [map_zero,add_zero,← Matrix.toLin'_pow,Matrix.trace_toLin'_eq]
theorem coordinate_shape_gauss {n : ℕ} (C : OrientedImmersion n) (hn : 0 < n) (x : (Coordinates n)) (hx : x ∈ C.region) (S : Module.End ℝ (Herm n))
    (hSN : S (C.normal x) = 0)
    (hS : ∀ v, S (fderiv ℝ C.immersion x v) = fderiv ℝ C.normal x v) :
    EuclideanHypersurfaceGauss.scalarCurvature (rootMetric C) x =
      (LinearMap.trace ℝ (Herm n) (S))^2 -
        LinearMap.trace ℝ (Herm n) ((S)^2) := by
  rw [coordinate_gauss_scalar C hn x hx,shape_trace C hn x hx S hSN hS, shape_square_trace C hn x hx S hSN hS]
  simp only [shapeMatrix,Matrix.trace_neg,neg_sq,neg_sq]

end OrientedImmersion

section
variable {m : ℕ}
private lemma christoffel_congr_nhds (g h : (Fin m → ℝ) → (Matrix (Fin m) (Fin m) ℝ)) (x : (Fin m → ℝ)) (heq : g =ᶠ[𝓝 x] h)
    (k i j : Fin m) : christoffel g x k i j = christoffel h x k i j := by
  have hd (a b : Fin m) : fderiv ℝ (fun t => g t a b) x = fderiv ℝ (fun t => h t a b) x := by
    have hh : (fun t => g t a b) =ᶠ[𝓝 x] (fun t => h t a b) := heq.mono (fun _ hz => congrArg (fun A : (Matrix (Fin m) (Fin m) ℝ) => A a b) hz)
    exact hh.fderiv_eq
  unfold christoffel
  rw [heq.eq_of_nhds]
  simp_rw [hd]
private lemma christoffel_eventually_congr (g h : (Fin m → ℝ) → (Matrix (Fin m) (Fin m) ℝ)) (x : (Fin m → ℝ)) (heq : g =ᶠ[𝓝 x] h)
    (k i j : Fin m) :
    (fun t => christoffel g t k i j) =ᶠ[𝓝 x] (fun t => christoffel h t k i j) := by
  filter_upwards [heq.eventuallyEq_nhds] with t ht
  exact christoffel_congr_nhds g h t ht k i j
private lemma ricci_congr_nhds (g h : (Fin m → ℝ) → (Matrix (Fin m) (Fin m) ℝ)) (x : (Fin m → ℝ)) (heq : g =ᶠ[𝓝 x] h)
    (i j : Fin m) : ricci g x i j = ricci h x i j := by
  have hd (a b c : Fin m) :
      fderiv ℝ (fun t => christoffel g t a b c) x = fderiv ℝ (fun t => christoffel h t a b c) x :=
    (christoffel_eventually_congr g h x heq a b c).fderiv_eq
  unfold ricci
  simp_rw [hd,christoffel_congr_nhds g h x heq]
theorem scalarCurvature_congr_nhds (g h : (Fin m → ℝ) → (Matrix (Fin m) (Fin m) ℝ)) (x : (Fin m → ℝ)) (heq : g =ᶠ[𝓝 x] h) :
    scalarCurvature g x = scalarCurvature h x := by
  unfold scalarCurvature
  rw [heq.eq_of_nhds]
  simp_rw [ricci_congr_nhds g h x heq]
end

end D5.S3.Geometry.AlphaGeometry.HermitianImmersionGauss
