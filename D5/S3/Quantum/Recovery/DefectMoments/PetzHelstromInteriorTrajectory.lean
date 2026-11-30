/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: An affine change of threshold gives the interior Helstrom integral for entropy loss. -/

import D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral (forwardProfile)
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
  (relativeEntropyLoss_eq_integral_helstromGapDensity_of_support)
open D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity
  (helstromGap helstromGapDensity helstromGap_eq_forwardProfile_sub)

namespace D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private theorem forwardProfile_eq_rtrace_posPart {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (u : ℝ) :
    forwardProfile hA hB u = rtrace (A - u • B)⁺ := by
  have hX := hA.sub (hB.smul (IsSelfAdjoint.all u))
  have hpart : hermPosPart hX = (A - u • B)⁺ := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp), hX.cfc_eq]
    rfl
  exact congrArg (fun X : Matrix n n ℂ => rtrace X) hpart

omit [Fintype n] [DecidableEq n] in
private theorem mixture_sub_affine_smul (A B : Matrix n n ℂ) (t u : ℝ) :
    ((1 - t) • B + t • A) - (1 - t + t * u) • B = t • (A - u • B) := by
  rw [smul_sub, smul_smul, add_smul]
  abel

private theorem helstromGap_eq_zero_of_nonpos
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (htr : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {u : ℝ} (hu : u ≤ 0) : helstromGap T ρ σ u = 0 := by
  have hpencil : (ρ - u • σ).PosSemidef := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hρ.add (hσ.smul (neg_nonneg.mpr hu))
  have hmap : T (ρ - u • σ) = T ρ - u • T σ :=
    ((T.restrictScalars ℝ).map_sub ρ (u • σ)).trans
      (congrArg (fun X => T ρ - X) ((T.restrictScalars ℝ).map_smul u σ))
  rw [helstromGap_eq_forwardProfile_sub T htr hρ.isHermitian hσ.isHermitian
    (hpos ρ hρ).isHermitian (hpos σ hσ).isHermitian]
  simp only [forwardProfile_eq_rtrace_posPart]
  rw [← hmap, (CFC.posPart_eq_self _).2 hpencil.nonneg,
    (CFC.posPart_eq_self _).2 (hpos _ hpencil).nonneg]
  simp only [rtrace, htr, sub_self]

/-- The normalized finite Umegaki loss along the interior mixture is the
integral of the endpoint Helstrom gap with the affine threshold denominator.
Trace preservation supplies the equality of input and output pencil traces. -/
theorem relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (htr : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hin : ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hout : ∀ v, T σ *ᵥ v = 0 → T ρ *ᵥ v = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let ρt := (1 - t) • σ + t • ρ
    IntegrableOn (fun u => helstromGap T ρ σ u / (1 - t + t * u)) (Ioi 0) ∧
    ((ρt * (CFC.log ρt - CFC.log σ)).trace.re -
      (T ρt * (CFC.log (T ρt) - CFC.log (T σ))).trace.re) / t ^ 2 =
      ∫ u in Ioi (0 : ℝ), helstromGap T ρ σ u / (1 - t + t * u) := by
  dsimp only
  let ρt := (1 - t) • σ + t • ρ
  have htref : 0 < 1 - t := sub_pos.mpr ht1
  have hρt : ρt.PosSemidef := (hσ.smul htref.le).add (hρ.smul ht.le)
  have hmap : T ρt = (1 - t) • T σ + t • T ρ := by
    change (T.restrictScalars ℝ) ((1 - t) • σ + t • ρ) =
      (1 - t) • (T.restrictScalars ℝ) σ + t • (T.restrictScalars ℝ) ρ
    simp only [map_add, LinearMap.map_smul]
  have hin_t (v : n → ℂ) (hv : σ *ᵥ v = 0) : ρt *ᵥ v = 0 := by
    simp only [ρt, Matrix.add_mulVec, Matrix.smul_mulVec, hv, hin v hv, smul_zero, add_zero]
  have hout_t (v : k → ℂ) (hv : T σ *ᵥ v = 0) : T ρt *ᵥ v = 0 := by
    simp only [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, hv, hout v hv, smul_zero, add_zero]
  obtain ⟨hg_integrable, hloss⟩ :=
    relativeEntropyLoss_eq_integral_helstromGapDensity_of_support T hpos htr hρt hσ hin_t hout_t

  let φ (u : ℝ) := 1 - t + t * u
  let g := helstromGapDensity T ρt σ
  let f (u : ℝ) := helstromGap T ρ σ u / φ u
  have hgap (u : ℝ) : helstromGap T ρt σ (φ u) = t * helstromGap T ρ σ u := by
    rw [helstromGap_eq_forwardProfile_sub T htr hρt.isHermitian hσ.isHermitian
      (hpos ρt hρt).isHermitian (hpos σ hσ).isHermitian,
      helstromGap_eq_forwardProfile_sub T htr hρ.isHermitian hσ.isHermitian
        (hpos ρ hρ).isHermitian (hpos σ hσ).isHermitian]
    simp only [forwardProfile_eq_rtrace_posPart]
    rw [hmap]
    simp only [ρt, φ, mixture_sub_affine_smul, CFC.posPart_smul_of_nonneg ht.le,
      rtrace, Matrix.trace_smul, RCLike.smul_re, mul_sub]
  have hdensity (s : ℝ) : g s = helstromGap T ρt σ s / s := by
    change helstromGapDensity T ρt σ s = _
    rw [helstromGapDensity, helstromGap, div_div]

  have hφ_inv (s : ℝ) : φ ((s - (1 - t)) / t) = s := by
    change 1 - t + t * ((s - (1 - t)) / t) = s
    rw [mul_div_cancel₀ _ ht.ne']
    ring
  have himage : φ '' Ioi (0 : ℝ) = Ioi (1 - t) := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      change 1 - t < 1 - t + t * u
      exact lt_add_of_pos_right _ (mul_pos ht (show 0 < u from hu))
    · intro hs
      exact ⟨(s - (1 - t)) / t, div_pos (sub_pos.mpr hs) ht, hφ_inv s⟩
  have hsubset : Ioi (1 - t) ⊆ Ioi (0 : ℝ) := fun _ hs => htref.trans hs
  have hzero : ∀ s ∈ Ioi (0 : ℝ) \ Ioi (1 - t), g s = 0 := by
    intro s hs
    have hs' : s ≤ 1 - t := le_of_not_gt (show ¬ 1 - t < s from hs.2)
    have hu : (s - (1 - t)) / t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs') ht.le
    have h := hgap ((s - (1 - t)) / t)
    rw [hφ_inv, helstromGap_eq_zero_of_nonpos T hpos htr hρ hσ hu, mul_zero] at h
    rw [hdensity, h, zero_div]

  have hderiv (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) : HasDerivWithinAt φ t (Ioi 0) u := by
    have h : HasDerivAt φ t u := by
      simpa only [φ, id_eq, mul_one] using ((hasDerivAt_id u).const_mul t).const_add (1 - t)
    exact h.hasDerivWithinAt
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro u _ v _ h
    change 1 - t + t * u = 1 - t + t * v at h
    exact mul_left_cancel₀ ht.ne' (add_left_cancel h)
  have hintegrand : EqOn (fun u => |t| • g (φ u)) (fun u => t ^ 2 * f u) (Ioi 0) := by
    intro u _
    change |t| * g (φ u) = t ^ 2 * f u
    rw [abs_of_pos ht, hdensity, hgap]
    simp only [f, div_eq_mul_inv]
    ring
  have hg_image : IntegrableOn g (φ '' Ioi (0 : ℝ)) := by
    rw [himage]
    exact hg_integrable.mono_set hsubset
  have hscaled : IntegrableOn (fun u => t ^ 2 * f u) (Ioi (0 : ℝ)) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul (f := φ) (f' := fun _ => t)
      measurableSet_Ioi hderiv hinj g).mp hg_image).congr_fun hintegrand measurableSet_Ioi
  have ht_sq_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have hf : IntegrableOn f (Ioi (0 : ℝ)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ht_sq_ne) f).mp hscaled
  refine ⟨hf, (div_eq_iff ht_sq_ne).2 ?_⟩
  calc
    _ = ∫ s in Ioi (0 : ℝ), g s := hloss
    _ = ∫ s in Ioi (1 - t), g s :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset hzero
    _ = ∫ u in Ioi (0 : ℝ), |t| • g (φ u) := by
      simpa only [himage] using
        integral_image_eq_integral_abs_deriv_smul (f := φ) (f' := fun _ => t)
          measurableSet_Ioi hderiv hinj g
    _ = ∫ u in Ioi (0 : ℝ), t ^ 2 * f u :=
      setIntegral_congr_fun measurableSet_Ioi hintegrand
    _ = (∫ u in Ioi (0 : ℝ), f u) * t ^ 2 := by
      rw [integral_const_mul]
      exact mul_comm _ _

end D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory
