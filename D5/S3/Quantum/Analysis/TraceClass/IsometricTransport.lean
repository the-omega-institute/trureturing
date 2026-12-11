/- GID: D5/S3/Quantum/Analysis/TraceClass/IsometricTransport
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-class norm under isometric zero extension and unitary conjugation. -/

import D5.S3.Quantum.Analysis.TraceClass.Banach
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! Trace-class norm under isometric zero extension and unitary conjugation. -/

section

open ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace D5.S3.Quantum.Analysis.TraceClass
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def isometricSandwich (J : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  J.toContinuousLinearMap.comp (T.comp J.toContinuousLinearMap.adjoint)

private theorem isometricSandwich_apply (J : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (f : F) :
    isometricSandwich J T f = J (T (J.toContinuousLinearMap.adjoint f)) := rfl

private theorem isometricSandwich_mul (J : E →ₗᵢ[ℂ] F) (S T : E →L[ℂ] E) :
    isometricSandwich J (S * T) = isometricSandwich J S * isometricSandwich J T := by
  have hJ : J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = 1 :=
    (norm_map_iff_adjoint_comp_self _).mp J.norm_map
  have hleft (x : E) : J.toContinuousLinearMap.adjoint (J x) = x :=
    DFunLike.congr_fun hJ x
  ext1 f
  change isometricSandwich J (S * T) f = isometricSandwich J S (isometricSandwich J T f)
  rw [isometricSandwich_apply, isometricSandwich_apply, isometricSandwich_apply, hleft]
  rfl

private theorem isometricSandwich_star (J : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    isometricSandwich J (star T) = star (isometricSandwich J T) := by
  simp only [isometricSandwich, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private theorem isometricSandwich_nonneg (J : E →ₗᵢ[ℂ] F) {T : E →L[ℂ] E} (hT : 0 ≤ T) :
    0 ≤ isometricSandwich J T := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  simpa only [isometricSandwich, comp_assoc] using
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).conj_adjoint J.toContinuousLinearMap

private theorem isometricSandwich_abs (J : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    CFC.abs (isometricSandwich J T) = isometricSandwich J (CFC.abs T) := by
  change CFC.sqrt (star (isometricSandwich J T) * isometricSandwich J T) = _
  apply CFC.sqrt_unique _ (isometricSandwich_nonneg J (CFC.abs_nonneg T))
  rw [← isometricSandwich_mul, CFC.abs_mul_abs, isometricSandwich_mul, isometricSandwich_star]

theorem unitary_traceNorm (J : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (hT : IsTraceClass T) :
    ∃ h : IsTraceClass (isometricSandwich J.toLinearIsometry T),
      traceNorm (isometricSandwich J.toLinearIsometry T) h = traceNorm T hT := by
  classical
  have hT_copy := hT
  obtain ⟨w,b,hb⟩ := hT_copy
  let c : HilbertBasis w ℂ F := ⟨J.symm.trans b.repr⟩
  have hvec (i : w) : c i = J (b i) := rfl
  let b' : HilbertBasis (Set.range c) ℂ F :=
    HilbertBasis.mkOfOrthogonalEqBot c.orthonormal.toSubtypeRange (by
      rw [Subtype.range_val, ← Submodule.orthogonal_closure, c.dense_span,
        Submodule.top_orthogonal_eq_bot])
  let e := Equiv.ofInjective c c.orthonormal.linearIndependent.injective
  have hvec' (i : w) : b' (e i) = J (b i) := by
    rw [congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)]
    exact hvec i
  have hJ (x : E) : J.toLinearIsometry.toContinuousLinearMap.adjoint (J x) = x := by
    change (adjoint (J : E →L[ℂ] F)) (J x) = x
    rw [J.adjoint_eq_symm]
    exact J.symm_apply_apply x
  let g (i : Set.range c) := (⟪b' i, CFC.abs (isometricSandwich J.toLinearIsometry T) (b' i)⟫_ℂ).re
  have heq (i : w) : g (e i) = (⟪b i, CFC.abs T (b i)⟫_ℂ).re := by
    unfold g
    rw [isometricSandwich_abs, hvec', isometricSandwich_apply, hJ]
    change (⟪J (b i), J (CFC.abs T (b i))⟫_ℂ).re = _
    rw [J.inner_map_map]
  have hsum : HasSum g (traceNorm T hT) := by
    rw [traceNorm_eq_of_hilbertBasis hT b, ← e.hasSum_iff]
    simpa only [Function.comp_def, heq] using hb.hasSum
  let h : IsTraceClass (isometricSandwich J.toLinearIsometry T) := ⟨Set.range c,b',hsum.summable⟩
  refine ⟨h, ?_⟩
  rw [traceNorm_eq_of_hilbertBasis h b']
  exact hsum.tsum_eq

end
end D5.S3.Quantum.Analysis.TraceClass

end

section

open ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace D5.S3.Quantum.Analysis.TraceClass
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem isometricSandwich_traceNorm (J : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (hT : IsTraceClass T) :
    ∃ h : IsTraceClass (isometricSandwich J T),
      traceNorm (isometricSandwich J T) h = traceNorm T hT := by
  classical
  have hcopy := hT
  obtain ⟨w,b,hb⟩ := hcopy
  let J₀ := J.toContinuousLinearMap
  let N := J₀.adjoint.ker
  let _ : CompleteSpace N := J₀.adjoint.isClosed_ker.completeSpace_coe
  obtain ⟨u,c,_⟩ := exists_hilbertBasis ℂ N
  let v : w ⊕ u → F := Sum.elim (fun i => J (b i)) (fun i => (c i).val)
  have hN (i : u) : J₀.adjoint (c i).val = 0 := (c i).property
  have hJ (x : E) : J₀.adjoint (J x) = x :=
    DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self J₀).mp J.norm_map) x
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change ⟪J (b i), J (b j)⟫_ℂ = _
        rw [J.inner_map_map]
        simpa only [Sum.inl.injEq] using (orthonormal_iff_ite.mp b.orthonormal) i j
      | inr j =>
        change ⟪J₀ (b i), (c j).val⟫_ℂ = _
        rw [← adjoint_inner_right, hN, inner_zero_right]
        simp
    | inr i =>
      cases j with
      | inl j =>
        change ⟪(c i).val, J₀ (b j)⟫_ℂ = _
        rw [← adjoint_inner_left, hN, inner_zero_left]
        simp
      | inr j =>
        change ⟪c i, c j⟫_ℂ = _
        simpa only [Sum.inr.injEq] using (orthonormal_iff_ite.mp c.orthonormal) i j
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have horth (i : w ⊕ u) : ⟪v i, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx (v i) (Submodule.subset_span (Set.mem_range_self i))
    have hker : J₀.adjoint x = 0 := by
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, map_zero, adjoint_inner_right]
      exact horth (.inl i)
    let xN : N := ⟨x,hker⟩
    have hzero : xN = 0 := by
      apply c.repr.injective
      ext i
      rw [c.repr_apply_apply, map_zero]
      exact horth (.inr i)
    change x = 0
    exact congrArg Subtype.val hzero
  let d := HilbertBasis.mkOfOrthogonalEqBot hv htotal
  let d' : HilbertBasis (Set.range d) ℂ F :=
    HilbertBasis.mkOfOrthogonalEqBot d.orthonormal.toSubtypeRange (by
      rw [Subtype.range_val, ← Submodule.orthogonal_closure, d.dense_span,
        Submodule.top_orthogonal_eq_bot])
  let e := Equiv.ofInjective d d.orthonormal.linearIndependent.injective
  have hv' (i : w ⊕ u) : d' (e i) = v i := by
    rw [congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)]
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv htotal) i
  let g (i : Set.range d) := (⟪d' i, CFC.abs (isometricSandwich J T) (d' i)⟫_ℂ).re
  have hleft : (g ∘ e) ∘ Sum.inl = fun i => (⟪b i, CFC.abs T (b i)⟫_ℂ).re := by
    funext i
    simp only [Function.comp_def, g, hv', v, Sum.elim_inl, isometricSandwich_abs]
    change (⟪J (b i), J ((CFC.abs T) (J₀.adjoint (J (b i))))⟫_ℂ).re = _
    rw [hJ, J.inner_map_map]
  have hright : (g ∘ e) ∘ Sum.inr = fun _ => 0 := by
    funext i
    simp only [Function.comp_def, g, hv', v, Sum.elim_inr, isometricSandwich_abs]
    change (⟪(c i).val, J (CFC.abs T (J₀.adjoint (c i).val))⟫_ℂ).re = _
    rw [hN, map_zero, map_zero, inner_zero_right, Complex.zero_re]
  have hsumLeft : HasSum ((g ∘ e) ∘ Sum.inl) (traceNorm T hT) := by
    rw [hleft, traceNorm_eq_of_hilbertBasis hT b]
    exact hb.hasSum
  have hsumRight : HasSum ((g ∘ e) ∘ Sum.inr) 0 := by
    rw [hright]
    exact hasSum_zero
  have hsum : HasSum g (traceNorm T hT) :=
    e.hasSum_iff.mp (by simpa only [add_zero] using hsumLeft.sum hsumRight)
  let h : IsTraceClass (isometricSandwich J T) := ⟨Set.range d,d',hsum.summable⟩
  refine ⟨h, ?_⟩
  rw [traceNorm_eq_of_hilbertBasis h d']
  exact hsum.tsum_eq

end
end D5.S3.Quantum.Analysis.TraceClass

end
