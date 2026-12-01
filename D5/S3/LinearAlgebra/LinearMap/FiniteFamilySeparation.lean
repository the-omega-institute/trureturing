/- GID: D5/S3/LinearAlgebra/LinearMap/FiniteFamilySeparation
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/LinearMap/FiniteFamilySeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common orthonormal pair distinguishes a finite orthogonal family precisely up to operator sign. -/

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.NormNum

noncomputable section
open scoped InnerProductSpace
open Submodule Module
namespace D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]

private theorem avoid {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V] [Finite κ]
    (P : κ → Submodule ℝ V) (h : ∀ k, P k ≠ ⊤) : ∃ x : V, x ≠ 0 ∧ ∀ k, x ∉ P k := by
  let Q : Option κ → Submodule ℝ V := fun k => k.elim ⊥ P
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Q (by
    rintro (_ | k)
    · exact bot_ne_top
    · exact h k)
  exact ⟨x, fun he => hx none (he ▸ (Q none).zero_mem), fun k => hx (some k)⟩

/-- One shared pair of orthogonal unit inputs distinguishes equality of all indices by the
absolute cross-output inner product exactly when no two distinct isometries agree up to sign. -/
theorem orthonormal_separation_iff (A : ι → E ≃ₗᵢ[ℝ] E) (hdim : 2 ≤ Module.rank ℝ E) :
    (∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧
      ∀ i j, |⟪A i u, A j v⟫_ℝ| = 0 ↔ i = j) ↔
    ∀ i j, i ≠ j → (∃ x, A i x ≠ A j x) ∧ (∃ x, A i x ≠ -(A j x)) := by
  classical
  constructor
  · rintro ⟨u,v,_,_,huv,sep⟩ i j hij
    constructor
    · refine ⟨u, fun e => hij ((sep i j).mp ?_)⟩
      rw [e, LinearIsometryEquiv.inner_map_map, huv, abs_zero]
    · refine ⟨u, fun e => hij ((sep i j).mp ?_)⟩
      rw [e, inner_neg_left, LinearIsometryEquiv.inner_map_map, huv, neg_zero, abs_zero]
  intro h
  let : Nontrivial E := (Module.rank_pos_iff_of_free (R := ℝ)).mp (lt_of_lt_of_le (by norm_num) hdim)
  let Pair := {p : ι × ι // p.1 ≠ p.2}
  let P : Pair × Bool → Submodule ℝ E := fun ⟨p,b⟩ =>
    (A p.1.1).toLinearEquiv.toLinearMap.eqLocus
      (if b then -(A p.1.2).toLinearEquiv.toLinearMap else (A p.1.2).toLinearEquiv.toLinearMap)
  obtain ⟨u, hu, outside⟩ := avoid P (by
    rintro ⟨p,b⟩ hp
    cases b
    · obtain ⟨x,hx⟩ := (h _ _ p.2).1
      exact hx (show x ∈ P (p,false) from hp.symm ▸ Submodule.mem_top)
    · obtain ⟨x,hx⟩ := (h _ _ p.2).2
      exact hx (show x ∈ P (p,true) from hp.symm ▸ Submodule.mem_top))
  let U := ℝ ∙ u
  let W := Uᗮ
  have hW : W ≠ ⊥ := by
    intro hWzero
    have hUtop : U = ⊤ := by
      rw [← U.orthogonal_orthogonal]
      change Wᗮ = ⊤
      simp [hWzero]
    have hUrank : Module.rank ℝ U = 1 := by
      rw [← finrank_eq_rank, finrank_span_singleton hu]
      norm_num
    rw [hUtop, rank_top] at hUrank
    rw [hUrank] at hdim
    norm_num at hdim
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  let q (p : Pair) := (A p.1.2).symm (A p.1.1 u)
  have transverse (p : Pair) : q p ∉ U := by
    rintro hp
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hp
    have hn : |r| * ‖u‖ = ‖u‖ := by simpa [q,norm_smul,Real.norm_eq_abs] using congrArg norm hr
    have habs : |r| = 1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hu)
      simpa using hn
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with hpos | hneg
    · subst r
      apply outside (p,false)
      change A p.1.1 u = A p.1.2 u
      have he := congrArg (A p.1.2) hr
      simpa [q] using he.symm
    · subst r
      apply outside (p,true)
      change A p.1.1 u = -(A p.1.2 u)
      have he := congrArg (A p.1.2) hr
      simpa [q] using he.symm
  let H (p : Pair) : Submodule ℝ W := ((ℝ ∙ q p)ᗮ).comap W.subtype
  obtain ⟨v,hv,good⟩ := avoid H (by
    intro p hp
    apply transverse p
    rw [← U.orthogonal_orthogonal]
    intro w hw
    have hm : (⟨w,hw⟩ : W) ∈ H p := hp.symm ▸ Submodule.mem_top
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hm)
  have hv' : (v : E) ≠ 0 := fun he => hv (Subtype.ext he)
  have huv : ⟪u,(v:E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  refine ⟨NormedSpace.normalize u, NormedSpace.normalize (v : E),
    NormedSpace.norm_normalize hu, NormedSpace.norm_normalize hv', ?_, ?_⟩
  · simp [NormedSpace.normalize, huv, real_inner_smul_left, real_inner_smul_right]
  intro i j
  have reduce : ⟪A i (NormedSpace.normalize u), A j (NormedSpace.normalize (v:E))⟫_ℝ = 0 ↔
      ⟪A i u,A j (v:E)⟫_ℝ = 0 := by
    simp [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hu, hv']
  rw [abs_eq_zero, reduce]
  constructor
  · intro hz
    by_contra hij
    let p : Pair := ⟨(i,j),hij⟩
    apply good p
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪(A j).symm (A i u),(v:E)⟫_ℝ = 0
    rw [← (A j).inner_map_map ((A j).symm (A i u)) (v:E), (A j).apply_symm_apply]
    exact hz
  · rintro rfl
    simpa using huv

end D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation
