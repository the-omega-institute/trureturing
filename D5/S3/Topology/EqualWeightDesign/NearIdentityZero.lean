/- GID: D5/S3/Topology/EqualWeightDesign/NearIdentityZero
   generality: G
   mirror-B: D5/B/S3/Topology/EqualWeightDesign/NearIdentityZero
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict boundary closeness to the identity forces a zero. -/

import D5.S3.Topology.SphereBrouwerObstruction
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false

open Metric NormedSpace
open scoped Topology unitInterval

namespace D5.S3.Topology.EqualWeightDesign

variable {E : Type*} [NormedAddCommGroup E]

/-- Strict closeness to the identity on the boundary forces a zero in the ball. -/
theorem exists_zero_of_boundary_close [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r)
    (f : C(closedBall (0 : E) r, E))
    (hf : ∀ x : closedBall (0 : E) r, ‖(x : E)‖ = r → ‖f x - (x : E)‖ < r) :
    ∃ x, f x = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨⟨0, mem_closedBall_self hr.le⟩, Subsingleton.elim _ _⟩
  classical
  by_contra! hzero
  let S := sphere (0 : E) 1
  let B := closedBall (0 : E) r
  have hb (x : S) : ‖r • (x : E)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp x.property, mul_one]
  have hbmem (x : S) : r • (x : E) ∈ B :=
    mem_closedBall_zero_iff.mpr (hb x).le
  let b : C(S, B) :=
    ⟨fun x => ⟨r • (x : E), hbmem x⟩,
      (continuous_const.smul continuous_subtype_val).subtype_mk hbmem⟩
  let g : C(B, S) := TauCeti.normalizeToSphere f f.continuous hzero
  let v : I × S → E := fun p =>
    (b p.2 : E) + (p.1 : ℝ) • (f (b p.2) - (b p.2 : E))
  have hv : Continuous v := by
    have hbcont : Continuous fun p : I × S => (b p.2 : E) :=
      continuous_subtype_val.comp (b.continuous.comp continuous_snd)
    have hfcont : Continuous fun p : I × S => f (b p.2) :=
      f.continuous.comp (b.continuous.comp continuous_snd)
    exact hbcont.add ((continuous_subtype_val.comp continuous_fst).smul (hfcont.sub hbcont))
  have hv0 (p : I × S) : v p ≠ 0 := by
    have hb₂ : ‖(b p.2 : E)‖ = r := hb p.2
    intro h
    have he : (p.1 : ℝ) • (f (b p.2) - (b p.2 : E)) = -(b p.2 : E) :=
      eq_neg_of_add_eq_zero_right h
    have ht : ‖(p.1 : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact p.1.property.2
    have hs : ‖(p.1 : ℝ) • (f (b p.2) - (b p.2 : E))‖ < r := by
      calc
        _ = ‖(p.1 : ℝ)‖ * ‖f (b p.2) - (b p.2 : E)‖ := norm_smul _ _
        _ ≤ 1 * ‖f (b p.2) - (b p.2 : E)‖ :=
          mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        _ < r := by simpa only [one_mul] using hf (b p.2) hb₂
    simp only [he, norm_neg, hb₂, lt_self_iff_false] at hs
  have H : (ContinuousMap.id S).Homotopic (g.comp b) := by
    refine ⟨{ toContinuousMap := TauCeti.normalizeToSphere v hv hv0
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      change normalize (v (0, x)) = (x : E)
      rw [show v (0, x) = (b x : E) by simp [v]]
      change normalize (r • (x : E)) = (x : E)
      rw [normalize_smul_of_pos hr, NormedSpace.normalize, mem_sphere_zero_iff_norm.mp x.property,
        inv_one, one_smul]
    · intro x
      apply Subtype.ext
      change normalize (v (1, x)) = normalize (f (b x))
      simp [v]
  let : ContractibleSpace B := contractibleSpace_closedBall hr.le
  obtain ⟨p, hp⟩ := ((id_nullhomotopic B).comp_left b).comp_right g
  have hS : ContractibleSpace S :=
    (contractible_iff_id_nullhomotopic S).2 ⟨p, H.trans (by simpa using hp)⟩
  let e := (stdOrthonormalBasis ℝ E).repr
  let T := sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
  have hmap (x : S) : e (x : E) ∈ T := by
    rw [mem_sphere_zero_iff_norm, e.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property
  have hinv (x : T) : e.symm x.val ∈ S := by
    rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property
  let h : S ≃ₜ T :=
    { toFun := fun x => ⟨e (x : E), hmap x⟩
      invFun := fun x => ⟨e.symm x.val, hinv x⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hmap
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
  exact D5.S3.Topology.SphereBrouwerObstruction.not_contractible_unit_sphere _
    Module.finrank_pos (h.contractibleSpace_iff.mp hS)

end D5.S3.Topology.EqualWeightDesign
