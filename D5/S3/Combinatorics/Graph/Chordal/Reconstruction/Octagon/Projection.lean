/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The optimal norm of a left inverse of the regular octagon facet embedding. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Plane

/-! # Projections from the four-facet sup space -/

compile_only_with_mathlib

namespace OctagonReconstruction

open OctagonPlane (mk)

private noncomputable def synthesis : (Fin 4 → ℝ) →ₗ[ℝ] OctagonPlane where
  toFun := synthesize
  map_add' r s := by
    simp [synthesize, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a r := by
    simp only [synthesize, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (1 / 2 : ℝ) a (r i • normal4 i))

private theorem synthesis_bound (r : Fin 4 → ℝ) : ‖synthesis r‖ ≤ lambda * ‖r‖ := by
  by_cases hz : ‖r‖ = 0
  · simp [norm_eq_zero.mp hz]
  have hp : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let s := ‖r‖⁻¹ • r
  have hs (i : Fin 4) : |s i| ≤ 1 := by
    have h := norm_le_pi_norm r i
    rw [Real.norm_eq_abs] at h
    change |‖r‖⁻¹ * r i| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    calc
      _ ≤ ‖r‖⁻¹ * ‖r‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
      _ = 1 := inv_mul_cancel₀ hz
  have hr : ‖r‖ • s = r := by simp [s, smul_smul, mul_inv_cancel₀ hz]
  have hh := norm_synthesize_le hs
  change ‖synthesis s‖ ≤ lambda at hh
  calc
    ‖synthesis r‖ = ‖synthesis (‖r‖ • s)‖ := by rw [hr]
    _ = ‖r‖ * ‖synthesis s‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.le]
    _ ≤ lambda * ‖r‖ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hh hp.le

private noncomputable def projection : (Fin 4 → ℝ) →L[ℝ] OctagonPlane :=
  synthesis.mkContinuous lambda synthesis_bound

private def signs (j i : Fin 4) : ℝ :=
  ![![1, 1, 0, -1], ![1, 1, 1, 0], ![0, 1, 1, 1], ![-1, 0, 1, 1]] j i

private theorem signs_cap (j i : Fin 4) : |signs j i| ≤ 1 := by
  fin_cases j <;> fin_cases i <;> norm_num [signs]

private theorem signs_frame (i : Fin 4) :
    ∑ j, signs j i • normal4 j = (1 + Real.sqrt 2) • normal4 i := by
  have ht : Real.sqrt 2 = 2 * q := by unfold q; ring
  fin_cases i <;> apply OctagonPlane.ext <;>
    norm_num [signs, normal4, normal, Fin.sum_univ_four, ht] <;>
    nlinarith only [q_sq]

private theorem projection_lower (P : (Fin 4 → ℝ) →L[ℝ] OctagonPlane)
    (hP : ∀ v : OctagonPlane, P (fun j => facet j v) = v) : lambda ≤ ‖P‖ := by
  classical
  let p (i : Fin 4) := P (Pi.single i 1)
  have expansion (r : Fin 4 → ℝ) : P r = ∑ i, r i • p i := by
    have hr : (∑ i : Fin 4, r i • Pi.single (M := fun _ : Fin 4 => ℝ) i 1) = r := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      P r = P (∑ i : Fin 4, r i • Pi.single (M := fun _ : Fin 4 => ℝ) i 1) := congrArg P hr.symm
      _ = _ := by simp [p]
  have hx := congrArg OctagonPlane.x (hP (mk 1 0))
  have hy := congrArg OctagonPlane.y (hP (mk 0 1))
  rw [expansion] at hx hy
  have htrace : (∑ i, dot (normal4 i) (p i)) = 2 := by
    simp only [Fin.sum_univ_four, OctagonPlane.x_mk, OctagonPlane.y_mk,
      OctagonPlane.x_add, OctagonPlane.y_add, OctagonPlane.x_smul, OctagonPlane.y_smul,
      facet_apply, dot, mul_zero, mul_one, zero_add, add_zero] at hx hy ⊢
    linarith
  have hrow (j : Fin 4) : dot (normal4 j) (P (signs j)) ≤ ‖P‖ := by
    have hcap : ‖signs j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
      (fun i => by simpa [Real.norm_eq_abs] using signs_cap j i)
    have h := P.le_opNorm (signs j)
    exact (le_abs_self _).trans ((abs_dot_le_norm _ _).trans
      (h.trans (by simpa using mul_le_mul_of_nonneg_left hcap (norm_nonneg P))))
  have heq : (∑ j, dot (normal4 j) (P (signs j))) = 2 * (1 + Real.sqrt 2) := by
    have interchange (i : Fin 4) :
        ∑ j, signs j i * dot (normal4 j) (p i) =
          (1 + Real.sqrt 2) * dot (normal4 i) (p i) := by
      have he := congrArg (fun n => dot n (p i)) (signs_frame i)
      simp [Fin.sum_univ_four, dot] at he ⊢
      convert he using 1 <;> ring
    calc
      _ = ∑ j, ∑ i, signs j i * dot (normal4 j) (p i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [expansion]
        simp [Fin.sum_univ_four]
      _ = ∑ i, ∑ j, signs j i * dot (normal4 j) (p i) := Finset.sum_comm
      _ = ∑ i, (1 + Real.sqrt 2) * dot (normal4 i) (p i) :=
        Finset.sum_congr rfl (fun i _ => interchange i)
      _ = _ := by rw [← Finset.mul_sum, htrace, mul_comm]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrow j)
  rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  unfold lambda
  linarith

/-- The minimum norm among linear left inverses of the isometric four-facet
embedding of the octagon plane into the sup-norm space is (1 + √2)/2. -/
theorem octagon_projection_constant :
    IsLeast {c : ℝ | ∃ P : (Fin 4 → ℝ) →L[ℝ] OctagonPlane,
      (∀ v : OctagonPlane, P (fun j => facet j v) = v) ∧ ‖P‖ = c} lambda := by
  have hP (v : OctagonPlane) : projection (fun j => facet j v) = v := synthesize_facets v
  refine ⟨⟨projection, hP, le_antisymm ?_ (projection_lower projection hP)⟩, ?_⟩
  · exact synthesis.mkContinuous_norm_le lambda_pos.le _
  · rintro _ ⟨P, h, rfl⟩
    exact projection_lower P h

end OctagonReconstruction
