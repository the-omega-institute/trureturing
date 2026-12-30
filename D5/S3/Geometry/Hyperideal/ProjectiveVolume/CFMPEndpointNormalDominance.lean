/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPEndpointNormalDominance
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPEndpointNormalDominance
   mirror-E: none(waiver:endpoint-normal-dominance)
   anchors: []
   utility: none
   digest: Exact actual determinant-normal endpoint identity and strict selected normal maximum comparison. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPEndpointNormalDominance
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

/-- Exact off-diagonal cofactor row identity for the endpoint of the literal
opposite target slot 3 incident to transverse slots 1 and 5. -/
theorem endpoint_left_normal_identity (x : Fin 6→ℝ) :
    -x 3*oppNum x 3-x 1*oppNum x 1-x 5*oppNum x 5 =
      D2 (x 0) (x 2) (x 4)-deltaVec x := by
  simp [deltaVec,gramDelta,gram,oppNum,oppSlot,slotFrame,Function.comp_def,
    D2,N,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove]
  ring

/-- The companion identity for the other endpoint, transverse slots 2 and 4. -/
theorem endpoint_right_normal_identity (x : Fin 6→ℝ) :
    -x 3*oppNum x 3-x 2*oppNum x 2-x 4*oppNum x 4 =
      D1 (x 0) (x 1) (x 5)-deltaVec x := by
  simp [deltaVec,gramDelta,gram,oppNum,oppSlot,slotFrame,Function.comp_def,
    D1,N,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove]
  ring

/-- On a positive determinant boundary packet, both same-endpoint sums are
strictly dominated by the normalized selected opposite coefficient. -/
theorem endpoint_boundary_normal_dominance (x : Fin 6→ℝ)
    (hpos : ∀ j, 1<x j) (hdelta : deltaVec x=0) :
    x 1*oppNum x 1+x 5*oppNum x 5 < -x 3*oppNum x 3 ∧
    x 2*oppNum x 2+x 4*oppNum x 4 < -x 3*oppNum x 3 := by
  obtain ⟨⟨h1,h2⟩,_,_⟩ := original_cosine_interface (x 0) (x 1) (x 2)
    (x 3) (x 4) (x 5) (hpos _) (hpos _) (hpos _) (hpos _) (hpos _) (hpos _)
  have hL := endpoint_left_normal_identity x
  have hR := endpoint_right_normal_identity x
  rw [hdelta,sub_zero] at hL hR
  constructor <;> linarith

private theorem frame_preserves_oppNum (x : Fin 6→ℝ) (j k : Fin 6) :
    oppNum (x ∘ slotFrame j) k = oppNum x (slotFrame j k) := by
  fin_cases j <;> fin_cases k <;>
    simp [oppNum,oppSlot,slotFrame,Function.comp_def,N] <;> ring

/-- The selected kernel row cannot attain a positive normalized maximum if its
opposite direction is nonnegative and positive transverse directions are
confined to the first endpoint. This permits nonzero directions elsewhere. -/
theorem endpoint_left_no_positive_maximum (x v : Fin 6→ℝ) (M : ℝ)
    (hpos : ∀ j, 1<x j) (hdelta : deltaVec x=0)
    (hsel : oppNum x 0<0 ∧ oppNum x 3<0)
    (htrans : ∀ j, j≠0 → j≠3 → 0≤oppNum x j)
    (hrow : ∑ j : Fin 6, oppNum x j*v j =0)
    (hM : 0<M) (hmax : ∀ j, v j≤M*x j) (hv0 : 0≤v 0)
    (hv2 : v 2≤0) (hv4 : v 4≤0) :
    v 3 < M*x 3 := by
  have hdom := (endpoint_boundary_normal_dominance x hpos hdelta).1
  have h01 := mul_nonpos_of_nonpos_of_nonneg hsel.1.le hv0
  have h2 := mul_nonpos_of_nonneg_of_nonpos (htrans 2 (by decide) (by decide)) hv2
  have h4 := mul_nonpos_of_nonneg_of_nonpos (htrans 4 (by decide) (by decide)) hv4
  have hb1 := mul_le_mul_of_nonneg_left (hmax 1) (htrans 1 (by decide) (by decide))
  have hb5 := mul_le_mul_of_nonneg_left (hmax 5) (htrans 5 (by decide) (by decide))
  have hd := mul_lt_mul_of_pos_right hdom hM
  simp [Fin.sum_univ_succ] at hrow
  by_contra! h
  have hb3 := mul_le_mul_of_nonpos_left h hsel.2.le
  nlinarith

/-- Same actual signed maximum comparison at the other endpoint. -/
theorem endpoint_right_no_positive_maximum (x v : Fin 6→ℝ) (M : ℝ)
    (hpos : ∀ j, 1<x j) (hdelta : deltaVec x=0)
    (hsel : oppNum x 0<0 ∧ oppNum x 3<0)
    (htrans : ∀ j, j≠0 → j≠3 → 0≤oppNum x j)
    (hrow : ∑ j : Fin 6, oppNum x j*v j =0)
    (hM : 0<M) (hmax : ∀ j, v j≤M*x j) (hv0 : 0≤v 0)
    (hv1 : v 1≤0) (hv5 : v 5≤0) :
    v 3 < M*x 3 := by
  have hdom := (endpoint_boundary_normal_dominance x hpos hdelta).2
  have h01 := mul_nonpos_of_nonpos_of_nonneg hsel.1.le hv0
  have h1 := mul_nonpos_of_nonneg_of_nonpos (htrans 1 (by decide) (by decide)) hv1
  have h5 := mul_nonpos_of_nonneg_of_nonpos (htrans 5 (by decide) (by decide)) hv5
  have hb2 := mul_le_mul_of_nonneg_left (hmax 2) (htrans 2 (by decide) (by decide))
  have hb4 := mul_le_mul_of_nonneg_left (hmax 4) (htrans 4 (by decide) (by decide))
  have hd := mul_lt_mul_of_pos_right hdom hM
  simp [Fin.sum_univ_succ] at hrow
  by_contra! h
  have hb3 := mul_le_mul_of_nonpos_left h hsel.2.le
  nlinarith

/-- Actual row score pulls back to any literal slot frame, preserving repeated
global owners exactly rather than summing over distinct owner labels. -/
theorem actual_normal_score_frame {T : Type*} (q : Pairing T) [Fintype (GlobalEdge q)]
    (x v : GlobalEdge q→ℝ) (t : T) (j : Fin 6) :
    rowScore (actualOwnerNormal q x) v t =
      ∑ k : Fin 6, 2*oppNum (ownerFrame q x t j) k*ownerFrame q v t j k := by
  rw [actualOwnerNormal_score]
  unfold ownerFrame
  change (∑ k : Fin 6, 2*oppNum (fun l=>x (P q (t,l))) k*v (P q (t,k))) =
    ∑ k : Fin 6, 2*oppNum ((fun l=>x (P q (t,l))) ∘ slotFrame (oppSlot j)) k*
      v (P q (t,slotFrame (oppSlot j) k))
  simp only [frame_preserves_oppNum]
  fin_cases j <;> simp [slotFrame,oppSlot,Fin.sum_univ_succ] <;> ring

/-- Actual selected frame signed row comparison, using genuine shared-owner
normal score, not an independent scalar row. -/
theorem actual_selected_frame_no_positive_maximum {T : Type*} (q : Pairing T)
    [Fintype (GlobalEdge q)] (x v : GlobalEdge q→ℝ) (t : T) (j : Fin 6) (M : ℝ)
    (hpos : ∀ e, 1<x e) (hdelta : deltaVec (fun k=>x (P q (t,k)))=0)
    (hscore : rowScore (actualOwnerNormal q x) v t=0)
    (hM : 0<M) (hmax : ∀ e, v e≤M*x e)
    (hframe : let y:=ownerFrame q x t j
      let w:=ownerFrame q v t j
      (oppNum y 0<0 ∧ oppNum y 3<0) ∧
        (∀ k, k≠0 → k≠3 → 0≤oppNum y k) ∧
        0≤w 0 ∧ ((w 2≤0 ∧ w 4≤0) ∨ (w 1≤0 ∧ w 5≤0))) :
    v (P q (t,j)) < M*x (P q (t,j)) := by
  let y := ownerFrame q x t j
  let w := ownerFrame q v t j
  have hy : deltaVec y=0 := by
    change deltaVec ((fun k=>x (P q (t,k))) ∘ slotFrame (oppSlot j))=0
    rw [deltaVec_slotFrame,hdelta]
  rw [actual_normal_score_frame] at hscore
  change (∑ k : Fin 6, 2*oppNum y k*w k)=0 at hscore
  have hs : (∑ k : Fin 6, oppNum y k*w k)=0 := by
    simp [Fin.sum_univ_succ] at hscore ⊢
    linarith
  obtain ⟨hsel,htrans,hv0,hcases⟩ := hframe
  have h := hcases.elim
    (fun z => endpoint_left_no_positive_maximum y w M (fun k=>hpos _) hy hsel htrans hs
      hM (fun k=>hmax _) hv0 z.1 z.2)
    (fun z => endpoint_right_no_positive_maximum y w M (fun k=>hpos _) hy hsel htrans hs
      hM (fun k=>hmax _) hv0 z.1 z.2)
  have hj : slotFrame (oppSlot j) 3=j := by fin_cases j <;> decide
  simpa [y,w,ownerFrame,hj] using h

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPEndpointNormalDominance
