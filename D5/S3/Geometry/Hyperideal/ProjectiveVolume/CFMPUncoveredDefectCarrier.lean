/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUncoveredDefectCarrier
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUncoveredDefectCarrier
   mirror-E: none(waiver:actual-uncovered-defect-rank-certificate)
   anchors: []
   utility: none
   digest: Literal four-tetrahedron quotient, full and partial ordinary determinant and uncovered defect surjectivity certificates. -/

import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators
open scoped Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUncoveredDefectCarrier

open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling

abbrev Cell := Fin 4
abbrev Owner := Fin 9

def mate : Cell → Fin 4 → Cell := ![![2,3,2,2],![3,2,3,3],![0,1,0,0],![1,0,1,1]]

def pairing : Pairing Cell where
  p := fun o => (mate o.1 o.2,o.2)
  involutive := by
    rintro ⟨t,f⟩
    fin_cases t <;> fin_cases f <;> rfl
  fixedPointFree := by
    rintro ⟨t,f⟩ h
    fin_cases t <;> fin_cases f <;> contradiction
  sigma := fun _ => Equiv.refl _
  compatible := by intros; rfl

def labels : Cell → Fin 6 → Owner :=
  ![![0,1,2,3,4,5],![6,1,2,3,7,8],![0,1,2,3,4,5],![6,1,2,3,7,8]]

private def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2

def representative : Owner → Occurrence Cell :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,4),(1,5)]

private theorem label_mate_finite : ∀ t : Cell, ∀ f : Fin 4, ∀ r : Fin 3,
    slotLabel (edge ((t,f),r)) = slotLabel (edge (J pairing ((t,f),r))) := by decide

private theorem label_rel {o z : Occurrence Cell}
    (h : Relation.EqvGen (edgeRel pairing) o z) : slotLabel o = slotLabel z := by
  induction h with
  | rel _ _ h =>
    obtain ⟨i,hi,hj⟩ := h
    rw [←hi,←hj]
    rcases i with ⟨⟨t,f⟩,r⟩
    exact label_mate_finite t f r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def ownerIndex : GlobalEdge pairing → Owner :=
  Quotient.lift slotLabel (fun _ _ h => label_rel h)

private def hopFace : Cell → Fin 6 → Fin 4 :=
  ![![2,1,1,0,0,0],![2,1,1,0,0,0],![2,3,2,0,0,0],![2,1,1,1,0,0]]

private def hopSlot : Cell → Fin 6 → Fin 3 :=
  ![![2,2,1,0,1,2],![2,2,1,0,1,2],![2,1,1,0,1,2],![2,2,1,0,1,2]]

private def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)

private theorem hop_edge_finite : ∀ t : Cell, ∀ j : Fin 6, edge (hop (t,j)) = (t,j) := by decide

private def next (o : Occurrence Cell) : Occurrence Cell :=
  if o = representative (slotLabel o) then o else edge (J pairing (hop o))

private theorem next_preserves_owner (o : Occurrence Cell) : P pairing o = P pairing (next o) := by
  unfold next
  split
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨hop o,?_,rfl⟩
    rcases o with ⟨t,j⟩
    exact hop_edge_finite t j

private theorem twice_rep : ∀ t : Cell, ∀ j : Fin 6,
    next (next (t,j)) = representative (slotLabel (t,j)) := by decide

private theorem slotLabel_rep : ∀ e : Owner, slotLabel (representative e) = e := by decide

/-- Exact quotient-owner equivalence for the four actual paired tetrahedra. -/
def actualOwnerEquiv : GlobalEdge pairing ≃ Owner where
  toFun := ownerIndex
  invFun := fun e => P pairing (representative e)
  left_inv := by
    intro e
    refine Quotient.inductionOn e ?_
    rintro ⟨t,j⟩
    change P pairing (representative (slotLabel (t,j))) = P pairing (t,j)
    rw [← twice_rep]
    exact ((next_preserves_owner (t,j)).trans (next_preserves_owner (next (t,j)))).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (t : Cell) (j : Fin 6) :
    actualOwnerEquiv (P pairing (t,j)) = labels t j := rfl

private theorem same_owner_iff (o z : Occurrence Cell) :
    P pairing o = P pairing z ↔ slotLabel o = slotLabel z := by
  constructor
  · intro h; exact congrArg actualOwnerEquiv h
  · intro h; exact actualOwnerEquiv.injective h

/-- All-flat and partially ordinary cosh assignments to the same actual owners. -/
def fullCosh : Owner → ℝ := ![2,2,2,17,2,2,2,2,2]
def partialCosh : Owner → ℝ := ![2,2,2,17,2,2,3/2,2,2]

def actualCosh (x : Owner → ℝ) (e : GlobalEdge pairing) : ℝ :=
  x (actualOwnerEquiv e)

def localCosh (x : Owner → ℝ) (t : Cell) (j : Fin 6) : ℝ :=
  actualCosh x (P pairing (t,j))

def defect (x : Owner → ℝ) (t : Cell) : ℝ := deltaVec (localCosh x t)

theorem full_defect_zero (t : Cell) : defect fullCosh t = 0 := by
  fin_cases t <;>
    norm_num [defect,deltaVec,gramDelta,localCosh,actualCosh,ownerIndex_occurrence,
      fullCosh,labels,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove]

theorem partial_defect_table (t : Cell) :
    defect partialCosh t = (![0,360,0,360] : Cell → ℝ) t := by
  fin_cases t <;>
    norm_num [defect,deltaVec,gramDelta,localCosh,actualCosh,ownerIndex_occurrence,
      partialCosh,labels,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove]

private theorem partial_positive (t : Cell) : 0 < defect partialCosh t ↔ t=1 ∨ t=3 := by
  rw [partial_defect_table]
  fin_cases t <;> norm_num

/-- Exactly the six ordinarily covered owners in the partial witness. -/
theorem partial_ordinary_coverage (e : Owner) :
    (∃ t : Cell, ∃ j : Fin 6, 0 < defect partialCosh t ∧
      actualOwnerEquiv (P pairing (t,j)) = e) ↔
      e ∈ ({1,2,3,6,7,8} : Finset Owner) := by
  simp_rw [partial_positive,ownerIndex_occurrence]
  fin_cases e <;> decide

/-- Compressed exact rescaled true-length normal, retaining all occurrences. -/
def normalOnLabels (x : Owner → ℝ) (t : Cell) (e : Owner) : ℝ :=
  ownerNormal labels x t e

theorem actual_normal_transport (x : Owner → ℝ) (t : Cell) (e : Owner) :
    actualOwnerNormal pairing (actualCosh x) t (P pairing (representative e)) =
      normalOnLabels x t e := by
  unfold actualOwnerNormal normalOnLabels ownerNormal actualCosh
  have he := slotLabel_rep e
  change labels (representative e).1 (representative e).2 = e at he
  simp only [ownerIndex_occurrence,same_owner_iff,slotLabel,he]

private theorem full_normal0 (e : Owner) : normalOnLabels fullCosh 0 e =
    (![-864,216,216,-54,216,216,0,0,0] : Owner → ℝ) e := by
  fin_cases e <;> norm_num [normalOnLabels,ownerNormal,oppNum,oppSlot,slotFrame,
    fullCosh,labels,N,Fin.sum_univ_succ]

private theorem full_normal1 (e : Owner) : normalOnLabels fullCosh 1 e =
    (![0,216,216,-54,0,0,-864,216,216] : Owner → ℝ) e := by
  fin_cases e <;> norm_num [normalOnLabels,ownerNormal,oppNum,oppSlot,slotFrame,
    fullCosh,labels,N,Fin.sum_univ_succ]

private theorem partial_normal0 (e : Owner) : normalOnLabels partialCosh 0 e =
    (![-864,216,216,-54,216,216,0,0,0] : Owner → ℝ) e := by
  fin_cases e <;> norm_num [normalOnLabels,ownerNormal,oppNum,oppSlot,slotFrame,
    partialCosh,labels,N,Fin.sum_univ_succ]

/-- Independently realize both actual distinct boundary-row scores in
the all-flat witness. All owner directions are uncovered there. -/
theorem full_defect_scores_surjective (u v : ℝ) :
    ∃ w : Owner → ℝ, rowScore (normalOnLabels fullCosh) w 0 = u ∧
      rowScore (normalOnLabels fullCosh) w 1 = v := by
  refine ⟨fun e => if e=0 then -u/864 else if e=6 then -v/864 else 0, ?_, ?_⟩
  · norm_num [rowScore,full_normal0,Fin.sum_univ_succ]
    ring
  · norm_num [rowScore,full_normal1,Fin.sum_univ_succ]
    ring

/-- The remaining active actual defect can be independently tuned while
all six ordinarily covered owner coordinates remain fixed. -/
theorem partial_defect_score_surjective (u : ℝ) :
    ∃ w : Owner → ℝ, fixedOutside ({0,4,5} : Finset Owner) w ∧
      rowScore (normalOnLabels partialCosh) w 0 = u := by
  refine ⟨fun e => if e=0 then -u/864 else 0, ?_, ?_⟩
  · intro e he
    have hne : e ≠ 0 := fun h => he (by simp [h])
    simp [hne]
  · norm_num [rowScore,partial_normal0,Fin.sum_univ_succ]
    ring

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUncoveredDefectCarrier
