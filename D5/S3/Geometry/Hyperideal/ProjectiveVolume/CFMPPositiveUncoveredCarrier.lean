/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPositiveUncoveredCarrier
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPositiveUncoveredCarrier
   mirror-E: none(waiver:actual-positive-uncovered-defect-certificate)
   anchors: []
   utility: none
   digest: Actual twenty-four tetrahedron paired quotient with positive packet targets, partially ordinary Gram and independent uncovered defect scores. -/

import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
noncomputable section
open scoped BigOperators
open scoped Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPPositiveUncoveredCarrier

open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling

abbrev Cell := Fin 24
abbrev Owner := Fin 21
abbrev Group := Fin 11

def mateCell : Cell → Fin 4 → Cell := ![![2,2,14,10],![3,3,15,11],![8,5,0,0],![9,4,1,1],![6,6,22,3],![7,7,23,2],![16,8,4,4],![17,9,5,5],![10,10,2,6],![11,11,3,7],![12,0,8,8],![13,1,9,9],![14,14,22,10],![15,15,23,11],![16,0,12,12],![17,1,13,13],![18,18,6,14],![19,19,7,15],![20,20,16,16],![21,21,17,17],![22,22,18,18],![23,23,19,19],![4,12,20,20],![5,13,21,21]]
def mateFace : Cell → Fin 4 → Fin 4 := ![![2,3,1,1],![2,3,1,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![3,3,0,1],![3,3,0,1],![2,3,1,0],![2,3,1,0],![3,2,0,1],![3,2,0,1],![2,3,0,0],![2,3,0,0],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,3,0,1],![2,2,0,1],![2,2,0,1]]
def slotMap : Cell → Fin 4 → Fin 3 → Fin 3 := ![![![2,0,1],![2,0,1],![1,0,2],![2,0,1]],![![2,0,1],![2,0,1],![1,0,2],![2,0,1]],![![1,2,0],![1,2,0],![1,2,0],![1,2,0]],![![1,2,0],![1,2,0],![1,2,0],![1,2,0]],![![2,0,1],![2,0,1],![2,0,1],![2,0,1]],![![2,0,1],![2,0,1],![2,0,1],![2,0,1]],![![1,2,0],![1,2,0],![1,2,0],![1,2,0]],![![1,2,0],![1,2,0],![1,2,0],![1,2,0]],![![2,0,1],![2,0,1],![2,0,1],![2,0,1]],![![2,0,1],![2,0,1],![2,0,1],![2,0,1]],![![0,2,1],![1,2,0],![1,2,0],![1,2,0]],![![0,2,1],![1,2,0],![1,2,0],![1,2,0]],![![2,0,1],![2,0,1],![1,0,2],![0,2,1]],![![2,0,1],![2,0,1],![1,0,2],![0,2,1]],![![0,2,1],![1,0,2],![1,2,0],![1,2,0]],![![0,2,1],![1,0,2],![1,2,0],![1,2,0]],![![2,0,1],![2,0,1],![2,0,1],![0,2,1]],![![2,0,1],![2,0,1],![2,0,1],![0,2,1]],![![1,2,0],![0,1,2],![1,2,0],![1,2,0]],![![1,2,0],![0,1,2],![1,2,0],![1,2,0]],![![2,0,1],![2,0,1],![2,0,1],![0,1,2]],![![2,0,1],![2,0,1],![2,0,1],![0,1,2]],![![1,2,0],![1,0,2],![1,2,0],![1,2,0]],![![1,2,0],![1,0,2],![1,2,0],![1,2,0]]]

private theorem pairing_involutive : ∀ t : Cell, ∀ f : Fin 4,
    (mateCell (mateCell t f) (mateFace t f),mateFace (mateCell t f) (mateFace t f))=(t,f) := by decide
private theorem mate_neq : ∀ t : Cell, ∀ f : Fin 4, mateCell t f ≠ t := by decide
private theorem slot_inverse : ∀ t : Cell, ∀ f : Fin 4, ∀ r : Fin 3,
    slotMap (mateCell t f) (mateFace t f) (slotMap t f r)=r := by decide

def pairing : Pairing Cell where
  p := fun o => (mateCell o.1 o.2,mateFace o.1 o.2)
  involutive := by rintro ⟨t,f⟩; exact pairing_involutive t f
  fixedPointFree := by rintro ⟨t,f⟩ h; exact mate_neq t f (congrArg Prod.fst h)
  sigma := fun o => {
    toFun := slotMap o.1 o.2
    invFun := slotMap (mateCell o.1 o.2) (mateFace o.1 o.2)
    left_inv := slot_inverse o.1 o.2
    right_inv := by
      intro r
      have h := slot_inverse (mateCell o.1 o.2) (mateFace o.1 o.2) r
      have he := pairing_involutive o.1 o.2
      have hcell := congrArg Prod.fst he
      have hface := congrArg Prod.snd he
      change mateCell (mateCell o.1 o.2) (mateFace o.1 o.2)=o.1 at hcell
      change mateFace (mateCell o.1 o.2) (mateFace o.1 o.2)=o.2 at hface
      rw [hcell,hface] at h
      exact h }
  compatible := by rintro ⟨t,f⟩ r; exact slot_inverse t f r

def labels : Cell → Fin 6 → Owner := ![![0,1,2,3,1,4],![0,1,5,6,1,4],![3,1,4,0,1,2],![6,1,4,0,1,5],![4,0,7,8,9,1],![4,0,10,11,12,1],![8,0,1,4,9,7],![11,0,1,4,12,10],![1,4,0,13,2,0],![1,4,0,14,5,0],![13,4,0,1,2,0],![14,4,0,1,5,0],![2,0,7,15,9,1],![5,0,10,16,12,1],![15,0,1,2,9,7],![16,0,1,5,12,10],![9,7,4,17,7,2],![12,10,4,18,10,5],![17,7,2,9,7,4],![18,10,5,12,10,4],![7,2,9,19,4,9],![10,5,12,20,4,12],![19,2,9,7,4,9],![20,5,12,10,4,12]]
private def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner → Occurrence Cell := ![(0,0),(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(4,2),(4,3),(4,4),(5,2),(5,3),(5,4),(8,3),(9,3),(12,3),(13,3),(16,3),(17,3),(20,3),(21,3)]

private theorem label_mate_finite : ∀ t : Cell, ∀ f : Fin 4, ∀ r : Fin 3,
    slotLabel (edge ((t,f),r))=slotLabel (edge (J pairing ((t,f),r))) := by decide

private theorem label_rel {o z : Occurrence Cell}
    (h : Relation.EqvGen (edgeRel pairing) o z) : slotLabel o=slotLabel z := by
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

private def hopFace : Cell → Fin 6 → Fin 4 := ![![2,1,1,0,2,0],![2,1,1,0,0,0],![2,3,2,0,2,3],![2,1,1,1,0,3],![2,1,1,0,0,0],![3,3,1,0,0,3],![2,1,1,1,2,3],![2,3,2,0,2,3],![2,1,1,0,2,0],![3,3,2,0,2,3],![2,1,1,1,2,0],![2,3,2,0,2,3],![3,1,2,0,0,3],![3,3,2,0,0,0],![2,1,2,1,0,3],![2,3,1,1,0,3],![2,3,2,0,2,3],![2,3,1,0,2,3],![2,1,2,0,2,3],![2,1,2,0,2,0],![2,3,1,0,2,3],![2,3,1,0,0,3],![2,1,1,0,2,0],![2,1,1,0,0,0]]
private def hopSlot : Cell → Fin 6 → Fin 3 := ![![2,2,1,0,0,2],![2,2,1,0,1,2],![2,1,1,0,0,0],![2,2,1,0,1,0],![2,2,1,0,1,2],![2,1,1,0,1,0],![2,2,1,0,0,0],![2,1,1,0,0,0],![2,2,1,0,0,2],![2,1,1,0,0,0],![2,2,1,0,0,2],![2,1,1,0,0,0],![2,2,1,0,1,0],![2,1,1,0,1,2],![2,2,1,0,1,0],![2,1,1,0,1,0],![2,1,1,0,0,0],![2,1,1,0,0,0],![2,2,1,0,0,0],![2,2,1,0,0,2],![2,1,1,0,0,0],![2,1,1,0,1,0],![2,2,1,0,0,2],![2,2,1,0,1,2]]
private def distanceTable : Cell → Fin 6 → ℕ := ![![0,0,0,0,4,0],![10,10,0,0,6,10],![1,1,1,5,5,1],![1,9,9,5,5,1],![8,4,0,0,0,8],![2,6,0,0,0,2],![1,3,7,3,1,1],![1,7,3,7,1,1],![6,2,4,0,2,2],![4,8,6,0,2,8],![1,1,1,1,3,3],![1,9,9,9,3,7],![4,2,2,0,4,2],![4,8,2,0,4,8],![1,1,3,1,3,3],![1,9,7,1,3,3],![2,4,4,0,2,2],![2,4,6,0,2,2],![1,5,3,3,3,5],![1,5,3,3,3,5],![4,4,2,0,6,4],![4,4,2,0,4,4],![1,5,5,1,7,1],![1,5,5,1,3,1]]
private def distance (o : Occurrence Cell) : ℕ := distanceTable o.1 o.2

private def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)
private theorem hop_edge_finite : ∀ t : Cell, ∀ j : Fin 6, edge (hop (t,j))=(t,j) := by decide
private def next (o : Occurrence Cell) : Occurrence Cell :=
  if o=representative (slotLabel o) then o else edge (J pairing (hop o))

private theorem next_preserves_owner (o : Occurrence Cell) : P pairing o=P pairing (next o) := by
  unfold next
  split
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨hop o,?_,rfl⟩
    rcases o with ⟨t,j⟩
    exact hop_edge_finite t j

private theorem distance_decreases_finite : ∀ t : Cell, ∀ j : Fin 6,
    distance (next (t,j))=distance (t,j)-1 := by decide
private theorem distance_zero_finite : ∀ t : Cell, ∀ j : Fin 6,
    distance (t,j)=0 → (t,j)=representative (slotLabel (t,j)) := by decide
private theorem distance_bound_finite : ∀ t : Cell, ∀ j : Fin 6, distance (t,j)≤10 := by decide
private theorem slotLabel_rep : ∀ e : Owner, slotLabel (representative e)=e := by decide

private def walk : ℕ → Occurrence Cell → Occurrence Cell
  | 0, o => o
  | n+1, o => walk n (next o)

private theorem walk_preserves_owner (n : ℕ) (o : Occurrence Cell) :
    P pairing o=P pairing (walk n o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => exact (next_preserves_owner o).trans (ih (next o))

private theorem walk_sufficient (n : ℕ) (o : Occurrence Cell) (hn : distance o≤n) :
    walk n o=representative (slotLabel o) := by
  induction n generalizing o with
  | zero =>
    rcases o with ⟨t,j⟩
    exact distance_zero_finite t j (Nat.eq_zero_of_le_zero hn)
  | succ n ih =>
    rcases o with ⟨t,j⟩
    have hdist := distance_decreases_finite t j
    change walk n (next (t,j))=representative (slotLabel (t,j))
    rw [ih (next (t,j)) (by omega)]
    have hlabel : slotLabel (next (t,j))=slotLabel (t,j) :=
      (congrArg ownerIndex (next_preserves_owner (t,j))).symm
    rw [hlabel]

private theorem walk_ten (o : Occurrence Cell) : walk 10 o=representative (slotLabel o) := by
  rcases o with ⟨t,j⟩
  exact walk_sufficient 10 (t,j) (distance_bound_finite t j)

/-- Actual 21-owner quotient of the branched twelve-layer carrier. -/
def actualOwnerEquiv : GlobalEdge pairing ≃ Owner where
  toFun := ownerIndex
  invFun := fun e=>P pairing (representative e)
  left_inv := by
    intro e
    refine Quotient.inductionOn e ?_
    intro o
    change P pairing (representative (slotLabel o))=P pairing o
    rw [← walk_ten o]
    exact (walk_preserves_owner 10 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (t : Cell) (j : Fin 6) :
    actualOwnerEquiv (P pairing (t,j))=labels t j := rfl

private theorem same_owner_iff (o z : Occurrence Cell) :
    P pairing o=P pairing z ↔ slotLabel o=slotLabel z := by
  constructor
  · intro h; exact congrArg actualOwnerEquiv h
  · intro h; exact actualOwnerEquiv.injective h

def partialCosh : Owner → ℝ :=
  ![2,2,2,2,2,2,17,2,17,2,2,17,2,17,17,17,17,17,17,17,17]
def actualCosh (e : GlobalEdge pairing) : ℝ := partialCosh (actualOwnerEquiv e)
def localCosh (t : Cell) (j : Fin 6) : ℝ := actualCosh (P pairing (t,j))

private def panel (t : Cell) : Fin 6 → ℝ :=
  if t=0 ∨ t=2 then ![2,2,2,2,2,2]
  else if t.val % 4 < 2 then ![2,2,2,17,2,2] else ![17,2,2,2,2,2]

private theorem local_kind (t : Cell) : localCosh t=panel t := by
  fin_cases t <;> funext j <;> fin_cases j <;> rfl

def defect (t : Cell) : ℝ := deltaVec (localCosh t)

theorem defect_table (t : Cell) : defect t=if t=0 ∨ t=2 then 135 else 0 := by
  unfold defect
  rw [local_kind]
  unfold panel
  split_ifs <;>
    norm_num [deltaVec,gramDelta,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove]

/-- The actual raw cosine in each literal selected frame. -/
def localRaw (t : Cell) (j : Fin 6) : ℝ :=
  let y := localCosh t ∘ slotFrame j
  rawCos (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)

theorem local_raw_table (t : Cell) (j : Fin 6) :
    localRaw t j=if t=0 ∨ t=2 then 2/3 else if j=0 ∨ j=3 then -1 else 1 := by
  unfold localRaw
  rw [local_kind]
  unfold panel
  split_ifs with h ht <;> fin_cases j <;>
    norm_num [Function.comp_def,slotFrame,rawCos,N,D1,D2,Real.sqrt_sq_eq_abs] at *

private theorem ordinary_pos (t : Cell) : 0<defect t ↔ t=0 ∨ t=2 := by
  rw [defect_table]
  by_cases h : t=0 ∨ t=2 <;> simp [h]

theorem ordinary_coverage (e : Owner) :
    (∃ t : Cell,∃ j : Fin 6,0<defect t ∧ actualOwnerEquiv (P pairing (t,j))=e) ↔
      e ∈ ({0,1,2,3,4} : Finset Owner) := by
  simp_rw [ordinary_pos,ownerIndex_occurrence]
  fin_cases e <;> decide

def ordinaryCount (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=> (o.1=0 ∨ o.1=2) ∧ slotLabel o=e).card
def piCount (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=> ¬(o.1=0 ∨ o.1=2) ∧
    (o.2=0 ∨ o.2=3) ∧ slotLabel o=e).card

theorem exact_packet_counts (e : Owner) :
    ordinaryCount e=(![2,4,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : Owner→ℕ) e ∧
    piCount e=(![2,4,2,0,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] : Owner→ℕ) e := by
  fin_cases e <;> decide

def packetTarget (α π : ℝ) (e : Owner) : ℝ := (ordinaryCount e : ℝ)*α+(piCount e : ℝ)*π

theorem positive_packet_target (α π : ℝ) (hα : 0<α) (hπ : 0<π) (e : Owner) :
    0<packetTarget α π e := by
  obtain ⟨ha,hp⟩ := exact_packet_counts e
  unfold packetTarget
  rw [ha,hp]
  fin_cases e <;> norm_num <;> linarith

def normalOnLabels (t : Cell) (e : Owner) : ℝ := ownerNormal labels partialCosh t e

theorem actual_normal_transport (t : Cell) (e : Owner) :
    actualOwnerNormal pairing actualCosh t (P pairing (representative e)) =
      normalOnLabels t e := by
  unfold actualOwnerNormal normalOnLabels ownerNormal actualCosh
  have he := slotLabel_rep e
  change labels (representative e).1 (representative e).2=e at he
  simp only [ownerIndex_occurrence,same_owner_iff,slotLabel,he]

def groupCell : Group → Cell := ![1,4,5,8,9,12,13,16,17,20,21]
def highOwner : Group → Owner := ![6,8,11,13,14,15,16,17,18,19,20]

private theorem high_slot : ∀ g : Group, labels (groupCell g) 3=highOwner g := by decide
private theorem high_unique : ∀ g : Group, ∀ j : Fin 6,
    labels (groupCell g) j=highOwner g → j=3 := by decide
private theorem high_other : ∀ g h : Group, g≠h → ∀ j : Fin 6,
    labels (groupCell g) j≠highOwner h := by decide
private theorem group_panel (g : Group) : localCosh (groupCell g)=![2,2,2,17,2,2] := by
  rw [local_kind]
  fin_cases g <;> funext j <;> fin_cases j <;> rfl

theorem high_normal_diag (g h : Group) : normalOnLabels (groupCell g) (highOwner h)=
    if g=h then -54 else 0 := by
  by_cases he : g=h
  · subst h
    rw [ite_eq_left rfl]
    unfold normalOnLabels ownerNormal
    rw [Finset.sum_eq_single (3 : Fin 6)]
    · rw [high_slot,ite_eq_left rfl]
      have hl : (fun k : Fin 6=>partialCosh (labels (groupCell g) k))=![2,2,2,17,2,2] := by
        funext k
        have hh := congrFun (group_panel g) k
        simpa only [localCosh,actualCosh,ownerIndex_occurrence] using hh
      rw [hl]
      norm_num [oppNum,oppSlot,slotFrame,Function.comp_def,N]
    · intro j _ hj
      rw [ite_eq_right (fun h=>hj (high_unique g j h))]
    · simp
  · rw [ite_eq_right he]
    exact ownerNormal_supported labels partialCosh _ _ (high_other g h he)

private theorem high_uncovered : ∀ g : Group, highOwner g ∈ ({5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} : Finset Owner) := by decide

/-- Simultaneously tune all eleven active defect scores using only
uncovered high owner coordinates of the actual partially ordinary carrier. -/
theorem uncovered_scores_surjective (v : Group → ℝ) :
    ∃ w : Owner → ℝ,
      fixedOutside ({5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20} : Finset Owner) w ∧
      ∀ g : Group, rowScore normalOnLabels w (groupCell g)=v g := by
  let w : Owner→ℝ := fun e=> ∑ h : Group, if highOwner h=e then -v h/54 else 0
  refine ⟨w,?_,?_⟩
  · intro e he
    unfold w
    apply Finset.sum_eq_zero
    intro h _
    have hne : highOwner h ≠ e := by
      intro hh
      exact he (hh ▸ high_uncovered h)
    rw [ite_eq_right hne]
  · intro g
    unfold rowScore w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (h : Group) :
        (∑ e : Owner, normalOnLabels (groupCell g) e *
          (if highOwner h=e then -v h/54 else 0)) =
          normalOnLabels (groupCell g) (highOwner h)*(-v h/54) := by
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp_rw [he,high_normal_diag,ite_mul,zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPPositiveUncoveredCarrier

