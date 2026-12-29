/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDependentMarkCarrier
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDependentMarkCarrier
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Literal minimum-twelve 36-cell opposite-cycle dependent saturation carrier. -/

import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDependentMarkCarrier
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

abbrev Cell := Fin 36
abbrev Owner := Fin 12

def mate : Cell→Fin 4→Cell := ![![35,24,18,25],![26,19,25,30],![31,26,32,20],![28,34,20,21],![22,28,35,23],![30,18,29,34],![23,35,31,19],![32,20,19,18],![20,25,26,27],![21,33,27,32],![33,22,23,28],![29,23,34,35],![18,29,30,24],![19,32,24,31],![25,31,33,26],![34,27,21,33],![27,21,28,22],![24,30,22,29],![12,5,0,7],![13,1,7,6],![8,7,3,2],![9,16,15,3],![4,10,17,16],![6,11,10,4],![17,0,13,12],![14,8,1,0],![1,2,8,14],![16,15,9,8],![3,4,16,10],![11,12,5,17],![5,17,12,1],![2,14,6,13],![7,13,2,9],![10,9,14,15],![15,3,11,5],![0,6,4,11]]

private theorem mate_involutive : ∀ t : Cell, ∀ f : Fin 4, mate (mate t f) f = t := by decide
private theorem mate_neq : ∀ t : Cell, ∀ f : Fin 4, mate t f ≠ t := by decide

def pairing : Pairing Cell where
  p := fun o=>(mate o.1 o.2,o.2)
  involutive := by
    rintro ⟨t,f⟩
    exact Prod.ext (mate_involutive t f) rfl
  fixedPointFree := by
    rintro ⟨t,f⟩ h
    exact (mate_neq t f) (congrArg Prod.fst h)
  sigma := fun _=>Equiv.refl _
  compatible := by intros; rfl

def labels : Cell→Fin 6→Owner := ![![0,1,2,3,4,5],![0,1,2,6,4,5],![7,1,2,6,4,8],![7,1,2,9,4,5],![10,1,11,9,4,8],![10,1,2,3,4,5],![0,1,11,3,4,8],![0,1,2,6,4,5],![7,1,2,6,4,8],![7,1,11,9,4,5],![10,1,2,9,4,5],![10,1,2,3,4,5],![0,1,2,3,4,5],![0,1,2,6,4,8],![7,1,11,6,4,5],![7,1,11,9,4,5],![10,1,11,9,4,8],![10,1,2,3,4,5],![0,1,2,3,4,5],![0,1,2,6,4,8],![7,1,2,6,4,8],![7,1,11,9,4,5],![10,1,2,9,4,8],![10,1,2,3,4,8],![0,1,2,3,4,5],![0,1,2,6,4,5],![7,1,2,6,4,5],![7,1,11,9,4,8],![10,1,11,9,4,5],![10,1,2,3,4,5],![0,1,2,3,4,5],![0,1,11,6,4,8],![7,1,2,6,4,5],![7,1,11,9,4,5],![10,1,2,9,4,5],![10,1,11,3,4,5]]
def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner→Occurrence Cell := ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(2,0),(2,5),(3,3),(4,0),(4,2)]

private theorem label_mate_finite : ∀ t : Cell, ∀ f : Fin 4, ∀ r : Fin 3,
    slotLabel (edge ((t,f),r))=slotLabel (edge (J pairing ((t,f),r))) := by decide

theorem label_mate (i : Slot Cell) :
    slotLabel (edge i)=slotLabel (edge (J pairing i)) := by
  rcases i with ⟨⟨t,f⟩,r⟩
  exact label_mate_finite t f r

theorem label_rel {o z : Occurrence Cell}
    (h : Relation.EqvGen (edgeRel pairing) o z) : slotLabel o=slotLabel z := by
  induction h with
  | rel _ _ h =>
    obtain ⟨i,hi,hj⟩ := h
    rw [←hi,←hj]
    exact label_mate i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def ownerIndex : GlobalEdge pairing→Owner :=
  Quotient.lift slotLabel (fun _ _ h=>label_rel h)

def hopFace : Cell→Fin 6→Fin 4 := ![![2,1,1,0,0,0],![2,3,2,0,2,0],![2,1,2,1,2,0],![2,3,2,0,0,3],![2,3,1,1,2,3],![3,1,1,0,0,0],![3,3,1,1,2,3],![3,1,2,0,2,3],![3,1,2,1,0,0],![3,1,2,1,0,3],![2,3,1,1,2,0],![3,3,1,1,0,3],![2,3,1,1,0,3],![3,1,2,0,2,3],![3,1,1,1,2,0],![2,1,2,0,0,0],![2,3,2,0,0,0],![3,3,1,0,2,3],![2,3,2,1,2,0],![2,1,1,1,0,0],![3,3,1,1,2,3],![3,1,1,1,2,0],![3,1,2,0,0,3],![3,1,2,0,0,0],![3,1,1,1,0,0],![3,3,1,0,0,3],![2,3,1,0,2,3],![2,3,1,1,2,3],![3,1,1,0,2,3],![2,1,2,0,2,0],![3,1,2,1,2,3],![2,3,2,0,0,0],![2,3,1,1,0,0],![3,3,2,0,0,3],![2,3,2,1,2,3],![2,1,2,0,0,0]]
def hopSlot : Cell→Fin 6→Fin 3 := ![![2,2,1,0,1,2],![2,1,1,0,0,2],![2,2,1,0,0,2],![2,1,1,0,1,0],![2,1,1,0,0,0],![2,2,1,0,1,2],![2,1,1,0,0,0],![2,2,1,0,0,0],![2,2,1,0,1,2],![2,2,1,0,1,0],![2,1,1,0,0,2],![2,1,1,0,1,0],![2,1,1,0,1,0],![2,2,1,0,0,0],![2,2,1,0,0,2],![2,2,1,0,1,2],![2,1,1,0,1,2],![2,1,1,0,0,0],![2,1,1,0,0,2],![2,2,1,0,1,2],![2,1,1,0,0,0],![2,2,1,0,0,2],![2,2,1,0,1,0],![2,2,1,0,1,2],![2,2,1,0,1,2],![2,1,1,0,1,0],![2,1,1,0,0,0],![2,1,1,0,0,0],![2,2,1,0,0,0],![2,2,1,0,0,2],![2,2,1,0,0,0],![2,1,1,0,1,2],![2,1,1,0,1,2],![2,1,1,0,1,0],![2,1,1,0,0,0],![2,2,1,0,1,2]]
def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)
private theorem hop_edge_finite : ∀ t : Cell, ∀ j : Fin 6, edge (hop (t,j))=(t,j) := by decide

theorem hop_edge (o : Occurrence Cell) : edge (hop o)=o := by
  rcases o with ⟨t,j⟩
  exact hop_edge_finite t j

def next (o : Occurrence Cell) : Occurrence Cell :=
  if o=representative (slotLabel o) then o else edge (J pairing (hop o))

theorem next_preserves_owner (o : Occurrence Cell) : P pairing o=P pairing (next o) := by
  unfold next
  split
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    exact ⟨hop o,hop_edge o,rfl⟩

def walk : ℕ→Occurrence Cell→Occurrence Cell
  | 0, o => o
  | n+1, o => walk n (next o)

theorem walk_preserves_owner (n : ℕ) (o : Occurrence Cell) :
    P pairing o=P pairing (walk n o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    exact (next_preserves_owner o).trans (ih (next o))

private def distanceTable : Cell → Fin 6 → ℕ := ![![0,0,0,0,0,0],![2,6,8,0,18,4],![0,12,4,2,10,0],![2,18,12,0,14,12],![0,12,0,2,2,6],![4,16,2,4,4,6],![4,8,2,2,12,4],![2,14,10,4,8,8],![4,2,6,6,16,2],![2,6,6,6,10,10],![2,14,8,4,14,10],![2,10,10,4,6,2],![4,2,4,6,2,6],![6,8,2,2,6,2],![6,10,4,4,16,2],![4,4,4,2,8,8],![4,16,2,4,12,4],![6,4,6,2,4,4],![1,15,1,5,1,7],![3,7,9,1,7,3],![1,13,11,5,15,1],![3,17,3,5,9,11],![5,15,7,3,3,5],![1,11,9,3,13,5],![5,1,1,1,5,5],![1,1,7,5,17,1],![5,11,5,1,17,3],![3,3,5,3,11,3],![3,13,1,1,13,11],![5,3,3,5,5,3],![3,5,5,3,3,5],![5,9,3,3,11,1],![1,7,3,3,9,9],![5,5,5,5,15,9],![3,17,11,1,7,7],![1,9,1,1,1,1]]
private def distance (o : Occurrence Cell) : ℕ := distanceTable o.1 o.2

private theorem distance_decreases_finite : ∀ t : Cell, ∀ j : Fin 6, distance (next (t,j))=distance (t,j)-1 := by decide

private theorem distance_decreases (o : Occurrence Cell) :
    distance (next o) = distance o - 1 := by
  rcases o with ⟨t,j⟩
  exact distance_decreases_finite t j

private theorem distance_zero_finite : ∀ t : Cell, ∀ j : Fin 6, distance (t,j)=0 → (t,j)=representative (slotLabel (t,j)) := by decide

private theorem distance_zero (o : Occurrence Cell) :
    distance o = 0 → o=representative (slotLabel o) := by
  rcases o with ⟨t,j⟩
  exact distance_zero_finite t j

private theorem distance_bound_finite : ∀ t : Cell, ∀ j : Fin 6, distance (t,j)≤18 := by decide

private theorem distance_bound (o : Occurrence Cell) : distance o ≤ 18 := by
  rcases o with ⟨t,j⟩
  exact distance_bound_finite t j

private theorem next_label (o : Occurrence Cell) :
    slotLabel (next o) = slotLabel o :=
  (congrArg ownerIndex (next_preserves_owner o)).symm

private theorem walk_sufficient (n : ℕ) (o : Occurrence Cell) (hn : distance o ≤ n) :
    walk n o = representative (slotLabel o) := by
  induction n generalizing o with
  | zero => exact distance_zero o (Nat.eq_zero_of_le_zero hn)
  | succ n ih =>
    change walk n (next o) = representative (slotLabel o)
    rw [ih (next o) (by rw [distance_decreases]; omega), next_label]

theorem walk_eighteen (o : Occurrence Cell) :
    walk 18 o=representative (slotLabel o) :=
  walk_sufficient 18 o (distance_bound o)

private theorem slotLabel_rep_finite : ∀ e : Owner, slotLabel (representative e)=e := by decide

theorem slotLabel_rep (e : Owner) : slotLabel (representative e)=e := by
  exact slotLabel_rep_finite e

def actualOwnerEquiv : GlobalEdge pairing ≃ Owner where
  toFun := ownerIndex
  invFun := fun e=>P pairing (representative e)
  left_inv := by
    intro e
    refine Quotient.inductionOn e ?_
    intro o
    change P pairing (representative (slotLabel o))=P pairing o
    rw [←walk_eighteen o]
    exact (walk_preserves_owner 18 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (o : Occurrence Cell) :
    actualOwnerEquiv (P pairing o)=slotLabel o := rfl

def degree (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=>slotLabel o=e).card

private theorem degree_table_finite : ∀ e : Owner, degree e=(![12,36,24,12,36,24,12,12,12,12,12,12] : Owner→ℕ) e := by decide

theorem degree_table (e : Owner) : degree e=(![12,36,24,12,36,24,12,12,12,12,12,12] : Owner→ℕ) e := by
  exact degree_table_finite e

theorem same_owner_iff (o z : Occurrence Cell) :
    P pairing o=P pairing z↔slotLabel o=slotLabel z := by
  constructor
  · intro h
    exact congrArg actualOwnerEquiv h
  · intro h
    exact actualOwnerEquiv.injective h

noncomputable def actualDegree (e : Owner) : ℕ := by
  classical
  exact (Finset.univ.filter fun o : Occurrence Cell =>
    P pairing o=P pairing (representative e)).card

theorem actual_degree_table (e : Owner) :
    actualDegree e=(![12,36,24,12,36,24,12,12,12,12,12,12] : Owner→ℕ) e := by
  classical
  rw [←degree_table]
  unfold actualDegree degree
  apply congrArg Finset.card
  ext o
  simp [same_owner_iff,slotLabel_rep]

def support : Finset (Owner × Owner) :=
  {(0,3),(0,6),(7,6),(7,9),(10,9),(10,3)}

theorem exact_opposite_support :
    (Finset.univ.image fun t : Cell => (labels t 0,labels t 3))=support := by
  decide

def goodMark : Finset Owner := {0,3,6}
def badMark : Finset Owner := {0,3,10,9}
def ordinaryCell (S : Finset Owner) (t : Cell) : Prop :=
  ∀ j : Fin 6, labels t j ∉ S

private theorem good_coverage_finite : ∀ e : Owner, e ∉ goodMark →
    ∃ t : Cell, (∀ j : Fin 6, labels t j ∉ goodMark) ∧ ∃ j : Fin 6, labels t j=e := by decide

theorem good_coverage (e : Owner) (he : e ∉ goodMark) :
    ∃ t : Cell, ordinaryCell goodMark t ∧ ∃ j : Fin 6, labels t j=e := by
  change ∃ t : Cell, (∀ j : Fin 6, labels t j ∉ goodMark) ∧ ∃ j : Fin 6, labels t j=e
  exact good_coverage_finite e he

private theorem bad_coverage_finite : ∀ e : Owner, e ∉ badMark →
    ∃ t : Cell, (∀ j : Fin 6, labels t j ∉ badMark) ∧ ∃ j : Fin 6, labels t j=e := by decide

theorem bad_coverage (e : Owner) (he : e ∉ badMark) :
    ∃ t : Cell, ordinaryCell badMark t ∧ ∃ j : Fin 6, labels t j=e := by
  change ∃ t : Cell, (∀ j : Fin 6, labels t j ∉ badMark) ∧ ∃ j : Fin 6, labels t j=e
  exact bad_coverage_finite e he

def anchor (S : Finset Owner) (e : Owner) : Prop :=
  e ∈ S ∧ ∃ t : Cell,
    (labels t 0=e ∧ labels t 3 ∉ S) ∨ (labels t 3=e ∧ labels t 0 ∉ S)

private theorem good_anchor_finite : ∀ e : Owner, (e ∈ goodMark ∧ ∃ t : Cell,
    (labels t 0=e ∧ labels t 3 ∉ goodMark) ∨ (labels t 3=e ∧ labels t 0 ∉ goodMark)) ↔ e=3 ∨ e=6 := by decide

theorem good_anchor (e : Owner) : anchor goodMark e ↔ e=3 ∨ e=6 := by
  unfold anchor
  exact good_anchor_finite e

private theorem bad_anchor_finite : ∀ e : Owner, (e ∈ badMark ∧ ∃ t : Cell,
    (labels t 0=e ∧ labels t 3 ∉ badMark) ∨ (labels t 3=e ∧ labels t 0 ∉ badMark)) ↔ e=0 ∨ e=9 := by decide

theorem bad_anchor (e : Owner) : anchor badMark e ↔ e=0 ∨ e=9 := by
  unfold anchor
  exact bad_anchor_finite e

private theorem marks_only_opposite_finite : ∀ t : Cell, ∀ j : Fin 6,
    (labels t j ∈ goodMark ∨ labels t j ∈ badMark) → j=0 ∨ j=3 := by decide

theorem marks_only_opposite (t : Cell) (j : Fin 6) :
    (labels t j ∈ goodMark ∨ labels t j ∈ badMark) → j=0 ∨ j=3 := by
  exact marks_only_opposite_finite t j

theorem good_log_feasible (a b : ℝ) :
    ∃ z : Owner→ℝ, z 3=a ∧ z 6=a ∧ z 3+z 0=b ∧ z 0+z 6=b := by
  refine ⟨fun e => if e=0 then b-a else a, ?_⟩
  norm_num

theorem bad_log_inconsistent (a b : ℝ) (hne : 2*a≠b) :
    ¬ ∃ z : Owner→ℝ, z 0=a ∧ z 9=a ∧
      z 0+z 3=b ∧ z 3+z 10=b ∧ z 10+z 9=b := by
  rintro ⟨z,h0,h9,h03,h3a,ha9⟩
  apply hne
  linarith

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDependentMarkCarrier
