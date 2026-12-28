/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralBoundaryCarrier
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralBoundaryCarrier
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Actual 18-cell minimum-six pairing, quotient owner degrees, and exact boundary metric certificate. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

abbrev Cell := Fin 18
abbrev Owner := Fin 10

/-- Literal whole-face mates, same face label and identity face slots. -/
def mate : Cell→Fin 4→Cell := ![![9,10,12,13],![10,11,13,14],![11,9,16,15],![12,13,15,9],![13,14,11,17],![14,12,9,16],![15,16,17,10],![16,17,14,12],![17,15,10,11],![0,2,5,3],![1,0,8,6],![2,1,4,8],![3,5,0,7],![4,3,1,0],![5,4,7,1],![6,8,3,2],![7,6,2,5],![8,7,6,4]]

def pairing : Pairing Cell where
  p := fun o=>(mate o.1 o.2,o.2)
  involutive := by
    rintro ⟨t,f⟩
    fin_cases t <;> fin_cases f <;> rfl
  fixedPointFree := by
    rintro ⟨t,f⟩
    fin_cases t <;> fin_cases f <;> decide
  sigma := fun _=>Equiv.refl _
  compatible := by intros; rfl

def labels : Cell→Fin 6→Owner := ![![0,3,4,5,8,9],![0,3,4,5,8,9],![1,3,4,5,8,9],![1,3,4,6,8,9],![2,3,4,6,8,9],![1,3,4,6,8,9],![2,3,4,7,8,9],![0,3,4,7,8,9],![2,3,4,7,8,9],![1,3,4,5,8,9],![2,3,4,5,8,9],![2,3,4,5,8,9],![0,3,4,6,8,9],![0,3,4,6,8,9],![0,3,4,6,8,9],![1,3,4,7,8,9],![1,3,4,7,8,9],![2,3,4,7,8,9]]
def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner→Occurrence Cell :=
  ![(0,0),(2,0),(4,0),(0,1),(0,2),(0,3),(3,3),(6,3),(0,4),(0,5)]

/-- Each literal face slot preserves the declared owner label. -/
theorem label_mate (i : Slot Cell) :
    slotLabel (edge i)=slotLabel (edge (J pairing i)) := by
  rcases i with ⟨⟨t,f⟩,r⟩
  fin_cases t <;> fin_cases f <;> fin_cases r <;> rfl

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

/-- A finite parent route from each occurrence to its owner representative. -/
def hopFace : Cell→Fin 6→Fin 4 := ![![2,1,1,0,0,0],![2,1,2,0,0,3],![2,1,1,1,2,0],![2,1,2,0,0,3],![2,3,2,0,2,0],![3,3,1,1,2,3],![2,3,1,0,0,0],![3,3,1,0,2,3],![3,1,2,1,0,0],![2,3,2,0,0,0],![2,1,1,1,2,0],![2,3,1,0,0,3],![2,1,2,0,2,0],![3,3,1,1,0,3],![2,1,1,0,0,0],![3,3,1,0,2,3],![2,1,2,1,0,0],![3,1,2,0,2,3]]
def hopSlot : Cell→Fin 6→Fin 3 := ![![2,2,1,0,1,2],![2,2,1,0,1,0],![2,2,1,0,0,2],![2,2,1,0,1,0],![2,1,1,0,0,2],![2,1,1,0,0,0],![2,1,1,0,1,2],![2,1,1,0,0,0],![2,2,1,0,1,2],![2,1,1,0,1,2],![2,2,1,0,0,2],![2,1,1,0,1,0],![2,2,1,0,0,2],![2,1,1,0,1,0],![2,2,1,0,1,2],![2,1,1,0,0,0],![2,2,1,0,1,2],![2,2,1,0,0,0]]
def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)

theorem hop_edge (o : Occurrence Cell) : edge (hop o)=o := by
  rcases o with ⟨t,j⟩
  fin_cases t <;> fin_cases j <;> rfl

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

/-- All 108 occurrences reach their declared representative in at most
nine literal face hops. Kernel reduction checks the exact finite routes. -/
theorem walk_nine (o : Occurrence Cell) :
    walk 9 o=representative (slotLabel o) := by
  rcases o with ⟨t,j⟩
  fin_cases t <;> fin_cases j <;> decide

theorem slotLabel_rep (e : Owner) : slotLabel (representative e)=e := by
  fin_cases e <;> rfl

/-- Exact quotient-owner identification: no supplied abstract label map
or unpaired-cell assumption. -/
def actualOwnerEquiv : GlobalEdge pairing ≃ Owner where
  toFun := ownerIndex
  invFun := fun e=>P pairing (representative e)
  left_inv := by
    intro e
    refine Quotient.inductionOn e ?_
    intro o
    change P pairing (representative (slotLabel o))=P pairing o
    rw [←walk_nine o]
    exact (walk_preserves_owner 9 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (o : Occurrence Cell) :
    actualOwnerEquiv (P pairing o)=slotLabel o := rfl

/-- Exact owner occurrence degree, computed on all 108 local slots. -/
def degree (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=>slotLabel o=e).card

theorem degree_table (e : Owner) :
    degree e=(![6,6,6,18,18,6,6,6,18,18] : Owner→ℕ) e := by
  fin_cases e <;> decide

theorem same_owner_iff (o z : Occurrence Cell) :
    P pairing o=P pairing z↔slotLabel o=slotLabel z := by
  constructor
  · intro h
    exact congrArg actualOwnerEquiv h
  · intro h
    exact actualOwnerEquiv.injective h

/-- Actual degree counts literal quotient equality, rather than a
supplied owner prepartition. -/
noncomputable def actualDegree (e : Owner) : ℕ := by
  classical
  exact (Finset.univ.filter fun o : Occurrence Cell =>
      P pairing o=P pairing (representative e)).card

theorem actual_degree_table (e : Owner) :
    actualDegree e=(![6,6,6,18,18,6,6,6,18,18] : Owner→ℕ) e := by
  classical
  rw [←degree_table]
  unfold actualDegree degree
  apply congrArg Finset.card
  ext o
  simp [same_owner_iff,slotLabel_rep]

open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

noncomputable section
def xOwner : Owner→ℝ := ![2,50,2,5,2,2,9/4,7/4,5,2]
def xActual (e : GlobalEdge pairing) : ℝ := xOwner (actualOwnerEquiv e)
def localX (t : Cell) (j : Fin 6) : ℝ := xActual (P pairing (t,j))
def localDelta (t : Cell) : ℝ :=
    -(gram (localX t 0) (localX t 1) (localX t 2)
      (localX t 3) (localX t 4) (localX t 5)).det
def deltaTable : Cell→ℝ :=
  ![0,0,0,-30723/16,573/16,-30723/16,-579/16,-579/16,-579/16,
    0,0,0,573/16,573/16,573/16,25725/16,25725/16,-579/16]

/-- Exact original Gram determinant defect at every literal face-paired
cell under the pinned ten-owner positive cosh assignment. -/
theorem localDelta_table (t : Cell) : localDelta t=deltaTable t := by
  fin_cases t <;>
    norm_num [localDelta,localX,xActual,ownerIndex_occurrence,xOwner,slotLabel,
      labels,deltaTable,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove]

theorem owner_five_boundary (t : Cell) (j : Fin 6)
    (h : slotLabel (t,j)=5) : localDelta t=0 := by
  rw [localDelta_table]
  fin_cases t <;> fin_cases j <;> norm_num [slotLabel,labels] at h
  all_goals norm_num [deltaTable]

/-- Exactly nine of the ten literal owner labels occur at a positive
Gram determinant-defect cell. Owner five is incident to boundary
cells only. -/
theorem ordinary_owner_coverage (e : Owner) :
    (∃ t : Cell,∃ j : Fin 6,0<localDelta t ∧ slotLabel (t,j)=e) ↔ e≠5 := by
  constructor
  · rintro ⟨t,j,hD,hL⟩ he
    have h := owner_five_boundary t j (hL.trans he)
    linarith
  · intro he
    fin_cases e
    · refine ⟨12,0,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨15,0,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨4,0,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨4,1,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨4,2,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · exact False.elim (he rfl)
    · refine ⟨4,3,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨15,3,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨4,4,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]
    · refine ⟨4,5,?_,rfl⟩; rw [localDelta_table]; norm_num [deltaTable]

/-- The exact nontrivially unpinned owner's two opposite boundary
normal coefficients on literal cells zero and two. -/
theorem actual_boundary_certificate :
    localDelta 0=0 ∧ localDelta 2=0 ∧
    slotLabel (0,3)=5 ∧ slotLabel (2,3)=5 ∧
    2*N (localX 0 0) (localX 0 1) (localX 0 2)
      (localX 0 3) (localX 0 4) (localX 0 5)=144 ∧
    2*N (localX 2 0) (localX 2 1) (localX 2 2)
      (localX 2 3) (localX 2 4) (localX 2 5)= -7056 := by
  rw [localDelta_table,localDelta_table]
  norm_num [deltaTable,localX,xActual,ownerIndex_occurrence,xOwner,slotLabel,labels,N]

end

#print axioms actual_degree_table
#print axioms localDelta_table
#print axioms ordinary_owner_coverage
#print axioms actual_boundary_certificate
#print axioms label_mate
#print axioms walk_nine
#print axioms actualOwnerEquiv
#print axioms degree_table
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
