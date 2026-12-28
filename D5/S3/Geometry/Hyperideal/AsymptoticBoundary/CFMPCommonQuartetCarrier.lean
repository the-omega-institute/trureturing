/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCommonQuartetCarrier
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCommonQuartetCarrier
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Actual 16-cell heterogeneous common-quartet pairing, quotient degree and exact flat-cell witness. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPCommonQuartetCarrier
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

abbrev Cell := Fin 16
abbrev Owner := Fin 8

/-- Literal whole-face mates, same face label and identity face slots. -/
def mate : Cell→Fin 4→Cell := ![![8,9,15,14],![9,10,8,12],![10,8,11,9],![11,12,13,15],![12,13,10,8],![13,14,9,10],![14,15,12,11],![15,11,14,13],![0,2,1,4],![1,0,5,2],![2,1,4,5],![3,7,2,6],![4,3,6,1],![5,4,3,7],![6,5,7,0],![7,6,0,3]]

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

def labels : Cell→Fin 6→Owner := ![![0,1,2,3,4,5],![6,1,2,3,4,5],![6,1,2,3,4,5],![0,1,2,7,4,5],![6,1,2,7,4,5],![6,1,2,7,4,5],![6,1,2,7,4,5],![0,1,2,7,4,5],![6,1,2,3,4,5],![6,1,2,3,4,5],![6,1,2,3,4,5],![6,1,2,7,4,5],![6,1,2,7,4,5],![0,1,2,7,4,5],![0,1,2,7,4,5],![0,1,2,7,4,5]]
def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner→Occurrence Cell :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(3,3)]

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
def hopFace : Cell→Fin 6→Fin 4 := ![![2,1,1,0,0,0],![2,1,2,0,2,3],![2,3,2,1,2,3],![3,1,1,0,2,0],![3,3,1,0,0,3],![3,1,2,0,2,3],![2,3,1,1,0,0],![2,3,2,1,0,0],![2,1,1,0,0,0],![2,1,1,1,0,0],![2,3,2,0,2,0],![3,1,1,0,0,3],![3,3,2,1,2,0],![2,1,2,1,0,3],![3,3,1,0,2,3],![2,3,2,0,2,3]]
def hopSlot : Cell→Fin 6→Fin 3 := ![![2,2,1,0,1,2],![2,2,1,0,0,0],![2,1,1,0,0,0],![2,2,1,0,0,2],![2,1,1,0,1,0],![2,2,1,0,0,0],![2,1,1,0,1,2],![2,1,1,0,1,2],![2,2,1,0,1,2],![2,2,1,0,1,2],![2,1,1,0,0,2],![2,2,1,0,1,0],![2,1,1,0,0,2],![2,2,1,0,1,0],![2,1,1,0,0,0],![2,1,1,0,0,0]]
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

/-- All 96 occurrences reach their declared representative in at most
eight literal face hops. Kernel reduction checks the exact finite routes. -/
theorem walk_eight (o : Occurrence Cell) :
    walk 8 o=representative (slotLabel o) := by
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
    rw [←walk_eight o]
    exact (walk_preserves_owner 8 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (o : Occurrence Cell) :
    actualOwnerEquiv (P pairing o)=slotLabel o := rfl

/-- Exact owner occurrence degree, computed on all 96 local slots. -/
def degree (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=>slotLabel o=e).card

theorem degree_table (e : Owner) :
    degree e=(![6,16,16,6,16,16,10,10] : Owner→ℕ) e := by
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
    actualDegree e=(![6,16,16,6,16,16,10,10] : Owner→ℕ) e := by
  classical
  rw [←degree_table]
  unfold actualDegree degree
  apply congrArg Finset.card
  ext o
  simp [same_owner_iff,slotLabel_rep]

theorem common_quartet_row (t : Cell) :
    (labels t 0=0 ∨ labels t 0=6) ∧
    labels t 1=1 ∧ labels t 2=2 ∧
    (labels t 3=3 ∨ labels t 3=7) ∧
    labels t 4=4 ∧ labels t 5=5 := by
  fin_cases t <;> decide

def pairCount (a b : Owner) : ℕ :=
  (Finset.univ.filter fun t : Cell => labels t 0=a ∧ labels t 3=b).card

theorem pair_multiplicity :
    pairCount 0 3=1 ∧ pairCount 0 7=5 ∧
    pairCount 6 3=5 ∧ pairCount 6 7=5 := by decide

open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

noncomputable section

/-- Exact determinant factorization of the actual original Gram on a
common transverse quartet slice. -/
theorem common_gram_factor (r o y : ℝ) :
    (gram r y y o y y).det=(1+r)*(1+o)*((r-1)*(o-1)-4*y^2) := by
  simp [gram, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.sum_univ_succ,
    Fin.succAbove]
  ring

def xOwner : Owner→ℝ := ![42,20,20,42,20,20,11/10,11/10]
def xActual (e : GlobalEdge pairing) : ℝ := xOwner (actualOwnerEquiv e)
def localX (t : Cell) (j : Fin 6) : ℝ := xActual (P pairing (t,j))
def localDelta (t : Cell) : ℝ :=
    -(gram (localX t 0) (localX t 1) (localX t 2)
      (localX t 3) (localX t 4) (localX t 5)).det

def deltaTable : Cell→ℝ :=
  ![-149769,14410977/100,14410977/100,14410977/100,
    70559559/10000,70559559/10000,70559559/10000,14410977/100,
    14410977/100,14410977/100,14410977/100,70559559/10000,
    70559559/10000,14410977/100,14410977/100,14410977/100]

theorem localDelta_table (t : Cell) : localDelta t=deltaTable t := by
  fin_cases t <;>
    norm_num [localDelta,localX,xActual,ownerIndex_occurrence,xOwner,slotLabel,
      labels,deltaTable,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove]

theorem strictly_flat_unique (t : Cell) : localDelta t<0 ↔ t=0 := by
  rw [localDelta_table]
  fin_cases t <;> norm_num [deltaTable]

theorem ordinary_cells (t : Cell) : 0<localDelta t ↔ t≠0 := by
  rw [localDelta_table]
  fin_cases t <;> norm_num [deltaTable]

theorem ordinary_owner_coverage (e : Owner) :
    ∃ t : Cell,∃ j : Fin 6,0<localDelta t ∧ slotLabel (t,j)=e := by
  fin_cases e
  · exact ⟨3,0,(ordinary_cells 3).2 (by decide),rfl⟩
  · exact ⟨1,1,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨1,2,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨1,3,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨1,4,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨1,5,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨1,0,(ordinary_cells 1).2 (by decide),rfl⟩
  · exact ⟨3,3,(ordinary_cells 3).2 (by decide),rfl⟩

/-- Exact scalar leakage fraction comparison, the algebraic component
of the written simultaneous-owner angle barrier. -/
theorem leakage_ratio (u v y : ℝ) (hu : 2<u) (hv : 0<v) (hy : 0<y) :
    y^2*(u+2)/(u*(v+2*y^2))<(u+2)/(2*u) ∧ (u+2)/(2*u)<1 := by
  have hp : 0<u := by linarith
  have hq : 0<v+2*y^2 := by positivity
  have hs : 0<u+2 := by linarith
  constructor
  · apply (div_lt_div_iff₀ (mul_pos hp hq) (mul_pos (by norm_num) hp)).2
    nlinarith [mul_pos (mul_pos hp hv) hs]
  · apply (div_lt_iff₀ (mul_pos (by norm_num) hp)).2
    linarith

end
end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPCommonQuartetCarrier
