/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeTwentyTwo
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeTwentyTwo
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Actual 22-cell minimum-six pairing, quotient degree and good-spoke incidence certificate. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeFinite
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeTwentyTwo
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

abbrev Cell := Fin 22
abbrev Owner := Fin 9

/-- Literal whole-face mates, same face label and identity face slots. -/
def mate (t : Cell) (f : Fin 4) : Cell :=
  ((#[#[11,12,15,17],#[12,13,19,15],#[13,11,18,19],#[14,19,11,21],#[15,18,14,13],#[16,20,12,11],#[17,14,20,16],#[18,21,17,14],#[19,16,21,18],#[20,15,16,12],#[21,17,13,20],#[0,2,3,5],#[1,0,5,9],#[2,1,10,4],#[3,6,4,7],#[4,9,0,1],#[5,8,9,6],#[6,10,7,0],#[7,4,2,8],#[8,3,1,2],#[9,5,6,10],#[10,7,8,3]] : Array (Array (Cell))).getD t.val #[]).getD f.val 0

def pairing : Pairing Cell where
  p := fun o=>(mate o.1 o.2,o.2)
  involutive := by
    rintro ⟨t,f⟩
    fin_cases f <;> revert t <;> decide
  fixedPointFree := by
    rintro ⟨t,f⟩
    fin_cases f <;> revert t <;> decide
  sigma := fun _=>Equiv.refl _
  compatible := by intros; rfl

def labels (t : Cell) (j : Fin 6) : Owner :=
  ((#[#[0,1,2,3,4,5],#[0,1,2,3,6,7],#[0,1,2,3,6,7],#[0,1,2,8,4,7],#[0,1,2,8,4,7],#[0,1,2,8,6,5],#[0,1,2,8,6,5],#[0,1,2,8,6,7],#[0,1,2,8,6,7],#[0,1,2,8,6,7],#[0,1,2,8,6,7],#[0,1,2,3,4,5],#[0,1,2,3,6,7],#[0,1,2,3,6,7],#[0,1,2,8,4,7],#[0,1,2,8,4,7],#[0,1,2,8,6,5],#[0,1,2,8,6,5],#[0,1,2,8,6,7],#[0,1,2,8,6,7],#[0,1,2,8,6,7],#[0,1,2,8,6,7]] : Array (Array (Owner))).getD t.val #[]).getD j.val 0
def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner→Occurrence Cell :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(3,3)]

/-- Each literal face slot preserves the declared owner label. -/
theorem label_mate (i : Slot Cell) :
    slotLabel (edge i)=slotLabel (edge (J pairing i)) := by
  rcases i with ⟨⟨t,f⟩,r⟩
  fin_cases f <;> fin_cases r <;> revert t <;> decide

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
def hopFace (t : Cell) (j : Fin 6) : Fin 4 :=
  ((#[#[2,1,1,0,0,0],#[3,3,1,0,0,0],#[3,1,2,1,0,0],#[3,1,2,0,2,3],#[2,3,2,1,0,0],#[3,1,2,0,2,3],#[2,3,2,1,2,0],#[2,1,1,1,2,3],#[3,3,1,0,0,0],#[2,3,1,0,2,3],#[2,1,1,1,0,3],#[2,3,1,0,0,0],#[2,1,1,1,0,0],#[3,1,2,0,2,3],#[3,1,1,0,0,0],#[2,1,2,1,2,3],#[3,1,2,1,0,0],#[3,3,2,0,0,3],#[2,1,1,0,2,3],#[2,3,1,1,2,3],#[3,3,1,1,0,0],#[2,3,2,0,2,0]] : Array (Array (Fin 4))).getD t.val #[]).getD j.val 0
def hopSlot (t : Cell) (j : Fin 6) : Fin 3 :=
  ((#[#[2,2,1,0,1,2],#[2,1,1,0,1,2],#[2,2,1,0,1,2],#[2,2,1,0,0,0],#[2,1,1,0,1,2],#[2,2,1,0,0,0],#[2,1,1,0,0,2],#[2,2,1,0,0,0],#[2,1,1,0,1,2],#[2,1,1,0,0,0],#[2,2,1,0,1,0],#[2,1,1,0,1,2],#[2,2,1,0,1,2],#[2,2,1,0,0,0],#[2,2,1,0,1,2],#[2,2,1,0,0,0],#[2,2,1,0,1,2],#[2,1,1,0,1,0],#[2,2,1,0,0,0],#[2,1,1,0,0,0],#[2,1,1,0,1,2],#[2,1,1,0,0,2]] : Array (Array (Fin 3))).getD t.val #[]).getD j.val 0
def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)

theorem hop_edge (o : Occurrence Cell) : edge (hop o)=o := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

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

/-- The finite rank certificate decreases by one along every nontrivial owner hop. -/
def routeRank (t : Cell) (j : Fin 6) : ℕ :=
  ((#[#[0,0,0,0,0,0],#[2,4,10,2,0,0],#[4,6,8,2,6,4],#[8,8,10,0,2,6],#[4,6,6,8,2,2],#[10,4,2,4,2,2],#[8,10,4,2,6,2],#[2,10,6,6,8,8],#[6,8,4,2,2,6],#[10,2,2,6,4,2],#[6,2,8,4,4,4],#[9,5,9,1,1,1],#[11,1,1,1,1,1],#[5,5,9,3,5,3],#[3,11,5,1,3,7],#[1,3,1,7,1,1],#[9,9,3,3,3,3],#[1,1,7,3,7,1],#[5,7,7,7,7,7],#[3,7,11,1,1,5],#[7,3,3,5,5,3],#[7,9,5,5,3,5]] : Array (Array (ℕ))).getD t.val #[]).getD j.val 0

def rankOf (o : Occurrence Cell) : ℕ := routeRank o.1 o.2

theorem rank_zero_iff (o : Occurrence Cell) :
    rankOf o=0 ↔ o=representative (slotLabel o) := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem rank_next (o : Occurrence Cell) :
    o≠representative (slotLabel o) → rankOf (next o)+1=rankOf o := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem rank_bound (o : Occurrence Cell) : rankOf o≤11 := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem next_label (o : Occurrence Cell) : slotLabel (next o)=slotLabel o :=
  (congrArg ownerIndex (next_preserves_owner o)).symm

theorem walk_reaches (n : ℕ) (o : Occurrence Cell) (h : rankOf o≤n) :
    walk n o=representative (slotLabel o) := by
  induction n generalizing o with
  | zero =>
    have hz : rankOf o=0 := by omega
    exact (rank_zero_iff o).mp hz
  | succ n ih =>
    have hl : rankOf (next o)≤n := by
      by_cases ho : o=representative (slotLabel o)
      · have hz := (rank_zero_iff o).mpr ho
        have hn : next o=o := ite_eq_left ho
        rw [hn,hz]
        omega
      · have hd := rank_next o ho
        omega
    calc
      walk (n+1) o = walk n (next o) := rfl
      _ = representative (slotLabel (next o)) := ih (next o) hl
      _ = representative (slotLabel o) := congrArg representative (next_label o)

/-- Every occurrence reaches its representative in the certified finite bound. -/
theorem walk_to_rep (o : Occurrence Cell) :
    walk 11 o=representative (slotLabel o) :=
  walk_reaches 11 o (rank_bound o)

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
    rw [←walk_to_rep o]
    exact (walk_preserves_owner 11 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (o : Occurrence Cell) :
    actualOwnerEquiv (P pairing o)=slotLabel o := rfl

/-- Exact owner occurrence degree, computed on all 132 local slots. -/
def degree (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=>slotLabel o=e).card

theorem degree_table (e : Owner) :
    degree e=(![22,22,22,6,6,6,16,16,16] : Owner→ℕ) e := by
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
    actualDegree e=(![22,22,22,6,6,6,16,16,16] : Owner→ℕ) e := by
  classical
  rw [←degree_table]
  unfold actualDegree degree
  apply congrArg Finset.card
  ext o
  simp [same_owner_iff,slotLabel_rep]

open D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeFinite

def continuation : Finset Owner := {0,1,2,6,7,8}

theorem good_double_table (e : Owner) :
    goodDouble slotLabel continuation e=(![32,32,32,10,10,10,24,24,24] : Owner→ℕ) e := by
  fin_cases e <;> decide

theorem literal_good_spoke_conditions (e : Owner) :
    6≤actualDegree e ∧ 10≤goodDouble slotLabel continuation e ∧
    (e∈continuation → 22≤goodDouble slotLabel continuation e) := by
  rw [actual_degree_table,good_double_table]
  fin_cases e <;> decide

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeTwentyTwo
