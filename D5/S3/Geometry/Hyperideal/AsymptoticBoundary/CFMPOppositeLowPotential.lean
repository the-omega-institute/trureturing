/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPOppositeLowPotential
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPOppositeLowPotential
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Actual opposite-low face incidence and exact reusable high12 potential and rational turn bounds. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPOppositeLowPotential
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

def oppositeSlot (j : Fin 6) : Fin 6 := Fin.ofNat 6 (j.val+3)

theorem face_edges_distinct (f : Fin 4) (r s : Fin 3) :
    r ≠ s → faceEdge f r ≠ faceEdge f s := by
  fin_cases f <;> fin_cases r <;> fin_cases s <;> decide

/-- Distinct edges of an actual triangular face are never opposite. -/
theorem face_edges_not_opposite (f : Fin 4) (r s : Fin 3) :
    oppositeSlot (faceEdge f r) ≠ faceEdge f s := by
  fin_cases f <;> fin_cases r <;> fin_cases s <;> decide

variable {T : Type*}

def OppositeLow (q : Pairing T) (low : GlobalEdge q → Prop) : Prop :=
  ∀ (t : T) (i j : Fin 6), i ≠ j →
    low (P q (t,i)) → low (P q (t,j)) → oppositeSlot i=j

/-- Under the physical opposite-occurrence condition only the selected
low edge can be low in its actual face. -/
theorem other_face_edge_high (q : Pairing T) (low : GlobalEdge q → Prop)
    (h : OppositeLow q low) (i : Slot T) (s : Fin 3)
    (hs : s ≠ i.2) (hl : low (P q (edge i))) :
    ¬ low (P q (edge (i.1,s))) := by
  intro hother
  have hd := face_edges_distinct i.1.2 i.2 s (Ne.symm hs)
  have hop := h i.1.1 (faceEdge i.1.2 i.2) (faceEdge i.1.2 s) hd hl hother
  exact face_edges_not_opposite i.1.2 i.2 s hop

/-- At most one physical slot in a triangular model face is low. -/
theorem face_low_unique (q : Pairing T) (low : GlobalEdge q → Prop)
    (h : OppositeLow q low) (c : Corner T) (r s : Fin 3)
    (hr : low (P q (edge (c,r)))) (hs : low (P q (edge (c,s)))) : r=s := by
  by_contra hn
  exact other_face_edge_high q low h (c,r) s (Ne.symm hn) hr hs

def edgeIndex (u v : Fin 4) : Fin 6 :=
  if (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) then 0
  else if (u=0 ∧ v=2) ∨ (u=2 ∧ v=0) then 1
  else if (u=0 ∧ v=3) ∨ (u=3 ∧ v=0) then 2
  else if (u=2 ∧ v=3) ∨ (u=3 ∧ v=2) then 3
  else if (u=1 ∧ v=3) ∨ (u=3 ∧ v=1) then 4 else 5

def apexChildOne (f : Fin 4) (r : Fin 3) : Fin 6 :=
  edgeIndex f (endpoints (faceEdge f r)).1

def apexChildTwo (f : Fin 4) (r : Fin 3) : Fin 6 :=
  edgeIndex f (endpoints (faceEdge f r)).2

/-- In the attached tetrahedron the two edges to the omitted face
vertex are adjacent, not opposite, to the selected physical face edge. -/
theorem apex_children_adjacent (f : Fin 4) (r : Fin 3) :
    faceEdge f r ≠ apexChildOne f r ∧
    oppositeSlot (faceEdge f r) ≠ apexChildOne f r ∧
    faceEdge f r ≠ apexChildTwo f r ∧
    oppositeSlot (faceEdge f r) ≠ apexChildTwo f r := by
  fin_cases f <;> fin_cases r <;> decide

private theorem pair_owner_eq (q : Pairing T) (i : Slot T) :
    P q (edge i)=P q (edge (J q i)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨i,rfl,rfl⟩)

/-- A low selected route has two high child edge occurrences in its
actual attached tetrahedron after crossing the paired face. -/
theorem paired_apex_children_high (q : Pairing T) (low : GlobalEdge q → Prop)
    (h : OppositeLow q low) (i : Slot T) (hl : low (P q (edge i))) :
    ¬ low (P q ((J q i).1.1,apexChildOne (J q i).1.2 (J q i).2)) ∧
    ¬ low (P q ((J q i).1.1,apexChildTwo (J q i).1.2 (J q i).2)) := by
  have hl' : low (P q (edge (J q i))) := pair_owner_eq q i ▸ hl
  obtain ⟨h11,h12,h21,h22⟩ := apex_children_adjacent (J q i).1.2 (J q i).2
  constructor
  · intro hn
    exact h12 (h (J q i).1.1 (faceEdge (J q i).1.2 (J q i).2)
      (apexChildOne (J q i).1.2 (J q i).2) h11 hl' hn)
  · intro hn
    exact h22 (h (J q i).1.1 (faceEdge (J q i).1.2 (J q i).2)
      (apexChildTwo (J q i).1.2 (J q i).2) h21 hl' hn)

def highTwo : ℚ := 257/1000
def highThree : ℚ := 3/10
def lowTwo : ℚ := 533/1000
def lowThree : ℚ := 82/100
def etaRatio : ℚ := 1/100
def lowApexWeight : ℚ := 1+2*etaRatio+2*(1+etaRatio)*highThree

theorem coupled_potential_slacks :
    (9/7000:ℚ) ≤ highTwo-(1+highTwo+lowTwo)/7 ∧
    (9/7000:ℚ) ≤ highThree-(1+highTwo+lowTwo)/6 ∧
    (9/7000:ℚ) ≤ lowTwo-(1/(1/(1+2*highTwo)+2/lowApexWeight)) ∧
    (9/7000:ℚ) ≤ lowThree-lowApexWeight/2 := by
  norm_num [highTwo,highThree,lowTwo,lowThree,lowApexWeight,etaRatio]

/-- The high current-two witness extends to every larger option count. -/
theorem high_two_count (n : ℕ) (hn : 7 ≤ n) :
    (1+highTwo+lowTwo)/(n:ℚ) < highTwo := by
  have hnq : (7:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ)<n := by linarith
  apply (div_lt_iff₀ hp).2
  have hh : 0 ≤ highTwo := by norm_num [highTwo]
  calc
    1+highTwo+lowTwo < highTwo*7 := by norm_num [highTwo,lowTwo]
    _ ≤ highTwo*(n:ℚ) := mul_le_mul_of_nonneg_left hnq hh

/-- The high current-three witness extends to every larger option count. -/
theorem high_three_count (n : ℕ) (hn : 6 ≤ n) :
    (1+highTwo+lowTwo)/(n:ℚ) < highThree := by
  have hnq : (6:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ)<n := by linarith
  apply (div_lt_iff₀ hp).2
  have hh : 0 ≤ highThree := by norm_num [highThree]
  calc
    1+highTwo+lowTwo < highThree*6 := by norm_num [highTwo,highThree,lowTwo]
    _ ≤ highThree*(n:ℚ) := mul_le_mul_of_nonneg_left hnq hh

def kappa (x : ℚ) : ℚ := 1+x^2/(6*(1-x^2))

/-- Six explicitly retained entropy series terms and the geometric
rational tail, interpreted as an analytic upper only in the written proof. -/
def entropyUpper (x : ℚ) : ℚ :=
  x^2/2+x^4/12+x^6/30+x^8/56+x^10/90+x^12/132+
    x^14/(182*(1-x^2))

def atanUpper (x : ℚ) : ℚ :=
  x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15+
    x^17/17-x^19/19+x^21/21

def kUpper (x : ℚ) : ℚ :=
  let r:=x^2/(2+x^2)
  x*atanUpper x-(r+r^3/3+r^5/5+r^7/7+r^9/9+r^11/11)

def lowQ : ℚ := 51/100
def lowM : ℚ := 3/100
def lowLambda : ℚ := 9/20
def lowCR : ℚ := 2*kappa (3*lowM/lowLambda)/lowLambda
def lowCA : ℚ := 2/(1-lowLambda)
def lowR1 : ℚ := 2*(2*(2/25:ℚ)^2+4*(21/100:ℚ)^2)/7
def lowPR : ℚ := lowR1*(highTwo+lowTwo)
def lowAq : ℚ :=
  max (2*kUpper lowQ+lowCA*lowQ^2*highTwo)
      ((2+lowCA*(highTwo+lowTwo))*lowQ^2/8)

def lowTurnUpper : ℚ :=
  (lowAq+2*kappa (2*lowM)*lowR1+lowCR*lowPR+
   2*((27/100:ℚ)*entropyUpper (16/27)+(73/100:ℚ)*kUpper (51/73))+
     4*entropyUpper (21/50))/lowQ

def highLambda : ℚ := 11/20
def highCR : ℚ := 2*kappa ((3/10:ℚ)/highLambda)/highLambda
def highCA : ℚ := 2/(1-highLambda)
def highR1 : ℚ := (1/10)*(1+1/7)
def highPR : ℚ := (1/10)*(2*highTwo+(highTwo+lowTwo)/7)
def highAngular : ℚ :=
  max (1+highCA*highTwo) ((2+highCA*(highTwo+lowTwo))/8)
def highB : ℚ :=
  2*kappa (1/5)*(1/10+highR1)+highCR*highPR
def highTurnSquare : ℚ := 4*(1+highAngular)*highB

theorem high_private_pair_comparison :
    (highTwo+lowTwo)/7 ≤ 2*highTwo := by norm_num [highTwo,lowTwo]

theorem high_turn_square_lt_nine : highTurnSquare < 9 := by
  norm_num [highTurnSquare,highAngular,highB,highR1,highPR,highCR,highCA,
    highLambda,kappa,highTwo,lowTwo,max_def]

/-- The finite rational expression is strictly below 157/50.
The analytic interpretation as a turn upper is the separately reviewed
geometric proof; this theorem is the exact rational arithmetic component. -/
theorem low_turn_upper_lt : lowTurnUpper < 157/50 := by
  norm_num [lowTurnUpper,lowAq,lowCR,lowCA,lowR1,lowPR,lowQ,lowM,lowLambda,
    kappa,highTwo,lowTwo,entropyUpper,kUpper,atanUpper,max_def]

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPOppositeLowPotential
