/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCellTests
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCellTests
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit affine and parity tests determine source-dependent cells and both constant permissions. Their fixed programs inspect only the grid position and the original two dimensions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPositionTests

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCellTests
set_option autoImplicit false
open Complexity KleinOctantLinearCounters KleinOctantPositionTests KleinOctantIndexedPins
open KleinOctantScheduleCell KleinOctantClauseLayout KleinOctantBlueIntervals

def neg (p : Test) := Test.cond p (.literal false) (.literal true)
def both (p q : Test) := Test.cond p q (.literal false)
def either (p q : Test) := Test.cond p (.literal true) q
def leq (a b : List Term) := neg (.lt b a)
def equ (a b : List Term) := both (leq a b) (leq b a)
private def sameBool (v : Bool) (p : Test) := if v then p else neg p

@[simp] theorem eval_neg (s : Position) (p : Test) : (neg p).eval s= !(p.eval s) := by cases h : p.eval s <;> simp [neg,Test.eval,h]
@[simp] theorem eval_both (s : Position) (p q : Test) : (both p q).eval s=(p.eval s && q.eval s) := by cases h : p.eval s <;> simp [both,Test.eval,h]
@[simp] theorem eval_either (s : Position) (p q : Test) : (either p q).eval s=(p.eval s || q.eval s) := by cases h : p.eval s <;> simp [either,Test.eval,h]
@[simp] theorem eval_leq (s : Position) (a b : List Term) : (leq a b).eval s=decide (total s a≤total s b) := by apply Bool.eq_iff_iff.mpr; simp [leq,Test.eval]
@[simp] theorem eval_equ (s : Position) (a b : List Term) : (equ a b).eval s=decide (total s a=total s b) := by
  apply Bool.eq_iff_iff.mpr
  simp [equ,le_antisymm_iff]
@[simp] private theorem eval_sameBool (s : Position) (v : Bool) (p : Test) : (sameBool v p).eval s=decide (v=p.eval s) := by
  cases v <;> simp [sameBool]

private abbrev c := Term.source Field.rows
private abbrev n := Term.source Field.vars
private abbrev r := Term.source Field.row
private abbrev x := Term.source Field.coord
private abbrev h := Term.source Field.place
private abbrev C (a : ℕ) := Term.literal a
private abbrev top := [c,c,n,n,n,n,n,n,C 6]
private abbrev edge := [r,r,n,n,C 1]

def coordinate (a : ℕ) := equ [x] [C a]
def dynamic := both (either (coordinate 10) (coordinate 70)) <|
  both (.lt [r] [c]) (both (leq [r,r] [h]) (.lt [h] [r,r,n,n]))

@[simp] theorem coordinate_ok (s : Position) (a : ℕ) : (coordinate a).eval s=decide (s.x=a) := by
  simp [coordinate,total,Term.value,Field.value]

theorem dynamic_ok (s : Position) : dynamic.eval s=decide (active s.c s.n s.r s.x s.h true) := by
  apply Bool.eq_iff_iff.mpr
  simp [dynamic,Test.eval,total,Term.value,Field.value,active]
  omega

private def samePair := Test.cond (.even [r,c])
  (both (leq [r,r,r] [h,c]) (.lt [h,c] [r,r,r,C 2]))
  (both (leq [h,c] [r,r,r]) (leq [r,r,r] [h,c,C 1]))

private def selected := Test.cond (.lt [r] [c]) (.literal false) <| Test.cond (.lt [r] [c,n,n])
  (both (.lt [h] [r,r,n,n]) samePair) (equ [h] [r,r,n,n])

private theorem selected_ok (s : Position) (low : 2*s.r≤ s.h) :
    selected.eval s=selectedAt s.c s.n (fun _ => false) s.r (s.h-2*s.r) := by
  unfold selectedAt
  by_cases orig : s.r<s.c
  · simp [selected,Test.eval,total,Term.value,Field.value,orig]
  · by_cases pair : s.r<s.c+2*s.n
    · have eq : s.r<s.c+(s.n+s.n) := by omega
      simp [selected,Test.eval,total,Term.value,Field.value,orig,pair,eq,samePair]
      split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    · have eq : ¬s.r<s.c+(s.n+s.n) := by omega
      simp [selected,Test.eval,total,Term.value,Field.value,orig,pair,eq]
      omega

private def negRow := both (leq [c] [r]) (both (.lt [r] [c,n,n]) (.even [r,c]))

private theorem negRow_ok (s : Position) : negRow.eval s=negativeRow s.c s.n s.r := by
  apply Bool.eq_iff_iff.mpr
  simp [negRow,negativeRow,Test.eval,total,Term.value,Field.value]
  omega

private def blueMask := Test.cond negRow
  (either (Test.cond (equ [r,r,r] [c]) (equ [h] [C 1]) (either (equ [h] []) (equ [h,c] [r,r,r])))
    (both (leq [r,r,r,C 2] [h,c]) (.lt [h] top))) (equ [h] top)

private theorem blue_ok (s : Position) : blueMask.eval s=blue s.c s.n s.r s.h := by
  simp only [blueMask,Test.eval,negRow_ok,blue]
  cases b : negativeRow s.c s.n s.r with
  | false =>
    have eq : total s top=height (s.c+2*s.n) (2*s.n+1) := by
      simp [total,Term.value,Field.value,height]; omega
    change (equ [h] top).eval s=decide (s.h=height (s.c+2*s.n) (2*s.n+1))
    rw [eval_equ,eq]
    simp [total,Term.value,Field.value]
  | true =>
    have cond := of_decide_eq_true b
    change s.c≤ s.r ∧ s.r<s.c+2*s.n ∧ (s.r-s.c)%2=0 at cond
    apply Bool.eq_iff_iff.mpr
    simp [negativeBit,Test.eval,total,Term.value,Field.value,height]
    split_ifs <;> simp_all <;> omega

private def pinWindow (inv v : Bool) := Test.cond (.lt [h] [r,r]) (.literal (!v)) <|
  Test.cond (.lt [h] edge)
    (either (.literal (!v)) (if inv then neg selected else selected))
    (sameBool v (if inv then equ [h] edge else equ [h] top))

private theorem window_ok (s : Position) (inv v : Bool) :
    (pinWindow inv v).eval s=window (2*s.r) (2*s.n+1) s.h
      (fun j => selectedAt s.c s.n (fun _ => false) s.r j != inv)
      (if inv then decide (s.h=2*s.r+(2*s.n+1)) else decide (s.h=height (s.c+2*s.n) (2*s.n+1))) v := by
  by_cases low : s.h<2*s.r
  · have eq : s.h<s.r+s.r := by omega
    simp [pinWindow,window,Test.eval,total,Term.value,Field.value,low,eq]
  · have eq : ¬s.h<s.r+s.r := by omega
    have topEq : s.c+(s.c+(s.n+(s.n+(s.n+(s.n+(s.n+(s.n+6)))))))=height (s.c+2*s.n) (2*s.n+1) := by unfold height; omega
    have edgeEq : s.r+(s.r+(s.n+(s.n+1)))=2*s.r+(2*s.n+1) := by omega
    cases inv <;> cases v <;>
      simp [pinWindow,window,Test.eval,total,Term.value,Field.value,low,eq,topEq,edgeEq,selected_ok s (by omega)]

private def anchors := either (both (leq [C 21] [x]) (.lt [x] [C 27])) (both (leq [C 30] [x]) (.lt [x] [C 33]))

def constantBit (v : Bool) := Test.cond (coordinate 10) (pinWindow false v) <|
  Test.cond (coordinate 70) (pinWindow true v) <| Test.cond (coordinate 11) (sameBool v blueMask) <|
  Test.cond (both (coordinate 12) (equ [r] []))
    (either (.lt [h] [n,n,C 1]) (sameBool v (either (equ [h] [n,n,C 1]) (equ [h] top)))) <|
  Test.cond anchors (sameBool v (equ [h] top)) <|
  Test.cond (both (coordinate 9) (equ [h] top)) (sameBool v negRow) (.literal true)

theorem constant_ok (s : Position) (v : Bool) :
    (constantBit v).eval s=bit s.c s.n (fun _ => false) s.r s.x s.h v := by
  have A : (anchors.eval s)=anchor s.x := by simp [anchors,anchor,Test.eval,total,Term.value,Field.value]
  have topEq : s.c+(s.c+(s.n+(s.n+(s.n+(s.n+(s.n+(s.n+6)))))))=height (s.c+2*s.n) (2*s.n+1) := by unfold height; omega
  have nEq : s.n+(s.n+1)=2*s.n+1 := by omega
  simp [constantBit,Test.eval,bit,window_ok,blue_ok,negRow_ok,total,Term.value,Field.value,topEq,nEq,A]


end D5.S3.Geometry.AngularReadouts.KleinOctantCellTests
