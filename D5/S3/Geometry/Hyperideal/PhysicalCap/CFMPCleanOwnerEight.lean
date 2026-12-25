/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight
   mirror-E: none(waiver:literal-clean-owner-geometry)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight.literal_clean_owner_geometry; instance=D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight.actualClean; result=D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight.literal_clean_owner_geometry
   digest: Exact literal physical local geometry and genuine-star supplier for eight independent owner variables. -/

/- Literal 160-cell clean-owner physical geometry. The finite shape and
   incidence checks are consumed in the symbolic local Gram and signed
   face-numerator identities and the exact no-high/single-high owner
   witnesses. Global co-volume geometry and maximum-set search remain
   separate written mathematics. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalCorner
import Mathlib.Tactic

namespace CFMPCleanOwnerEight
open CFMPMixedSplice CFMPPhysicalCorner

abbrev OwnerKey := Nat × Nat × Nat

/-- Actual chosen owner keys of the eight-axis clean family. -/
def highKeys : List OwnerKey :=
  [(0,1,0),(0,2,8),(0,2,42),(0,2,48),(1,3,42),(2,3,0),(2,3,7),(2,3,40)]

private def isHigh (k : OwnerKey) : Bool := highKeys.contains k
private def otherKey (t i j : Nat) : OwnerKey :=
  let (k,l) := compPair i j
  key k l t

/-- Six actual physical owner readouts in the original face-pair order. -/
def ownerWord (t : Fin 160) (e : Fin 6) : Fin 6 → OwnerKey :=
  let (u,v) := pairs[e.val]!
  let (c,d) := compPair u v
  ![key u v t.val, key c d t.val,
    otherKey t.val c u, otherKey t.val d u,
    otherKey t.val c v, otherKey t.val d v]

private def oppositeIndex : Fin 6 → Fin 6 := ![1,0,5,4,3,2]
private def emptyMask : Fin 6 → Bool := fun _ => false
private def singleMask (i : Fin 6) : Fin 6 → Bool := fun j => j==i
private def doubleMask (i : Fin 6) : Fin 6 → Bool :=
  fun j => j==i || j==oppositeIndex i
private def mask (t : Fin 160) (e : Fin 6) : Fin 6 → Bool :=
  fun j => isHigh (ownerWord t e j)
private def cleanMask (b : Fin 6 → Bool) : Prop :=
  b=emptyMask ∨ (∃ i : Fin 6, b=singleMask i) ∨
    (∃ i : Fin 6, b=doubleMask i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
private theorem actualClean (t : Fin 160) :
    ∀ e : Fin 6, cleanMask (mask t e) := by
  fin_cases t <;> unfold cleanMask <;> decide

/-- Protected local physical formulas applied to an actual ordered
six-length readout, without redefining their polynomials. -/
def gramValue (v : Fin 6 → ℝ) : ℝ :=
  gramMinus (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
def faceValues (v : Fin 6 → ℝ) : ℝ × ℝ × ℝ :=
  (linkQ (v 0) (v 2) (v 3),linkQ (v 0) (v 4) (v 5),
   linP (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
private def Q (C : ℝ) : ℝ := (C+1)*(C+7)

/-- All six signed physical cosine numerator cases in each allowed
local shape, for arbitrary independent length values on high owners. -/
def localGeometry (b : Fin 6 → Bool) (v : Fin 6 → ℝ) : Prop :=
  let (q1,q2,N) := faceValues v
  (b=emptyMask ∧ gramValue v=135 ∧ q1=27 ∧ q2=27 ∧ N=18) ∨
  (∃ i : Fin 6, b=singleMask i ∧
    let C := v i
    gramValue v=3*(17-C)*(C+1) ∧
    (if i=0 then q1=Q C ∧ q2=Q C ∧ N= -2*(C-5)*(C+1)
     else if i=1 then q1=27 ∧ q2=27 ∧ N=24-3*C
     else N=6*(C+1))) ∨
  (∃ i : Fin 6, b=doubleMask i ∧
    let C := v i
    let D := v (oppositeIndex i)
    let F := 16-(C-1)*(D-1)
    gramValue v=(C+1)*(D+1)*F ∧
    (if i=0 then q1=Q C ∧ q2=Q C ∧ N+q1=(C+1)*F
     else if i=1 then q1=Q D ∧ q2=Q D ∧ N+q1=(D+1)*F
     else q1*q2=Q C*Q D ∧ N=2*(C+1)*(D+1)))

private theorem localFromClean (b : Fin 6 → Bool) (v : Fin 6 → ℝ)
    (hc : cleanMask b) (hlow : ∀ j, b j=false → v j=2) :
    localGeometry b v := by
  rcases hc with h | ⟨i,h⟩ | ⟨i,h⟩
  · have hv : v=(fun _ => 2) := by
      funext j
      apply hlow
      rw [h]
      rfl
    rw [hv,h]
    left
    norm_num [localGeometry,gramValue,faceValues,gramMinus,linkQ,linP]
  · have hv : ∀ j, v j = if j=i then v i else 2 := by
      intro j
      by_cases hj : j=i
      · simp [hj]
      · rw [if_neg hj]
        apply hlow
        rw [h]
        simp [singleMask,hj]
    let C := v i
    have he : v=(fun j => if j=i then C else 2) := funext hv
    unfold localGeometry
    right
    left
    refine ⟨i,h,?_⟩
    rw [he]
    fin_cases i <;> norm_num [oppositeIndex,gramValue,faceValues,gramMinus,linkQ,linP,Q] <;>
      (repeat' apply And.intro) <;> ring
  · let C := v i
    let D := v (oppositeIndex i)
    have hv : ∀ j, v j = if j=i then C else if j=oppositeIndex i then D else 2 := by
      intro j
      by_cases hj : j=i
      · simp [hj,C]
      · by_cases hk : j=oppositeIndex i
        · rw [if_neg hj,if_pos hk,hk] <;> rfl
        · rw [if_neg hj,if_neg hk]
          apply hlow
          rw [h]
          simp [doubleMask,hj,hk]
    have he : v=(fun j => if j=i then C else if j=oppositeIndex i then D else 2) := funext hv
    unfold localGeometry
    right
    right
    refine ⟨i,h,?_⟩
    rw [he]
    fin_cases i <;> norm_num [oppositeIndex,gramValue,faceValues,gramMinus,linkQ,linP,Q] <;>
      (repeat' apply And.intro) <;> ring

/-- Canonical existing orbit-row key, computed from the protected source. -/
def literalOwnerKey (i : Fin 25) : OwnerKey :=
  let (a,b,r) := orbitRows[i.val]!
  (a,b,r.foldl min 80)

private def witness : Fin 25 → Fin 160 × Fin 6 :=
  ![(1,0),(3,0),(3,1),(8,1),(59,1),(48,1),(3,2),(9,2),(12,2),
    (43,2),(52,2),(10,3),(3,3),(50,3),(41,3),(3,4),(4,4),(10,4),
    (41,4),(53,4),(5,5),(3,5),(7,5),(40,5),(41,5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem actualWitness (i : Fin 25) :
    let (t,e) := witness i
    ownerWord t e 0=literalOwnerKey i ∧
    (if isHigh (literalOwnerKey i) then mask t e=singleMask 0
      else mask t e=emptyMask) := by
  fin_cases i <;> decide

/-- Complete actual clean-family local classifier and genuine-star
supplier on arbitrary independent real values at the eight owner keys.
The low owner values are fixed2. Each actual owner has a cell with
the appropriate exact local Gram and signed face numerator formulas.
Global convexity and the full generalized metric fibers are separate. -/
theorem literal_clean_owner_geometry (L : OwnerKey → ℝ)
    (hlow : ∀ k, isHigh k=false → L k=2) :
    (∀ t : Fin 160, ∀ e : Fin 6,
      localGeometry (mask t e) (fun j => L (ownerWord t e j))) ∧
    (∀ i : Fin 25, ∃ (t : Fin 160) (e : Fin 6),
      ownerWord t e 0=literalOwnerKey i ∧
      let v : Fin 6 → ℝ := fun j => L (ownerWord t e j)
      let C := L (literalOwnerKey i)
      (if isHigh (literalOwnerKey i) then
        gramValue v=3*(17-C)*(C+1) ∧
        faceValues v=(Q C,Q C,-2*(C-5)*(C+1))
      else gramValue v=135 ∧ faceValues v=(27,27,18))) := by
  constructor
  · intro t e
    apply localFromClean _ _ (actualClean t e)
    intro j hj
    exact hlow _ hj
  · intro i
    have hw := actualWitness i
    rcases h : witness i with ⟨t,e⟩
    rw [h] at hw
    dsimp only at hw
    refine ⟨t,e,hw.1,?_⟩
    dsimp only
    cases hb : isHigh (literalOwnerKey i)
    · have hm : mask t e=emptyMask := by simpa [hb] using hw.2
      have hv : (fun j => L (ownerWord t e j))=(fun _ => 2) := by
        funext j
        apply hlow
        change mask t e j=false
        rw [hm]
        rfl
      simp only [hb,Bool.false_eq_true,if_false]
      rw [hv]
      norm_num [gramValue,faceValues,gramMinus,linkQ,linP]
    · have hm : mask t e=singleMask 0 := by simpa [hb] using hw.2
      have hv : (fun j => L (ownerWord t e j))=
          (fun j => if j=0 then L (literalOwnerKey i) else 2) := by
        funext j
        by_cases hj : j=0
        · rw [if_pos hj,hj,hw.1]
        · rw [if_neg hj]
          apply hlow
          change mask t e j=false
          rw [hm]
          simp [singleMask,hj]
      simp only [hb,if_true]
      rw [hv]
      norm_num [gramValue,faceValues,gramMinus,linkQ,linP,Q] <;>
        (repeat' apply And.intro) <;> ring

#print axioms literal_clean_owner_geometry
end CFMPCleanOwnerEight
