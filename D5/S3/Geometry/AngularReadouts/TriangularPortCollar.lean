/- GID: D5/S3/Geometry/AngularReadouts/TriangularPortCollar
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TriangularPortCollar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A triangular prism with six flat side triangles and three edge pins has a unique lift to a boundary triple determined by its oriented face value. Reversing the port reverses its signed value. -/
import Mathlib

namespace D5.S3.Geometry.AngularReadouts.TriangularPortCollar
set_option autoImplicit false
variable {A : Type*} [AddCommGroup A]

/-- Entries are directed edges ab, bc, ac, in that order. -/
abbrev Triangle (A : Type*) := Fin 3 → A

def flux (b : Triangle A) := b 0+b 1-b 2

def code (x : A) : Triangle A := ![0,0,-x]

/-- Reversing the order of all three vertices sends ab to cb and ac to ca. -/
def reverse (b : Triangle A) : Triangle A := ![-b 1,-b 0,-b 2]

theorem reversed_seam (x y : A) : code x=reverse (code (-y)) ↔ x=y := by
  have eq : reverse (code (-y))=code y := by
    funext i
    fin_cases i <;> simp [reverse,code]
  rw [eq]
  constructor
  · intro h
    exact neg_injective (congrFun h 2)
  · exact congrArg code

@[ext] structure Lift (A : Type*) where
  spoke : Fin 3 → A
  top : Triangle A
  diagonal : Triangle A

private def src : Fin 3 → Fin 3 := ![0,1,0]
private def dst : Fin 3 → Fin 3 := ![1,2,2]

/-- Each side ab, bc, ac is cut along its bottom-source to top-target diagonal. -/
def Fits (b : Triangle A) (u : Lift A) : Prop :=
  u.spoke 0=0 ∧ u.top 0=0 ∧ u.top 1=0 ∧
    ∀ j, b j + u.spoke (dst j)=u.diagonal j ∧ u.spoke (src j)+u.top j=u.diagonal j

def lift (b : Triangle A) : Lift A where
  spoke := ![0,-b 0,-(b 0+b 1)]
  top := code (flux b)
  diagonal j := b j + (![0,-b 0,-(b 0+b 1)] : Fin 3 → A) (dst j)

theorem fits_iff (b : Triangle A) (u : Lift A) : Fits b u ↔ u=lift b := by
  constructor
  · rintro ⟨h0,t0,t1,side⟩
    have e0 := (side 0).1.trans (side 0).2.symm
    have e1 := (side 1).1.trans (side 1).2.symm
    have e2 := (side 2).1.trans (side 2).2.symm
    change b 0+u.spoke 1=u.spoke 0+u.top 0 at e0
    change b 1+u.spoke 2=u.spoke 1+u.top 1 at e1
    change b 2+u.spoke 2=u.spoke 0+u.top 2 at e2
    rw [h0,t0,add_zero] at e0
    have s1 : u.spoke 1= -b 0 := eq_neg_of_add_eq_zero_right e0
    have s2 : u.spoke 2= -(b 0+b 1) := by
      rw [s1,t1,add_zero] at e1
      calc
        _ = b 1+u.spoke 2-b 1 := by abel
        _ = _ := by rw [e1]; abel
    have sp : u.spoke=(lift b).spoke := by funext j; fin_cases j <;> first | exact h0 | exact s1 | exact s2
    apply Lift.ext sp
    · funext j
      fin_cases j
      · exact t0
      · exact t1
      · change u.top 2= -(b 0+b 1-b 2)
        rw [h0,zero_add,s2] at e2
        rw [←e2]; abel
    · funext j
      exact (side j).1.symm.trans (by rw [sp]; rfl)
  · rintro rfl
    refine ⟨rfl,rfl,rfl,fun j => ⟨rfl,?_⟩⟩
    fin_cases j <;> simp [lift,code,flux,src,dst]
    abel

/-- Ordered staircase tetrahedra in the triangular prism, with the upper
    vertices numbered 3,4,5. -/
def cells : Fin 3 → Fin 4 → Fin 6 := ![![0,1,2,5],![0,1,4,5],![0,3,4,5]]

/-- The six oriented side triangles, listed by side and by lower/upper half. -/
def sideFaces (j : Fin 3) (upper : Bool) : Fin 3 → Fin 6 :=
  let a := (src j).castAdd 3
  let b := (dst j).castAdd 3
  let a' := (src j).natAdd 3
  let b' := (dst j).natAdd 3
  if upper then ![a,a',b'] else ![a,b,b']

def base : Fin 3 → Fin 6 := ![0,1,2]
def lid : Fin 3 → Fin 6 := ![3,4,5]
def incidences (f : Fin 3 → Fin 6) :=
  (Finset.univ.filter (fun c : Fin 3 × Fin 4 => (fun j : Fin 3 => cells c.1 (c.2.succAbove j))=f)).card

theorem prism_faces (f : Fin 3 → Fin 6) :
    incidences f = if f=base ∨ f=lid ∨ (∃ j h, f=sideFaces j h) then 1
      else if f=![0,1,5] ∨ f=![0,4,5] then 2 else 0 := by
  revert f
  decide +kernel

/-- The twelve oriented edges in the ordered tetrahedra. Only increasing
    pairs used by a face are read. -/
private def edge (b : Triangle A) (u : Lift A) (i j : Fin 6) : A :=
  match i.val,j.val with
  | 0,1 => b 0 | 1,2 => b 1 | 0,2 => b 2
  | 3,4 => u.top 0 | 4,5 => u.top 1 | 3,5 => u.top 2
  | 0,3 => u.spoke 0 | 1,4 => u.spoke 1 | 2,5 => u.spoke 2
  | 0,4 => u.diagonal 0 | 1,5 => u.diagonal 1 | 0,5 => u.diagonal 2
  | _,_ => 0

def faceValue (b : Triangle A) (u : Lift A) (f : Fin 3 → Fin 6) :=
  edge b u (f 0) (f 1) + edge b u (f 1) (f 2) - edge b u (f 0) (f 2)

theorem side_constraints (b : Triangle A) (u : Lift A) :
    Fits b u ↔ u.spoke 0=0 ∧ u.top 0=0 ∧ u.top 1=0 ∧ ∀ j h, faceValue b u (sideFaces j h)=0 := by
  unfold Fits
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro j
  rw [Bool.forall_bool]
  fin_cases j <;> simp only [faceValue,sideFaces,edge,src,dst] <;>
    exact and_congr sub_eq_zero.symm sub_eq_zero.symm

theorem tetra_faces (b : Triangle A) (u : Lift A) (c : Fin 3) :
    let F := fun k : Fin 4 => faceValue b u (fun j => cells c (k.succAbove j))
    F 0-F 1+F 2-F 3=0 := by
  let d (i j : Fin 4) := edge b u (cells c i) (cells c j)
  change (d 1 2+d 2 3-d 1 3)-(d 0 2+d 2 3-d 0 3)+(d 0 1+d 1 3-d 0 3)-(d 0 1+d 1 2-d 0 2)=0
  abel

end D5.S3.Geometry.AngularReadouts.TriangularPortCollar
