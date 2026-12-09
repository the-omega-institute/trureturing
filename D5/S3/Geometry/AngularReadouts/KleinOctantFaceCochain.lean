/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFaceCochain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFaceCochain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the eight spherical triangles of the reflected two-by-two square, the signed edge-to-face map has four free edge coordinates and one horizontal period whose double is the total face sum. -/
import Mathlib

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFaceCochain

set_option autoImplicit false
variable {A : Type*} [AddCommGroup A]

abbrev Grid (A : Type*) := Bool → Bool → A

@[ext] structure Edges (A : Type*) where
  horizontal : Grid A
  vertical : Grid A
  diagonal : Grid A

@[ext] structure Faces (A : Type*) where
  lower : Grid A
  upper : Grid A

/-- Both triangles are oriented counterclockwise before taking the quotient.
    At the top seam the edge points left and its column is reflected. -/
def measure (e : Edges A) : Faces A where
  lower x y := e.horizontal x y + e.vertical (!x) y - e.diagonal x y
  upper x y := e.diagonal x y - (if y then -e.horizontal (!x) false else e.horizontal x true) - e.vertical x y

def square (f : Faces A) (x y : Bool) := f.lower x y + f.upper x y

def total (f : Faces A) := square f false false + square f true false + square f false true + square f true true

def period (e : Edges A) := e.horizontal false false + e.horizontal true false

theorem total_measure (e : Edges A) : total (measure e)=period e+period e := by
  simp only [total,square,measure,period,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true]
  abel

/-- Four freely chosen edges: bottom-left horizontal, bottom-left vertical,
    top-left vertical and bottom-right vertical. -/
abbrev Frame (A : Type*) := Fin 4 → A

def frame (e : Edges A) : Frame A :=
  ![e.horizontal false false,e.vertical false false,e.vertical false true,e.vertical true false]

private def topLeft (f : Faces A) (u : Frame A) := u 0 + u 3 - u 1 - square f false false

private def horizontal (f : Faces A) (u : Frame A) (t : A) : Grid A
  | false,false => u 0
  | true,false => t-u 0
  | false,true => topLeft f u
  | true,true => (t-u 0)+u 1-u 3-square f true false

private def vertical (f : Faces A) (u : Frame A) (t : A) : Grid A
  | false,false => u 1
  | false,true => u 2
  | true,false => u 3
  | true,true => square f false true-topLeft f u-(t-u 0)+u 2

def reconstruct (f : Faces A) (u : Frame A) (t : A) : Edges A where
  horizontal := horizontal f u t
  vertical := vertical f u t
  diagonal x y := horizontal f u t x y + vertical f u t (!x) y - f.lower x y

theorem frame_reconstruct (f : Faces A) (u : Frame A) (t : A) : frame (reconstruct f u t)=u := by
  funext i
  fin_cases i <;> rfl

theorem period_reconstruct (f : Faces A) (u : Frame A) (t : A) : period (reconstruct f u t)=t := by
  change u 0 + (t-u 0)=t
  abel

theorem measure_reconstruct (f : Faces A) (u : Frame A) (t : A) (h : total f=t+t) :
    measure (reconstruct f u t)=f := by
  apply Faces.ext <;> funext x y
  · simp [measure,reconstruct]
  · cases x <;> cases y <;> simp [measure,reconstruct,horizontal,vertical,topLeft,square]
    all_goals try (solve | abel)
    calc
      _ = (t+t)-total f+f.upper true true := by unfold total square; abel
      _ = _ := by rw [h,sub_self,zero_add]

theorem reconstruct_measure (e : Edges A) : reconstruct (measure e) (frame e) (period e)=e := by
  apply Edges.ext <;> funext x y <;> cases x <;> cases y <;>
    simp [reconstruct,measure,frame,period,topLeft,horizontal,vertical,square] <;> abel

def fiberEquiv (f : Faces A) :
    {e : Edges A // measure e=f} ≃ Frame A × {t : A // total f=t+t} where
  toFun e := (frame e.val,⟨period e.val,(congrArg total e.property.symm).trans (total_measure e.val)⟩)
  invFun x := ⟨reconstruct f x.1 x.2.val,measure_reconstruct f x.1 x.2.val x.2.property⟩
  left_inv e := Subtype.ext ((congrArg (fun g => reconstruct g (frame e.val) (period e.val)) e.property.symm).trans (reconstruct_measure e.val))
  right_inv _ := Prod.ext (frame_reconstruct ..) (Subtype.ext (period_reconstruct ..))

def Pinned (e : Edges A) : Prop := frame e=0 ∧ period e=0

theorem pinned_iff (f : Faces A) (e : Edges A) :
    measure e=f ∧ Pinned e ↔ total f=0 ∧ e=reconstruct f 0 0 := by
  constructor
  · rintro ⟨eq,u,t⟩
    exact ⟨by rw [←eq,total_measure,t,add_zero],by rw [←eq,←u,←t,reconstruct_measure]⟩
  · rintro ⟨sum,rfl⟩
    exact ⟨measure_reconstruct _ _ _ (by simpa using sum),frame_reconstruct ..,period_reconstruct ..⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantFaceCochain
