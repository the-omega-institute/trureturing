/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantExactOne
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantExactOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four Boolean face observations on the signed eight-triangle Klein mesh, with fixed edge pins modulo four, admit exactly the one-hot states. A triangular collar makes all three exposed edge values canonical with a unique extension. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFaceCochain
import D5.S3.Geometry.AngularReadouts.TriangularPortCollar

namespace D5.S3.Geometry.AngularReadouts.KleinOctantExactOne
open KleinOctantFaceCochain TriangularPortCollar
set_option autoImplicit false
abbrev Site := Bool × Bool

def signed {A : Type*} [Neg A] (opposite : Bool) (x : A) := if opposite then -x else x

def pattern {A : Type*} [AddCommGroup A] [One A] (opposite : Bool) (bits : Site → Bool) : Faces A where
  lower x y := signed opposite (if bits (x,y) then 1 else 0)
  upper x y := signed opposite (if x || y then 0 else -1)

def count (bits : Site → Bool) := (Finset.univ.filter (fun i => bits i=true)).card

theorem four_criterion (opposite : Bool) (bits : Site → Bool) :
    total (pattern (A:=ZMod 4) opposite bits)=0 ↔ count bits=1 := by
  revert opposite bits
  decide +kernel

theorem binary_criterion (bits : Site → Bool) :
    total (pattern (A:=ZMod 2) false bits)=0 ↔ count bits=1 ∨ count bits=3 := by
  revert bits
  decide +kernel

def lowerEdges {A : Type*} (e : Edges A) (i : Site) : Triangle A :=
  ![e.horizontal i.1 i.2,e.vertical (!i.1) i.2,e.diagonal i.1 i.2]

structure State where
  core : Edges (ZMod 4)
  collars : Site → Lift (ZMod 4)

def Valid (opposite : Bool) (bits : Site → Bool) (u : State) : Prop :=
  measure u.core=pattern opposite bits ∧ Pinned u.core ∧ ∀ i, Fits (lowerEdges u.core i) (u.collars i)

def canonical (opposite : Bool) (bits : Site → Bool) : State :=
  let e := reconstruct (pattern opposite bits) 0 0
  ⟨e,fun i => lift (lowerEdges e i)⟩

theorem valid_iff (opposite : Bool) (bits : Site → Bool) (u : State) :
    Valid opposite bits u ↔ count bits=1 ∧ u=canonical opposite bits := by
  cases u with
  | mk e cs =>
    change (_ ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨face,pin,side⟩
      obtain ⟨sum,eq⟩ := (pinned_iff _ e).mp ⟨face,pin⟩
      have he : cs=fun i => lift (lowerEdges e i) := funext (fun i => (fits_iff ..).mp (side i))
      exact ⟨(four_criterion ..).mp sum,by subst cs; subst e; rfl⟩
    · rintro ⟨one,eq⟩
      have core := congrArg State.core eq
      obtain ⟨face,pin⟩ := (pinned_iff _ e).mpr ⟨(four_criterion ..).mpr one,core⟩
      refine ⟨face,pin,fun i => (fits_iff ..).mpr ?_⟩
      exact (congrArg (fun v => State.collars v i) eq).trans (congrArg (fun a => lift (lowerEdges a i)) core.symm)

theorem top_edges {opposite : Bool} {bits : Site → Bool} {u : State} (h : Valid opposite bits u) (i : Site) :
    (u.collars i).top=code (signed opposite (if bits i then (1:ZMod 4) else 0)) := by
  have side := (fits_iff ..).mp (h.2.2 i)
  rw [side]
  apply congrArg code
  exact congrArg (fun f : Faces (ZMod 4) => f.lower i.1 i.2) h.1

theorem glued_iff {a b : Site → Bool} {u v : State} (hu : Valid false a u) (hv : Valid true b v) (i j : Site) :
    (u.collars i).top=reverse (v.collars j).top ↔ a i=b j := by
  rw [top_edges hu,top_edges hv]
  change code (if a i then (1:ZMod 4) else 0)=reverse (code (-(if b j then 1 else 0))) ↔ _
  rw [reversed_seam]
  cases a i <;> cases b j <;> decide

end D5.S3.Geometry.AngularReadouts.KleinOctantExactOne
