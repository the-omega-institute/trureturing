/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantReadoutObstructions
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantReadoutObstructions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vertex potential differences have zero face flux. Signed quarter turns on every smooth octant face cannot fit a chart with a zero face. The two failures persist under any exact change of edge gauge. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFivePorts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantReadoutObstructions
open KleinOctantFivePorts KleinOctantFaceCochain KleinOctantExactOne
set_option autoImplicit false

def gradient {A : Type*} [AddCommGroup A] (g : Site → A) : Edges A where
  horizontal x y := g (!x,y)-g (x,y)
  vertical x y := g (x,!y)-g (x,y)
  diagonal x y := g (!x,!y)-g (x,y)

def gauge {A : Type*} [AddCommGroup A] (e : Edges A) (g : Site → A) : Edges A where
  horizontal x y := e.horizontal x y+(gradient g).horizontal x y
  vertical x y := e.vertical x y+(gradient g).vertical x y
  diagonal x y := e.diagonal x y+(gradient g).diagonal x y

theorem gauge_invariant {A : Type*} [AddCommGroup A] (e : Edges A) (g : Site → A) :
    measure (gauge e g)=measure e := by
  apply Faces.ext <;> funext x y <;> cases x <;> cases y <;>
    simp [KleinOctantFaceCochain.measure,gauge,gradient] <;> abel

theorem gradient_zero {A : Type*} [AddCommGroup A] (g : Site → A) :
    measure (gradient g)=⟨fun _ _ => 0,fun _ _ => 0⟩ := by
  apply Faces.ext <;> funext x y <;> cases x <;> cases y <;>
    simp [KleinOctantFaceCochain.measure,gradient]

theorem no_vertex_clock {neg : Bool} {b : Word} {z : Chart} (h : fits neg b z) (g : Site → ZMod 4) :
    z.core≠gradient g := by
  intro eq
  have f := h.1
  rw [eq,gradient_zero] at f
  have bad := congrArg (fun u : Faces (ZMod 4) => u.upper false false) f
  cases neg <;> norm_num [faces,signed] at bad <;> revert bad <;> decide +kernel

theorem no_all_quarters {neg : Bool} {b : Word} {z : Chart} (h : fits neg b z) (g : Site → ZMod 4) :
    ¬∀ x y, let t := (measure (gauge z.core g)).upper x y; t=1 ∨ t= -1 := by
  intro quarters
  have bad := quarters false true
  rw [gauge_invariant,h.1] at bad
  cases neg <;> norm_num [faces,signed] at bad <;> revert bad <;> decide +kernel

/-- Removing all zero-terminal conditions leaves a solution for every
    bipartite system of reversed seams, even with no restriction on degree. -/
theorem unpinned {L R : Type*} (wire : L × Port → R × Port → Prop) :
    ∃ (l : L → Chart) (r : R → Chart),
      (∀ i, fits false (fun _ => true) (l i)) ∧ (∀ j, fits true (fun _ => true) (r j)) ∧
      ∀ i j, wire i j → lid (l i.1) i.2=TriangularPortCollar.reverse (lid (r j.1) j.2) := by
  have ok (n : Bool) : fits n (fun _ => true) (fill n (fun _ => true)) :=
    (unique_fill ..).mpr ⟨by decide +kernel,rfl⟩
  exact ⟨fun _ => fill false _,fun _ => fill true _,fun _ => ok false,fun _ => ok true,
    fun _ _ _ => (seam (ok false) (ok true) ..).mpr rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantReadoutObstructions
