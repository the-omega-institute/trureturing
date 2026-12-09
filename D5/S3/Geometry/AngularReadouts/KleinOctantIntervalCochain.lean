/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntervalCochain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntervalCochain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero vertical edges and flat side triangles give a unique extension across the ordered interval mesh, for every bottom edge cochain and every abelian group. Read the constraints on the actual tetrahedron faces. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntervalMesh

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntervalCochain
open KleinOctantExactOne KleinOctantBareLinks KleinOctantIntervalMesh TriangularPortCollar
open KleinOctantFaceCochain (Edges)
set_option autoImplicit false
variable {A : Type*} [AddCommGroup A]

def directed (e : Edge) (a : A) := if forward e then a else -a

@[ext] structure Layer (A : Type*) where
  top : Edge → A
  spoke : Site → A
  diagonal : Edge → A

def copy (b : Edge → A) : Layer A := ⟨b,fun _ => 0,fun e => directed e (b e)⟩

def sortedBottom (b : Edge → A) (u : Bool) (s : Site) : Triangle A :=
  fun j => directed (side u s j) (b (side u s j))

def prism (a : Layer A) (u : Bool) (s : Site) : Lift A where
  spoke i := a.spoke (corners u s (order u s i))
  top := sortedBottom a.top u s
  diagonal j := a.diagonal (side u s j)

def flat (b : Edge → A) (a : Layer A) :=
  (∀ v, a.spoke v=0) ∧ ∀ u s j h, faceValue (sortedBottom b u s) (prism a u s) (sideFaces j h)=0

theorem wall_reads (b : Edge → A) (a : Layer A) (u : Bool) (s : Site) (j : Fin 3) (h : Bool) :
    let e := side u s j
    faceValue (sortedBottom b u s) (prism a u s) (sideFaces j h) =
      (if h then a.spoke (low e)+directed e (a.top e)
       else directed e (b e)+a.spoke (high e))-a.diagonal e := by
  have endpoints (k : Fin 3) := congrArg Prod.snd (walls_agree u s j false k)
  have lo : corners u s (order u s (sideEnds j).1)=low (side u s j) := by
    fin_cases j <;> exact endpoints 0
  have hi : corners u s (order u s (sideEnds j).2)=high (side u s j) := by
    fin_cases j <;> exact endpoints 1
  dsimp only
  rw [←lo,←hi]
  fin_cases j <;> cases h <;> rfl

theorem flat_iff (b : Edge → A) (a : Layer A) : flat b a ↔ a=copy b := by
  constructor
  · rintro ⟨spoke,wall⟩
    have eqs (e : Edge) : directed e (b e)=a.diagonal e ∧ directed e (a.top e)=a.diagonal e := by
      obtain ⟨⟨s,j⟩,hit⟩ := (each_wall e false).exists
      have lower := wall false s j false
      have upper := wall false s j true
      rw [wall_reads,hit] at lower upper
      simpa [spoke,sub_eq_zero] using And.intro lower upper
    apply Layer.ext
    · funext e
      have eq := (eqs e).2.trans (eqs e).1.symm
      cases f : forward e <;> simpa [directed,f,copy] using eq
    · exact funext spoke
    · exact funext (fun e => (eqs e).1.symm)
  · rintro rfl
    exact ⟨fun _ => rfl,fun u s j h => by rw [wall_reads]; cases h <;> simp [copy]⟩

def topEdges (a : Layer A) : Edges A :=
  ⟨fun x y => a.top (0,x,y),fun x y => a.top (1,x,y),fun x y => a.top (2,x,y)⟩

theorem top_eq (b : Edges A) {a : Layer A} (h : flat (edgeValue b) a) : topEdges a=b := by
  rw [(flat_iff ..).mp h]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantIntervalCochain
