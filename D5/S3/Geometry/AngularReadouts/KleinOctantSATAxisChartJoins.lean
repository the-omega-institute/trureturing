/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisChartJoins
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisChartJoins
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Point identifications between horizontally sewn squares are difference equations modulo three. One cut square per edge, joined at two different ports to horizontally sewn vertex squares, instead realizes proper three-colourings with unique local extensions and the same vertex-weighted partition function. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHalfSeams

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartJoins
set_option autoImplicit false

open Equiv Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisHalfSeams KleinOctantSATAxisSeamChart
variable {I J : Type}

structure Join (I : Type) where
  left : I
  right : I
  lport : Vertex
  rport : Vertex

def Meets (e : Join I) (a : I → Horizontal) :=
  (a e.left).val.val e.lport=(a e.right).val.val e.rport

theorem offset_iff (e : Join I) (r : I → Axis) :
    Meets e (fun i => horizontal (r i)) ↔ r e.right=r e.left+base e.lport-base e.rport := by
  change r e.left+base e.lport=r e.right+base e.rport ↔ _
  rw [eq_sub_iff_add_eq]
  exact eq_comm

abbrev Network (ends : J → I × I) := {data : (I → Horizontal) × (J → Cut) //
  ∀ e,(data.2 e).val (port 0)=(data.1 (ends e).1).val.val (port 0) ∧
      (data.2 e).val (port 1)=(data.1 (ends e).2).val.val (port 0)}

private def color (a : I → Horizontal) (i : I) := (a i).val.val (port 0)

noncomputable def coloring (ends : J → I × I) : {a // Proper ends a} ≃ Network ends where
  toFun a := ⟨(fun i => horizontal (a.val i),fun e => pairChart _ _ (a.property e)),fun e => by simp⟩
  invFun s := ⟨color s.val.1,fun e => by
    obtain ⟨l,r⟩ := s.property e
    exact fun same => ports_ne (s.val.2 e) (l.trans (same.trans r.symm))⟩
  left_inv a := by apply Subtype.ext; funext i; simp [color]
  right_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact horizontal.apply_symm_apply (s.val.1 i)
    · funext e
      apply ports_determine
      · exact (s.property e).1.symm
      · exact (s.property e).2.symm

noncomputable local instance horizontalType : Fintype Horizontal := Fintype.ofEquiv Axis horizontal
noncomputable local instance cutType : Fintype Cut := Fintype.ofEquiv (Perm Axis) cutSolutions
open scoped Classical in
noncomputable def partition {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (ends : J → I × I) (w : I → Axis → R) : R :=
  ∑ s : Network ends,∏ i,w i (color s.val.1 i)

open scoped Classical in
theorem partition_eq {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (ends : J → I × I) (w : I → Axis → R) :
    partition ends w=∑ a : I → Axis,if Proper ends a then ∏ i,w i (a i) else 0 := by
  rw [partition,←(coloring ends).sum_comp,←sum_filter,
      sum_subtype (p := Proper ends) (F := inferInstance) _ (fun _ => by simp)]
  apply sum_congr rfl
  intro a _
  simp [color,coloring]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartJoins
