/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidGluing
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replacing each graph edge by a hexagonal bipyramid pairs every triangular edge while preserving proper three-colourings bijectively and preserving their full public weight polynomial. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClosedEdges
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSurfaceSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidGluing
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisClosedEdges
set_option autoImplicit false
variable {V E : Type}

abbrev Vertex (V E : Type) := V ⊕ (E × Fin 6)
abbrev Row (E : Type) := E × Fin 12

def attach (ends : E → V × V) (e : E) : Corner → Vertex V E
  | .inl b => .inl (if b then (ends e).2 else (ends e).1)
  | .inr j => .inr (e,j)

def faces (ends : E → V × V) : Faces (Vertex V E) (Row E) :=
  fun r => attach ends r.1 ∘ panel r.2

private theorem attach_inj (ends : E → V × V) (e : E) (h : (ends e).1≠(ends e).2) :
    Function.Injective (attach ends e) := by
  rintro (b|i) (d|j) eq
  · cases b <;> cases d <;> simp_all [attach]
  · contradiction
  · contradiction
  · simpa [attach] using eq

theorem face_injective (ends : E → V × V) (h : ∀ e,(ends e).1≠(ends e).2) (r : Row E) :
    Function.Injective (faces ends r) := (attach_inj ends _ (h _)).comp (panel_injective _)

private theorem owner (ends : E → V × V) {e f : E} {j : Fin 6} {v : Corner}
    (h : attach ends f v=attach ends e (.inr j)) : f=e := by
  cases v with
  | inl => contradiction
  | inr => exact congrArg Prod.fst (Sum.inr.inj h)

/-- Triangles from distinct blocks can meet at vertices only. -/
theorem touch_owner (ends : E → V × V) {s t : Row E} (h : Touch (faces ends) s t) : s.1=t.1 := by
  obtain ⟨i,j,k,l,ne,hi,hj⟩ := h
  rcases private_on_edge t.2 k l ne with ⟨a,ha⟩|⟨a,ha⟩
  · apply owner ends (j:=a) (v:=panel s.2 i)
    exact hi.trans (congrArg (attach ends t.1) ha)
  · apply owner ends (j:=a) (v:=panel s.2 j)
    exact hj.trans (congrArg (attach ends t.1) ha)

theorem paired (ends : E → V × V) (h : ∀ e,(ends e).1≠(ends e).2) : Paired (faces ends) := by
  rintro ⟨e,s⟩ i j ne
  obtain ⟨t,⟨apart,⟨k,hk⟩,⟨l,hl⟩⟩,only⟩ := panel_paired s i j ne
  refine ⟨(e,t),⟨fun eq => apart (congrArg Prod.snd eq),⟨k,congrArg (attach ends e) hk⟩,⟨l,congrArg (attach ends e) hl⟩⟩,?_⟩
  rintro ⟨f,u⟩ ⟨neq,⟨a,ha⟩,⟨b,hb⟩⟩
  have same : f=e := touch_owner ends (s:=(f,u)) (t:=(e,s)) ⟨a,b,i,j,ne,ha,hb⟩
  subst f
  have localEq := only u ⟨fun eq => neq (congrArg (Prod.mk e) eq),
    ⟨a,attach_inj ends e (h e) ha⟩,⟨b,attach_inj ends e (h e) hb⟩⟩
  exact congrArg (Prod.mk e) localEq

def extendColors (ends : E → V × V) (a : V → Axis) : Vertex V E → Axis
  | .inl v => a v
  | .inr (e,j) => label (a (ends e).1) (a (ends e).2) (.inr j)

private theorem local_extend (ends : E → V × V) (a : V → Axis) (e : E) :
    extendColors ends a ∘ attach ends e=label (a (ends e).1) (a (ends e).2) := by
  funext v; rcases v with b|j
  · cases b <;> rfl
  · rfl

def assignments (ends : E → V × V) : {a // Proper ends a} ≃ Solution (faces ends) where
  toFun a := ⟨extendColors ends a.val,fun ⟨e,s⟩ => by
    change Function.Injective (((extendColors ends a.val ∘ attach ends e) ∘ panel s))
    rw [local_extend]; exact label_legal (a.property e) s⟩
  invFun b := ⟨fun v => b.val (.inl v),fun e => ((local_iff (b.val ∘ attach ends e)).mp
    (fun s => b.property (e,s))).1⟩
  left_inv _ := rfl
  right_inv b := by
    apply Subtype.ext; funext v
    rcases v with v|⟨e,j⟩
    · rfl
    · exact (congrFun ((local_iff (b.val ∘ attach ends e)).mp (fun s => b.property (e,s))).2 (.inr j)).symm

open scoped Classical in
theorem weighted {R : Type*} [CommSemiring R] [Fintype V] [Fintype E]
    (ends : E → V × V) (w : V → Axis → R) :
    (∑ b : Solution (faces ends), ∏ v,w v (b.val (.inl v))) = ∑ a : {a // Proper ends a},∏ v,w v (a.val v) := by
  rw [←(assignments ends).sum_comp]; rfl

/-- Two distinct graph-edge occurrences incident at the same public vertex
    give a disconnected link there, even though every triangle edge is paired. -/
theorem disconnected_links (ends : E → V × V) {e f : E} (ne : e≠f) (b d : Bool)
    (same : attach ends e (.inl b)=attach ends f (.inl d)) :
    ¬ KleinOctantSATAxisSurfaceSupport.ConnectedLinks (faces ends) := by
  let atPort (b : Bool) : Fin 12 := if b then 3 else 0
  have loc (b : Bool) : panel (atPort b) 0=Sum.inl b := by cases b <;> rfl
  intro conn
  let u := attach ends e (.inl b)
  have first : KleinOctantSATAxisSurfaceSupport.AtVertex (faces ends) u (e,atPort b) :=
    ⟨0,congrArg (attach ends e) (loc b)⟩
  have second : KleinOctantSATAxisSurfaceSupport.AtVertex (faces ends) u (f,atPort d) :=
    ⟨0,(congrArg (attach ends f) (loc d)).trans same.symm⟩
  have path := conn u _ _ first second
  have owners {r t : Row E} (p : Relation.ReflTransGen (KleinOctantSATAxisSurfaceSupport.LinkStep (faces ends) u) r t) :
      r.1=t.1 := by
    induction p with
    | refl => rfl
    | tail _ step ih => exact ih.trans (touch_owner ends (KleinOctantSATAxisSurfaceSupport.link_touch step))
  exact ne (owners path)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidGluing
