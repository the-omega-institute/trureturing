/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidClassKeys
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidClassKeys
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In a loopless bipyramid file, every generated opposite-corner equation preserves a key naming a public vertex or the pole pair of one edge occurrence. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassEnumeration
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassKeys
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisOppositeClasses
open KleinOctantSATAxisClosedEdges (Corner panel axisClass)
open KleinOctantSATAxisColorReduction (SimpleRows endpoints)
open KleinOctantSATBipyramidGluing (Vertex Row faces attach)
open KleinOctantSATBipyramidFiles (table site)
set_option autoImplicit false

abbrev Key (G : Table 2) := Fin G.vertices ⊕ Fin G.rows
def palette (G : Table 2) (e : Fin G.rows) : Axis → Key G :=
  ![.inl (G.atIndex e 0),.inl (G.atIndex e 1),.inr e]
def tag (G : Table 2) : Vertex (Fin G.vertices) (Fin G.rows) → Key G
  | .inl v => .inl v
  | .inr (e,j) => palette G e (axisClass (.inr j))
def key (G : Table 2) (v : Fin (table G).vertices) := tag G ((site G).symm v)

theorem tag_attach (G : Table 2) (e : Fin G.rows) (v : Corner) :
    tag G (attach (endpoints G) e v)=palette G e (axisClass v) := by
  rcases v with b|j
  · cases b <;> rfl
  · rfl

private theorem third_axis : ∀ (a : Fin 3 → Axis),Function.Injective a →
    ∀ i j k : Fin 3,i≠j → j≠k → k≠i → a k=complete (a i) (a j) := by
  unfold Function.Injective; decide

private theorem local_axis (r : Fin 12) : Function.Injective (axisClass ∘ panel r) := by
  have eq : axisClass=KleinOctantSATAxisClosedEdges.label 0 1 := by decide +revert
  rw [eq]
  exact KleinOctantSATAxisClosedEdges.label_legal (by decide : (0:Axis)≠1) r

private theorem local_pair (s t : Fin 12) (i j k u v w : Fin 3)
    (ij : i≠j) (jk : j≠k) (ki : k≠i) (uv : u≠v) (vw : v≠w) (wu : w≠u)
    (h₁ : panel s i=panel t u) (h₂ : panel s j=panel t v) :
    axisClass (panel s k)=axisClass (panel t w) := by
  have h := third_axis _ (local_axis s) i j k ij jk ki
  have g := third_axis _ (local_axis t) u v w uv vw wu
  simp only [Function.comp_apply] at h g
  rw [h,g,h₁,h₂]

private theorem shared_view (G : Table 2) (simple : SimpleRows G) (s t : Row (Fin G.rows))
    (i j k u v w : Fin 3) (ij : i≠j) (jk : j≠k) (ki : k≠i) (uv : u≠v) (vw : v≠w) (wu : w≠u)
    (h₁ : faces (endpoints G) s i=faces (endpoints G) t u)
    (h₂ : faces (endpoints G) s j=faces (endpoints G) t v) :
    tag G (faces (endpoints G) s k)=tag G (faces (endpoints G) t w) := by
  have own := KleinOctantSATBipyramidGluing.touch_owner (endpoints G) (s:=s) (t:=t) ⟨i,j,u,v,uv,h₁,h₂⟩
  obtain ⟨e,s⟩ := s
  obtain ⟨f,t⟩ := t
  change e=f at own
  subst f
  have inj := KleinOctantSATBipyramidGluing.attach_inj (endpoints G) e (simple e)
  have axes := local_pair s t i j k u v w ij jk ki uv vw wu (inj h₁) (inj h₂)
  exact (tag_attach G e _).trans ((congrArg (palette G e) axes).trans (tag_attach G e _).symm)

theorem equation_key (G : Table 2) (simple : SimpleRows G) (x y : Fin (table G).vertices)
    (h : (x,y)∈equations (table G)) : key G x=key G y := by
  obtain ⟨s,t,a,b,ha,hb,h₁,h₂,rfl,rfl⟩ := (equation_iff ..).mp h
  obtain ⟨i,j,k,ij,jk,ki,rfl⟩ := view_indices _ a ha
  obtain ⟨u,v,w,uv,vw,wu,rfl⟩ := view_indices _ b hb
  let r := finProdFinEquiv.symm s
  let z := finProdFinEquiv.symm t
  have h := shared_view G simple r z i j k u v w ij jk ki uv vw wu ((site G).injective h₁) ((site G).injective h₂)
  change tag G ((site G).symm (site G _))=tag G ((site G).symm (site G _))
  simpa only [Equiv.symm_apply_apply] using h

theorem key_class (G : Table 2) (simple : SimpleRows G) (x : Fin (table G).vertices) :
    key G ((classes (table G))[x])=key G x := by
  apply preserves
  · simp
  · exact fun e h => equation_key G simple e.1 e.2 h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassKeys
