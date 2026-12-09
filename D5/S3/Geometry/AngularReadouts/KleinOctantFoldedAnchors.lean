/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFoldedAnchors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFoldedAnchors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At a prescribed rational and signed root, eight vertex rows are forced. The four remaining vertex rows and the root determine every one of the 107 coordinates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedGraph

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFoldedAnchors
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval ColorSameLayerWire KleinOctantFoldedGraph
open KleinOctantFoldedChain (Block)
def free (v : Vertex) := v=3 ∨ v=8 ∨ v=7 ∨ v=10

private def source : Bool → Bool → Vertex
  | false,false => 11
  | false,true => 6
  | true,false => 2
  | true,true => 5
private def buddy (j : Bool) : Vertex := if j then 0 else 1
private def leaf (b : Bool) : Vertex := if b then 9 else 4
private def pairRows (r : Chart) (b j s : Bool) := if s then r (buddy j) else r (source b j)
private def marked (u v : Vertex) (k : C) :=
  ∃ e ∈ marks, forbid e=(u,v,k) ∨ forbid e=(v,u,k)

private theorem pin {r : Chart} (h : graph r) {u v : Vertex} {k : C} (m : marked u v k) :
    r u k+r v k=1 := by
  obtain ⟨e,he,eq|eq⟩ := m
  · simpa [eq] using h.2.2 e he
  · simpa [eq,add_comm] using h.2.2 e he

private theorem wires {r : Chart} (h : graph r) (b j : Bool) :
    pairRows r b j=fill (ColorSameLayerDoubling.colors j) (r 0 2) := by
  let σ := ColorSameLayerDoubling.colors j
  have first : σ 0=2 := by cases j <;> decide
  have ids : ∀ b j : Bool, marked 0 (source b j) 2 ∧ marked (source b j) (buddy j) 2 ∧
      marked (source b j) (buddy j) (ColorSameLayerDoubling.colors j 1) := by unfold marked; decide +kernel
  apply unique
  refine ⟨fun s => ?_,?_,?_,?_⟩
  · cases s <;> exact h.1 _
  · change r 0 2+r (source b j) (σ 0)=1; rw [first]; exact pin h (ids b j).1
  · change r (source b j) (σ 0)+r (buddy j) (σ 0)=1; rw [first]; exact pin h (ids b j).2.1
  · exact pin h (ids b j).2.2

theorem fixed_rows {r s : Chart} (hr : graph r) (hs : graph s) (eq : r 0 2=s 0 2)
    (v : Vertex) (hv : ¬free v) : r v=s v := by
  have w (b j d : Bool) : pairRows r b j d=pairRows s b j d := by rw [wires hr,wires hs,eq]
  have leaf_eq (b : Bool) : r (leaf b)=s (leaf b) := by
    have pos (j : Bool) : r (leaf b) (ColorSameLayerDoubling.colors j 1)=s (leaf b) (ColorSameLayerDoubling.colors j 1) := by
      have ids : ∀ b j : Bool, marked (source b j) (leaf b) (ColorSameLayerDoubling.colors j 1) := by unfold marked; decide +kernel
      have a := pin hr (ids b j)
      have c := pin hs (ids b j)
      have same : r (source b j)=s (source b j) := w b j false
      rw [same] at a; linear_combination a-c
    have p0 : r (leaf b) 0=s (leaf b) 0 := pos false
    have p1 : r (leaf b) 1=s (leaf b) 1 := pos true
    have a := (hr.1 (leaf b)).2
    have c := (hs.1 (leaf b)).2
    simp only [Fin.sum_univ_three] at a c
    have p2 : r (leaf b) 2=s (leaf b) 2 := by linear_combination a-c-p0-p1
    funext k; fin_cases k <;> first | exact p0 | exact p1 | exact p2
  fin_cases v
  · exact w false true true
  · exact w false false true
  · exact w true false false
  · exact False.elim (hv (by unfold free; decide))
  · exact leaf_eq false
  · exact w true true false
  · exact w false true false
  · exact False.elim (hv (by unfold free; decide))
  · exact False.elim (hv (by unfold free; decide))
  · exact leaf_eq true
  · exact False.elim (hv (by unfold free; decide))
  · exact w false false false

theorem determined {f g : Block} (h : model f) (j : model g) (root : mass f=mass g)
    (rows : ∀ v, free v → read f v=read g v) : f=g := by
  have eq : read f 0 2=read g 0 2 := by change 1-read f 0 2=1-read g 0 2 at root; linear_combination -root
  have same : read f=read g := by
    funext v; by_cases hv : free v
    · exact rows v hv
    · exact fixed_rows (forget h) (forget j) eq v hv
  rw [←restore_read h,←restore_read j,same]


end D5.S3.Geometry.AngularReadouts.KleinOctantFoldedAnchors
