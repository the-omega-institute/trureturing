/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsPentagon
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsPentagon
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nonadjacent vertex pins admit separate half-grid and integer extensions. Every nonnegative rational extension has an alternating five-cycle with all red values one half and zero red slacks. No integer extension can share those zeros. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsPentagon
open KleinOctantThirdsLink
open KleinOctantIntegralLink (linear bit small)
open KleinOctantIntegralSupport (pinned)
set_option autoImplicit false

private theorem vertex_sum {R : Type*} [CommRing R] {a : Fin 107 → R} (h : linear rows a) (v : Vertex) :
    a (coord v 0)+a (coord v 1)+a (coord v 2)=1 := by simpa [rows,vertexRow] using h (vertexRow v)
private theorem edge_sum {R : Type*} [CommRing R] {a : Fin 107 → R} (h : linear rows a) (e : Edge) :
    a (coord (forbid e).1 (forbid e).2.2)+a (coord (forbid e).2.1 (forbid e).2.2)+a (slack e)=1 := by
  simpa [rows,edgeRow] using h (edgeRow e)

def cycle : Fin 5 → Vertex := ![3,4,9,8,10]
def redEdge : Fin 5 → Edge := ![30,45,60,63,39]
def greenEdge : Fin 5 → Edge := ![31,46,61,64,40]

private theorem along {R : Type*} [CommRing R] {a : Fin 107 → R} (h : linear rows a) (e : Edge)
    (u v : Vertex) (c : Color) (endpoints : forbid e=(u,v,c) ∨ forbid e=(v,u,c)) :
    a (coord u c)+a (coord v c)+a (slack e)=1 := by
  rcases endpoints with p|p <;> simpa [p,add_comm (a (coord u c)) (a (coord v c))] using edge_sum h e

private theorem red {R : Type*} [CommRing R] {a : Fin 107 → R} (h : linear rows a) (i : Fin 5) :
    a (coord (cycle i) 0)+a (coord (cycle (i+1)) 0)+a (slack (redEdge i))=1 := by
  apply along h; revert i; decide +kernel
private theorem green {R : Type*} [CommRing R] {a : Fin 107 → R} (h : linear rows a) (i : Fin 5) :
    a (coord (cycle i) 1)+a (coord (cycle (i+1)) 1)+a (slack (greenEdge i))=1 := by
  apply along h; revert i; decide +kernel

abbrev twoPins {R : Type*} [Zero R] [One R] (a : Fin 107 → R) :=
  pinned rows a (vertexRow 0) 0 ∧ pinned rows a (vertexRow 1) 1

private theorem noBlue {a : Fin 107 → ℚ} (h : linear rows a) (pos : ∀ x, 0≤a x) (pin : twoPins a) :
    ∀ i, a (coord (cycle i) 2)=0 := by
  have p : a (coord 0 0)=1 := pin.1 0
  have q : a (coord 1 1)=1 := pin.2 1
  have kill {u v : Vertex} {c : Color} (hc : a (coord u c)=1) (e : Edge)
      (ends : forbid e=(u,v,c) ∨ forbid e=(v,u,c)) : a (coord v c)=0 := by
    linarith only [along h e u v c ends,hc,pos (coord v c),pos (slack e)]
  have force (v : Vertex) (r g : Edge)
      (hr : forbid r=(0,v,0) ∨ forbid r=(v,0,0)) (hg : forbid g=(1,v,1) ∨ forbid g=(v,1,1)) :
      a (coord v 2)=1 := by linarith only [kill p r hr,kill q g hg,vertex_sum h v]
  have b2 := force 2 12 1 (by decide) (by decide)
  have b5 := force 5 15 4 (by decide) (by decide)
  have b6 := force 6 18 70 (by decide) (by decide)
  have b11 := force 11 21 10 (by decide) (by decide)
  intro i; fin_cases i
  · exact kill b5 35 (by decide)
  · exact kill b6 44 (by decide)
  · exact kill b2 26 (by decide)
  · exact kill b6 56 (by decide)
  · exact kill b11 68 (by decide)

theorem pentagon {a : Fin 107 → ℚ} (h : linear rows a) (pos : ∀ x, 0≤a x) (pin : twoPins a) :
    ∀ i, a (coord (cycle i) 0)=1/2 ∧ a (slack (redEdge i))=0 := by
  have blue := noBlue h pos pin
  have zero (i : Fin 5) : a (slack (redEdge i))=0 := by
    linarith only [red h i,green h i,blue i,blue (i+1),vertex_sum h (cycle i),
      vertex_sum h (cycle (i+1)),pos (slack (redEdge i)),pos (slack (greenEdge i))]
  have sums (i : Fin 5) : a (coord (cycle i) 0)+a (coord (cycle (i+1)) 0)=1 := by linarith only [red h i,zero i]
  intro i; refine ⟨?_,zero i⟩
  let f (i : Fin 5) := a (coord (cycle i) 0)
  have step (i : Fin 5) : f i+f (i+1)=1 := sums i
  have a0 : f 0+f 1=1 := step 0
  have a1 : f 1+f 2=1 := step 1
  have a2 : f 2+f 3=1 := step 2
  have a3 : f 3+f 4=1 := step 3
  have a4 : f 4+f 0=1 := step 4
  change f i=1/2
  fin_cases i
  · change f 0=1/2; linarith only [a0,a1,a2,a3,a4]
  · change f 1=1/2; linarith only [a0,a1,a2,a3,a4]
  · change f 2=1/2; linarith only [a0,a1,a2,a3,a4]
  · change f 3=1/2; linarith only [a0,a1,a2,a3,a4]
  · change f 4=1/2; linarith only [a0,a1,a2,a3,a4]

theorem incompatible {a : Fin 107 → ℚ} {z : Fin 107 → ℤ} (ha : linear rows a) (pos : ∀ x, 0≤a x)
    (pin : twoPins a) (hz : linear rows z) (share : ∀ x, a x=0 → z x=0) : False := by
  let f (i : Fin 5) := z (coord (cycle i) 0)
  have step (i : Fin 5) : f i+f (i+1)=1 := by
    have e := red hz i
    rwa [share _ ((pentagon ha pos pin i).2),add_zero] at e
  have a0 : f 0+f 1=1 := step 0
  have a1 : f 1+f 2=1 := step 1
  have a2 : f 2+f 3=1 := step 2
  have a3 : f 3+f 4=1 := step 3
  have a4 : f 4+f 0=1 := step 4
  omega

private def extend {R : Type*} [Ring R] (f : Vertex → Color → R) : Fin 107 → R :=
  pack f (fun e => 1-f (forbid e).1 (forbid e).2.2-f (forbid e).2.1 (forbid e).2.2)

theorem separately :
    (∃ a : Fin 107 → ℚ, linear rows a ∧ twoPins a ∧ ∀ x, a x=0 ∨ a x=1/2 ∨ a x=1) ∧
    (∃ z : Fin 107 → ℤ, linear rows z ∧ twoPins z ∧ small z) := by
  constructor
  · refine ⟨extend ![![1,0,0],![0,1,0],![0,0,1],![1/2,1/2,0],![1/2,1/2,0],![0,0,1],
      ![0,0,1],![1/2,0,1/2],![1/2,1/2,0],![1/2,1/2,0],![1/2,1/2,0],![0,0,1]],?_⟩
    unfold linear twoPins pinned; decide +kernel
  · refine ⟨extend (fun v k => if k=(if v=1 then 1 else 0) then 1 else 0),?_⟩
    unfold linear twoPins pinned small; decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsPentagon
