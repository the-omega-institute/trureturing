/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFoldedInterval
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFoldedInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourteen zero-slack observations on the original 83 rows enforce an open interval for the root mass. The two leaves double that mass, and common integral zeros exclude both endpoints. -/
import D5.S3.Geometry.AngularReadouts.ColorSameLayerDoubling
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsLink

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFoldedInterval
set_option autoImplicit false

open KleinOctantThirdsLink ColorSameLayerWire
def marks : Finset Edge := {0,2,9,11,14,16,17,19,20,23,24,43,48,52}
def model (f : Fin 107 → A) := (∀ i, good (f i)) ∧
  (∀ c, f (rows c 0)+f (rows c 1)+f (rows c 2)=1) ∧ ∀ e ∈ marks, f (slack e)=0
def mass (f : Fin 107 → A) := 1-f (coord 0 2)
def gridModel (D : ℕ) := ∃ f, model f ∧ ∀ i, ColorSameLayerExpansion.grid D (f i)

theorem ports {f : Fin 107 → A} (h : model f) :
    f (coord 4 0)=mass f ∧ f (coord 4 1)=mass f ∧
    f (coord 4 2)=1-2*mass f ∧ f (slack 47)=4*mass f-1 := by
  let r (v : Vertex) (k : C) := f (coord v k)
  have sp (v) : simplex (r v) := ⟨fun k => h.1 _,by simpa [Fin.sum_univ_three,r,rows,vertexRow] using h.2.1 (vertexRow v)⟩
  have ev (e : Edge) : r (forbid e).1 (forbid e).2.2+r (forbid e).2.1 (forbid e).2.2+f (slack e)=1 := by
    simpa [r,rows,edgeRow] using h.2.1 (edgeRow e)
  have selected (e : Edge) (he : e∈marks) (u v : Vertex) (k : C)
      (ends : forbid e=(u,v,k) ∨ forbid e=(v,u,k)) : r u k+r v k=1 := by
    have row := ev e
    rw [h.2.2 e he,add_zero] at row
    rcases ends with hh|hh
    · simpa [hh] using row
    · simpa [hh,add_comm] using row
  have copy (g b v : Vertex) (j : Bool) (i a c d : Edge)
      (ids : i∈marks ∧ a∈marks ∧ c∈marks ∧ d∈marks)
      (sites :
        (forbid i=(0,g,2) ∨ forbid i=(g,0,2)) ∧
        (forbid a=(g,b,2) ∨ forbid a=(b,g,2)) ∧
        (forbid c=(g,b,ColorSameLayerDoubling.colors j 1) ∨ forbid c=(b,g,ColorSameLayerDoubling.colors j 1)) ∧
        (forbid d=(g,v,ColorSameLayerDoubling.colors j 1) ∨ forbid d=(v,g,ColorSameLayerDoubling.colors j 1))) :
      r v (ColorSameLayerDoubling.colors j 1)=mass f := by
    let σ := ColorSameLayerDoubling.colors j
    have input : σ 0=2 := by cases j <;> decide
    let pair (s : Bool) := if s then r b else r g
    have inner : wire σ (r 0 2) pair := by
      refine ⟨fun s => ?_,?_,?_,?_⟩
      · cases s <;> apply sp
      · change r 0 2+r g (σ 0)=1; rw [input]; exact selected _ ids.1 _ _ _ sites.1
      · change r g (σ 0)+r b (σ 0)=1; rw [input]; exact selected _ ids.2.1 _ _ _ sites.2.1
      · exact selected _ ids.2.2.1 _ _ _ sites.2.2.1
    have eq : r g (σ 1)=r 0 2 := (congrFun (congrFun (unique inner) false) (σ 1)).trans (output σ _)
    have out := selected _ ids.2.2.2 _ _ _ sites.2.2.2
    change r g (σ 1)+r v (σ 1)=1 at out
    rw [eq] at out
    change r v (σ 1)=1-r 0 2
    linear_combination out
  have l0 : r 4 0=mass f := copy 11 1 4 false 23 11 9 48 (by decide) (by decide)
  have l1 : r 4 1=mass f := copy 6 0 4 true 20 20 19 43 (by decide) (by decide)
  have r0 : r 9 0=mass f := copy 2 1 9 false 14 2 0 24 (by decide) (by decide)
  have r1 : r 9 1=mass f := copy 5 0 9 true 17 17 16 52 (by decide) (by decide)
  have leaf (v : Vertex) (a : r v 0=mass f) (b : r v 1=mass f) : r v 2=1-(mass f+mass f) := by
    have sum : r v 0+r v 1+r v 2=1 := by simpa [Fin.sum_univ_three] using (sp v).2
    linear_combination sum-a-b
  have l := leaf 4 l0 l1
  have row : r 4 2+r 9 2+f (slack 47)=1 := ev 47
  have right := leaf 9 r0 r1
  have slackEq : f (slack 47)=(mass f+mass f)+(mass f+mass f)-1 := by linear_combination row-l-right
  refine ⟨l0,l1,?_,?_⟩
  · change r 4 2=1-2*mass f
    linear_combination l
  · linear_combination slackEq

theorem interval {f : Fin 107 → A} (h : model f) : 1/4<(mass f).1 ∧ (mass f).1<1/2 := by
  obtain ⟨_,_,l,slackEq⟩ := ports h
  have leafGood := h.1 (coord 4 2)
  have slackGood := h.1 (slack 47)
  rw [l] at leafGood
  rw [slackEq] at slackGood
  obtain ⟨sl,sz⟩ := slackGood
  obtain ⟨ll,lz⟩ := leafGood
  let t := mass f
  change 0≤4*t.1-1 at sl
  change 4*t.1-1=0 → 4*t.2-1=0 at sz
  change 0≤1-2*t.1 at ll
  change 1-2*t.1=0 → 1-2*t.2=0 at lz
  change 1/4<t.1 ∧ t.1<1/2
  constructor
  · by_contra! hn
    have hq : 4*t.1-1=0 := by linarith
    have := sz hq; omega
  · by_contra! hn
    have hq : 1-2*t.1=0 := by linarith
    have := lz hq; omega


end D5.S3.Geometry.AngularReadouts.KleinOctantFoldedInterval
