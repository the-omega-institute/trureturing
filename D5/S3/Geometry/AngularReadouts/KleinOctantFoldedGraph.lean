/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFoldedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFoldedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The marked folded block is exactly a three-color graph, including the missing blue edge. Its terminal gate tests one extra full edge, and each stored slack is determined by the vertices. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantChainSpectrum
import D5.S3.Geometry.AngularReadouts.ColorSumEdgeBridge

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFoldedGraph
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval ColorSameLayerWire ColorFullEdgeWire KleinOctantFoldedChain
abbrev Chart := Vertex → Row
def read (f : Block) (v : Vertex) (k : C) := f (coord v k)
def restore (r : Chart) : Block := pack r (fun e => 1-r (forbid e).1 (forbid e).2.2-r (forbid e).2.1 (forbid e).2.2)
def graph (r : Chart) := (∀ v, simplex (r v)) ∧
  (∀ e, fullEdge (r (forbid e).1) (r (forbid e).2.1)) ∧
  ∀ e ∈ marks, r (forbid e).1 (forbid e).2.2+r (forbid e).2.1 (forbid e).2.2=1

theorem edge_value {f : Block} (h : model f) (e : Edge) :
    f (slack e)=1-read f (forbid e).1 (forbid e).2.2-read f (forbid e).2.1 (forbid e).2.2 := by
  have ht : read f (forbid e).1 (forbid e).2.2+read f (forbid e).2.1 (forbid e).2.2+f (slack e)=1 := by
    simpa [read,rows,edgeRow] using h.2.1 (edgeRow e)
  linear_combination ht

theorem forget {f : Block} (h : model f) : graph (read f) := by
  have all (e : Edge) := edge_value h e
  have pins (e : Edge) (he : e∈marks) : read f (forbid e).1 (forbid e).2.2+read f (forbid e).2.1 (forbid e).2.2=1 := by
    have hz := h.2.2 e he
    rw [all] at hz; linear_combination -hz
  refine ⟨fun v => ⟨fun k => h.1 _,by simpa [read,Fin.sum_univ_three,rows,vertexRow] using h.2.1 (vertexRow v)⟩,?_,pins⟩
  have inventory : ∀ e : Edge, ∀ k : C,
      ((forbid e).1=1 ∧ (forbid e).2.1=6 ∧ k=2) ∨
      ∃ j : Edge, forbid j=((forbid e).1,(forbid e).2.1,k) := by decide +kernel
  intro e k
  rcases inventory e k with ⟨l,r,rfl⟩|⟨j,hj⟩
  · rw [l,r]
    have a : read f 0 2+read f 6 2=1 := pins 20 (by decide)
    have b : read f 0 2+read f 11 2=1 := pins 23 (by decide)
    have c : read f 1 2+read f 11 2=1 := pins 11 (by decide)
    rw [show 1-read f 1 2-read f 6 2=0 by linear_combination b-a-c]; simp [good]
  · have v := h.1 (slack j); simpa [all,hj] using v

theorem restore_ok {r : Chart} (h : graph r) : model (restore r) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
    · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
      change good (restore r (coord v k))
      simpa [restore] using (h.1 v).1 k
    · change good (restore r (slack e))
      simpa [restore] using h.2.1 e (forbid e).2.2
  · intro c
    obtain ⟨v|e,rfl⟩ := (@finSumFinEquiv 12 71).surjective c
    · simpa [rows,restore,Fin.sum_univ_three] using (h.1 v).2
    · simp [rows,restore]
  · intro e he; simp [restore]; linear_combination -(h.2.2 e he)

@[simp] theorem read_restore (r : Chart) : read (restore r)=r := by funext v k; simp [read,restore]
theorem restore_read {f : Block} (h : model f) : restore (read f)=f := by
  funext i
  obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
  · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
    change restore (read f) (coord v k)=f (coord v k); simp [restore,read]
  · change restore (read f) (slack e)=f (slack e); simp [restore,edge_value h e]

theorem tip_iff {f : Block} (h : model f) : fullEdge (read f 0) (read f 4) ↔ good (tip f) := by
  constructor
  · intro v; exact v 2
  · intro ht
    have root := (forget h).1 0
    have total : read f 0 0+read f 0 1+read f 0 2=1 := by simpa [Fin.sum_univ_three] using root.2
    have l : (read f 0 0).1+(read f 0 1).1=(mass f).1 := by
      have eq := congrArg Prod.fst total
      change (read f 0 0).1+(read f 0 1).1+(read f 0 2).1=1 at eq
      change _=1-(read f 0 2).1; linarith
    have n0 := (root.1 0).1
    have n1 := (root.1 1).1
    have hi := (interval h).2
    obtain ⟨a,b,_,_⟩ := ports h
    have bound (k : C) (r : (read f 0 k).1≤(mass f).1) (s : read f 4 k=mass f) :
        good (1-read f 0 k-read f 4 k) := by
      rw [s]
      have pos : 0<1-(read f 0 k).1-(mass f).1 := by linarith
      exact ⟨pos.le,fun eq => (pos.ne' eq).elim⟩
    intro k; fin_cases k
    · exact bound 0 (by linarith) a
    · exact bound 1 (by linarith) b
    · exact ht


end D5.S3.Geometry.AngularReadouts.KleinOctantFoldedGraph
