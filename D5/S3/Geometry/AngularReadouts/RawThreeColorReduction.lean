/- GID: D5/S3/Geometry/AngularReadouts/RawThreeColorReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawThreeColorReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single exact count of unrestricted ordered gate words with equality windows recovers the number of proper three-colorings of any explicitly listed graph. -/
import D5.S3.Geometry.AngularReadouts.RawHubWalk

namespace D5.S3.Geometry.AngularReadouts.RawThreeColorReduction
open RawHubWalk RawGateColorCount RawThreeColorPalette DiagonalSlotWiring
set_option autoImplicit false
variable {n : ℕ}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)
abbrev Vertex (n : ℕ) := Option (Inner n)
abbrev period (es : Edges n) := 3*(innerEdges es).length
abbrev tour (es : Edges n) := word (innerEdges es).get
def repeats (n : ℕ) := 2*(n+6)+1
abbrev frames (es : Edges n) := repeats n * period es

theorem edge_count (es : Edges n) : (innerEdges es).length=es.length+5*n+10 := by
  simp [innerEdges,FixedSlotThreeColor.five_size]

private theorem nonempty (es : Edges n) : 0 < (innerEdges es).length := by rw [edge_count]; omega
private theorem positive (es : Edges n) : 0 < period es := by have := nonempty es; dsimp [period]; omega

private theorem cover (es : Edges n) : Covers (innerEdges es).get := by
  intro v
  obtain ⟨e,he,h⟩ := FixedSlotThreeColor.five_cover (List.finRange n) es List.mem_finRange v
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  exact ⟨i,h⟩

private def names (es : Edges n) := List.ofFn (tour es)

private theorem listed (es : Edges n) (v : Vertex n) : v ∈ names es := by
  obtain ⟨i,hi⟩ := onto (innerEdges es).get (nonempty es) (cover es) v
  exact List.mem_ofFn.mpr ⟨i,hi⟩

/-- Use a first occurrence in the first period as the representative of each vertex. -/
def anchor (es : Edges n) (v : Vertex n) : Fin (frames es+1) :=
  ⟨(names es).idxOf v,by
    have hi := List.idxOf_lt_length_of_mem (listed es v)
    have len : (names es).length=period es := List.length_ofFn
    have many := Nat.mul_le_mul_right (period es) (show 1≤repeats n by unfold repeats; omega)
    unfold frames
    omega⟩

private theorem represents (es : Edges n) (v : Vertex n) :
    timeline (positive es) (tour es) (repeats n) (anchor es v)=v := by
  have hi := List.idxOf_lt_length_of_mem (listed es v)
  have len : (names es).length=period es := List.length_ofFn
  have hit := List.idxOf_get hi
  unfold timeline visit anchor
  trans tour es ⟨(names es).idxOf v,hi.trans_le len.le⟩
  · exact congrArg (tour es) (Fin.ext (Nat.mod_eq_of_lt (hi.trans_le len.le)))
  simpa only [names,List.get_eq_getElem,List.getElem_ofFn] using hit

def windows (es : Edges n) := ties (timeline (positive es) (tour es) (repeats n)) (anchor es)

theorem resources (es : Edges n) :
    frames es=(2*(n+6)+1)*(3*(es.length+5*n+10)) ∧ (windows es).length=frames es+1 :=
  ⟨by rw [frames,period,edge_count,repeats],tie_count ..⟩

private theorem colorings (es : Edges n) :
    rooted (positive es) (tour es)=6720 * Nat.card (Three es) := by
  classical
  let e := rootedEquiv (innerEdges es).get (nonempty es) (cover es)
  have listEquiv : {c : Inner n → Shade // ∀ i : Fin (innerEdges es).length,
      c ((innerEdges es).get i).1≠c ((innerEdges es).get i).2} ≃ Lift es :=
    Equiv.subtypeEquivProp (funext (fun c => propext (by
      constructor
      · intro h p hp; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp; exact h i
      · exact fun h i => h _ (List.get_mem ..))))
  exact (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (e.trans listEquiv))).trans (count es)

theorem scaled (es : Edges n) :
    decode (frames es) (repeats n) (raw (frames es) (windows es))=6720*Nat.card (Three es) := by
  have size : Fintype.card (Vertex n)=n+6 := by simp [Vertex,RawThreeColorPalette.Inner]
  have large := enough (positive es) (tour es)
  rw [size] at large
  exact (recover (positive es) (tour es) (anchor es) (represents es) large).trans (colorings es)

theorem reduction (es : Edges n) :
    decode (frames es) (repeats n) (raw (frames es) (windows es))/6720=Nat.card (Three es) := by
  rw [scaled,Nat.mul_div_cancel_left _ (by decide)]

theorem feasible (es : Edges n) : 0<raw (frames es) (windows es) := ties_positive _ _

end D5.S3.Geometry.AngularReadouts.RawThreeColorReduction
