/- GID: D5/S3/Geometry/AngularReadouts/StarCutProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCutProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A substitution in the visible-slot polynomial sums edge-weight products once per realizable cut word. -/
import D5.S3.Geometry.AngularReadouts.StarCutWords
import D5.S3.Geometry.AngularReadouts.LaminarSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.StarCutProjection
open FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring AlternatingStarColoring StarCutWords
open MvPolynomial
set_option autoImplicit false
variable {V R : Type} [CommSemiring R]

abbrev Frame (es : List (V × V)) := Fin (3 * (spokes es).length)
abbrev Bits (es : List (V × V)) := Fin es.length → Bool

def extend {es : List (V × V)} (b : Bits es) (j : ℕ) : Bool :=
  if h : j < es.length then b ⟨j,h⟩ else false

private def edgeOf (es : List (V × V)) (i : Frame es) : Fin es.length :=
  ⟨i.val / 6, by have := i.isLt; have := frame_count es; omega⟩

private def marker (es : List (V × V)) (j : Fin es.length) : Frame es :=
  ⟨6 * j.val + 3, by rw [frame_count]; omega⟩

private theorem edge_marker (es : List (V × V)) (j : Fin es.length) :
    edgeOf es (marker es j) = j := Fin.ext (by dsimp [edgeOf,marker]; omega)

private theorem marker_edge (es : List (V × V)) (i : Frame es) (h : i.val % 6 = 3) :
    marker es (edgeOf es i) = i := Fin.ext (by dsimp [edgeOf,marker]; omega)

private def encode (es : List (V × V)) (b : Bits es) (i : Frame es) : Name :=
  word (extend b) i.val

private def readBits (es : List (V × V)) (s : Frame es → Name) (j : Fin es.length) : Bool :=
  decide (s (marker es j) = cross true)

private theorem marker_value (es : List (V × V)) (b : Bits es) (j : Fin es.length) :
    encode es b (marker es j) = cross (b j) := by
  have hm : (6 * j.val + 3) % 6 = 3 := by omega
  have hd : (6 * j.val + 3) / 6 = j.val := by omega
  simp [encode,marker,word,hm,hd,extend,j.isLt]

private theorem read_encode (es : List (V × V)) (b : Bits es) : readBits es (encode es b) = b := by
  funext j
  rw [readBits,marker_value]
  cases b j <;> decide

/-- The fourth frame of each six-frame edge block carries its cut weight. -/
def assignment (es : List (V × V)) (w : Fin es.length → Bool → R) (p : Frame es × Name) : R :=
  if p.1.val % 6 = 3 then
    if p.2 = cross true then w (edgeOf es p.1) true else if p.2 = cross false then w (edgeOf es p.1) false else 0
  else if p.2 = word (fun _ => false) p.1.val then 1 else 0

theorem assignment_cases (es : List (V × V)) (w : Fin es.length → Bool → R) (p : Frame es × Name) :
    assignment es w p = 0 ∨ assignment es w p = 1 ∨ ∃ j b, assignment es w p = w j b := by
  unfold assignment
  split
  · split
    · exact Or.inr (Or.inr ⟨_,true,rfl⟩)
    · split
      · exact Or.inr (Or.inr ⟨_,false,rfl⟩)
      · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

private theorem off_word (es : List (V × V)) (w : Fin es.length → Bool → R) (s : Frame es → Name)
    (hne : s ≠ encode es (readBits es s)) : ∏ i, assignment es w (i,s i) = 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases h : i.val % 6 = 3
  · let j := edgeOf es i
    have eq : marker es j = i := marker_edge es i h
    have val := marker_value es (readBits es s) j
    rw [eq] at val
    rw [val] at hi
    simp only [readBits,eq] at hi
    by_cases ht : s i = cross true
    · simp [ht] at hi
    · have hf : s i ≠ cross false := by simpa [ht] using hi
      simp [assignment,h,ht,hf]
  · have bad : s i ≠ word (fun _ => false) i.val := by simpa [encode,word,h] using hi
    simp [assignment,h,bad]

private theorem encoded_product (es : List (V × V)) (w : Fin es.length → Bool → R) (b : Bits es) :
    ∏ i, assignment es w (i,encode es b i) = ∏ j, w j (b j) := by
  classical
  have inj : Function.Injective (marker es) :=
    Function.LeftInverse.injective (edge_marker es)
  have off (i : Frame es) (_ : i ∈ Finset.univ) (out : i ∉ Finset.univ.image (marker es)) :
      assignment es w (i,encode es b i) = 1 := by
    have h : i.val % 6 ≠ 3 := fun eq =>
      out (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,marker_edge es i eq⟩)
    simp [assignment,encode,word,h]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (marker es))) off,
    Finset.prod_image (fun _ _ _ _ h => inj h)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h : (marker es j).val % 6 = 3 := by dsimp [marker]; omega
  have distinct : cross false ≠ cross true := by decide
  rw [marker_value]
  cases b j <;> simp [assignment,h,edge_marker,distinct]

open scoped Classical in
/-- Each feasible cut vector has one visible word, even when many colorings realize it. -/
theorem cut_sum [DecidableEq V] [Algebra ℚ R] (es : List (V × V)) (w : Fin es.length → Bool → R) :
    aeval (assignment es w) (unrestricted _ (compile threeSlot (spokes es))) =
    ∑ b : Bits es, if ∃ f : V → Bool, records (extend b) f es 0 then
      ∏ j, w j (b j) else 0 := by
  classical
  let ws := compile threeSlot (spokes es)
  let accepted (s : Frame es → Name) := feasible (fun i => some (s i)) ws
  let term (s : Frame es → Name) : R :=
    if accepted s then ∏ i, assignment es w (i,s i) else 0
  have expand : aeval (assignment es w) (unrestricted _ ws) = ∑ s, term s := by
    rw [LaminarSlotPolynomial.visible_of_test _ ws (fun s => decide (accepted s))
      (fun _ => by simp [accepted]),map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases ha : accepted s <;> simp [term,ha,map_prod]
  have inj : Function.Injective (encode es) := Function.LeftInverse.injective (read_encode es)
  have off (s : Frame es → Name) (_ : s ∈ Finset.univ) (out : s ∉ Finset.univ.image (encode es)) :
      term s = 0 := by
    have h : s ≠ encode es (readBits es s) := fun eq =>
      out (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,eq.symm⟩)
    simp [term,off_word es w s h]
  rw [expand,← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (encode es))) off,
    Finset.sum_image (fun _ _ _ _ h => inj h)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have iff : accepted (encode es b) ↔ ∃ f : V → Bool, records (extend b) f es 0 :=
    cut_iff es (extend b)
  simp only [term,iff,encoded_product]

end D5.S3.Geometry.AngularReadouts.StarCutProjection
