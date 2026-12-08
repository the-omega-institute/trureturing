/- GID: D5/S3/Geometry/AngularReadouts/PenultimateGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PenultimateGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly one candidate tape has gate nine in its fifth frame. -/
import D5.S3.Geometry.AngularReadouts.TerminalGateSearch

namespace D5.S3.Geometry.AngularReadouts.PenultimateGateSearch
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness BoundedSlotPermanent
set_option autoImplicit false

/-- Maximum candidate cost allowed by a phase chosen using the final gate. -/
def cap (g : Gate) := if g.val%9=3 then 255 else if g.val%9=6 then 170 else 50

theorem cap_of_candidate (pre : List Gate) (g : Gate) (len : pre.length=4)
    (h : candidate (pre++[9,g])) : cost 0 (pre++[9,g])≤cap g := by
  let gs := pre++[9,g]
  let q := pre.foldl accumulate 1
  have four : gs.take 4=pre := by dsimp only [gs]; rw [← len,List.take_left]
  have five : gs.take 5=pre++[9] := by simp [gs,List.take_append,len]
  have six : gs.take 6=gs := List.take_of_length_le (by simp [gs,len])
  have gate9 : ∀ x : Fin 9, accumulate x 9=x := by decide
  have ends (t : Phase) : profile t gs 3=shifted t q ∧ profile t gs 4=shifted t q ∧
      profile t gs 5=shifted t (accumulate q g) := by
    change shifted t ((gs.take 4).foldl accumulate 1)=_ ∧ shifted t ((gs.take 5).foldl accumulate 1)=_ ∧
      shifted t ((gs.take 6).foldl accumulate 1)=_
    rw [four,five,six]
    simp only [gs,List.foldl_append,List.foldl_cons,List.foldl_nil,gate9,q,and_self]
  have choose : ∀ (x : Fin 9) (k : Gate), ∃ t : Phase,
      tailLimit (shifted t (accumulate x k)-shifted t x)≤cap k+1 := by decide
  obtain ⟨t,bound⟩ := choose q g
  obtain ⟨e₃,e₄,e₅⟩ := ends t
  have hi := penultimate_bound (profile t gs) (e₄.trans e₃.symm) 0
  change upper t gs≤_ at hi
  rw [e₄,e₅] at hi
  have lt : cost 0 gs<upper t gs := h.2.2.2 t
  change cost 0 gs≤cap g
  omega

private def tailWord (d : Fin 4) (g : Gate) : Word := d::3::3::digits (fromGate 1 g)

private def leaf (w : Word) : Bool :=
  match unpack 0 w with
  | none => true
  | some gs => gs[4]? != some 9 || !(decide (labels gs).Nodup) || gs==first ||
      decide (∃ t : Phase, upper t gs≤cost 0 gs)

private theorem classify_of_roots
    (roots : ∀ (g : Gate) (d : Fin 4), d≠0 →
      BoundedRawSearch.checked (cap g) leaf 12 (tailWord d g) (ray (tailWord d g)))
    (pre : List Gate) (g : Gate) (len : pre.length=4) (h : candidate (pre++[9,g])) :
    pre++[9,g]=first := by
  let gs := pre++[9,g]
  let ps := word (blocksFor 0 pre)
  let raw := word (blocksFor 0 gs)
  have length : ps.length=12 := by simp only [ps,size,len]
  let c := advance 0 pre
  obtain ⟨d,ne,block,next⟩ := anchor_digits c
  have expand : raw=ps++tailWord d g := by
    dsimp only [raw,gs]
    rw [append_blocks]
    change (blocksFor 0 pre ++ fromGate c 9 :: blocksFor (frameRead c (fromGate c 9)).2 [g]).flatMap digits=_
    rw [next,block,List.flatMap_append]
    simp [blocksFor,ps,word,digits,tailWord]
  have fit := cap_of_candidate pre g len h
  change max (ray raw).1 (max (ray raw).2.1 (ray raw).2.2)≤cap g at fit
  have boxed : ray raw≤((cap g,cap g,cap g) : Ray) :=
    ⟨(max_le_iff.mp fit).1,(max_le_iff.mp (max_le_iff.mp fit).2).1,(max_le_iff.mp (max_le_iff.mp fit).2).2⟩
  have checked := BoundedRawSearch.reaches (cap g) leaf ps (tailWord d g)
    (length ▸ roots g d ne) (expand ▸ boxed)
  rw [← expand] at checked
  have read : unpack 0 raw=some gs := by simp only [raw,unpack,parse_word,Option.map_some,gates_blocksFor]
  have idx : gs[4]?=some 9 := by simp [gs,len]
  have no : ¬∃ t : Phase, upper t gs≤cost 0 gs := fun ⟨t,le⟩ => (h.2.2.2 t).not_ge le
  have clean : (labels gs).Nodup := h.2.1
  simpa [leaf,read,idx,clean,no] using checked

private abbrev Root (g : Gate) := ∀ d : Fin 4, d≠0 →
    BoundedRawSearch.checked (cap g) leaf 12 (tailWord d g) (ray (tailWord d g))

private def gateAt (r k : Fin 8) : Gate := ⟨8*r.val+k.val,by omega⟩

private theorem row0 : ∀ k, Root (gateAt 0 k) := by decide +kernel
private theorem row1 : ∀ k, Root (gateAt 1 k) := by decide +kernel
private theorem row2 : ∀ k, Root (gateAt 2 k) := by decide +kernel
private theorem row3 : ∀ k, Root (gateAt 3 k) := by decide +kernel
private theorem row4 : ∀ k, Root (gateAt 4 k) := by decide +kernel
private theorem row5 : ∀ k, Root (gateAt 5 k) := by decide +kernel
private theorem row6 : ∀ k, Root (gateAt 6 k) := by decide +kernel
private theorem row7 : ∀ k, Root (gateAt 7 k) := by decide +kernel

private theorem roots (g : Gate) : Root g := by
  let r : Fin 8 := ⟨g.val/8,by omega⟩
  let k : Fin 8 := ⟨g.val%8,by omega⟩
  have eq : g=gateAt r k := Fin.ext (by dsimp [gateAt,r,k]; omega)
  have rows (i : Fin 8) : ∀ j, Root (gateAt i j) := by
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
  exact eq ▸ rows r k

/-- Both directions hold: the surviving tape passes the nine phase tests. -/
theorem classify (pre : List Gate) (g : Gate) (len : pre.length=4) :
    candidate (pre++[9,g]) ↔ pre++[9,g]=first :=
  ⟨classify_of_roots roots pre g len,fun eq => eq ▸ examples_viable.1⟩

/-- The four remaining positions suffice for the two-tape cover. -/
theorem cover_of_four (check : ∀ (pre tail : List Gate),
    pre.length<4 → pre.length+tail.length=5 →
    (let p := address 1 tail
     4*mass p+2*p.2.1+3*p.2.2≤822 ∧ (pre=[] → 2*mass p+p.2.1+2*p.2.2≤274)) →
    candidate (pre++9::tail) → pre++9::tail=first ∨ pre++9::tail=second)
    (a : SaturatedWindowObstruction.WordIndex 5) (h : candidate (gatesOf a)) :
    gatesOf a=first ∨ gatesOf a=second := by
  apply cover_of_positions _ a h
  intro _ pre tail _ len bound cand
  by_cases small : pre.length<4
  · exact check pre tail small len bound cand
  cases tail with
  | nil => exact False.elim (TerminalGateSearch.excluded pre (by simpa using len) cand)
  | cons g rest =>
    simp only [List.length_cons] at len
    have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    exact Or.inl ((classify pre g (by simp at len; omega)).mp cand)

end D5.S3.Geometry.AngularReadouts.PenultimateGateSearch
