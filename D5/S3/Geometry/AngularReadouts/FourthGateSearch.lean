/- GID: D5/S3/Geometry/AngularReadouts/FourthGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourthGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two terminal residue increments and exact primitive suffix searches exclude gate nine from frame four. -/
import D5.S3.Geometry.AngularReadouts.PenultimateGateSearch

namespace D5.S3.Geometry.AngularReadouts.FourthGateSearch
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness BoundedSlotPermanent
set_option autoImplicit false

/-- Equal low trits fix a color increment. If the first and last low trits
    agree, they fix the sum instead. Independent classes can share a color. -/
private def residueLimit (r s : Fin 9) : ℕ :=
  let hi (v : Fin 9) : Fin 3 := ⟨v.val/3, by omega⟩
  if r.val%3=0 then
    if s.val%3=0 then fourthLimit (hi r) (hi s) else fourthLimit (hi r) 0
  else if s.val%3=0 then fourthLimit 0 (hi s)
  else if (r+s).val%3=0 then ![20,111,81] (hi (r+s))
  else 20

def cap (g k : Gate) := residueLimit (modNine g) (modNine k)-1

theorem cap_of_candidate (pre : List Gate) (g k : Gate) (len : pre.length=3)
    (h : candidate (pre++[9,g,k])) : cost 0 (pre++[9,g,k])≤cap g k := by
  let gs := pre++[9,g,k]
  let q := pre.foldl accumulate 1
  let r := modNine g
  let s := modNine k
  have three : gs.take 3=pre := by dsimp only [gs]; rw [← len,List.take_left]
  have four : gs.take 4=pre++[9] := by simp [gs,List.take_append,len]
  have five : gs.take 5=pre++[9,g] := by simp [gs,List.take_append,len]
  have six : gs.take 6=gs := List.take_of_length_le (by simp [gs,len])
  have ends (t : Phase) :
      profile t gs 2=shifted t q ∧ profile t gs 3=shifted t q ∧
      profile t gs 4=shifted t (q+r) ∧ profile t gs 5=shifted t (q+r+s) := by
    change shifted t ((gs.take 3).foldl accumulate 1)=_ ∧ shifted t ((gs.take 4).foldl accumulate 1)=_ ∧
      shifted t ((gs.take 5).foldl accumulate 1)=_ ∧ shifted t ((gs.take 6).foldl accumulate 1)=_
    rw [three,four,five,six]
    simp only [gs,List.foldl_append,fold_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,show modNine 9=0 by decide,zero_add,add_assoc,r,s,q,and_self]
  have choose : ∀ (u a b : Fin 9), ∃ t : Phase,
      fourthLimit (shifted t (u+a)-shifted t u) (shifted t (u+a+b)-shifted t (u+a)) ≤
        (residueLimit a b-1)+1 := by decide +kernel
  obtain ⟨t,bound⟩ := choose q r s
  obtain ⟨e₂,e₃,e₄,e₅⟩ := ends t
  have hi := fourth_bound (profile t gs) (e₃.trans e₂.symm) 0
  change upper t gs≤_ at hi
  rw [e₃,e₄,e₅] at hi
  have lt := h.2.2.2 t
  change cost 0 gs<upper t gs at lt
  change cost 0 gs≤residueLimit r s-1
  omega

private def tailWord (d : Fin 4) (g k : Gate) : Word := d::3::3::word (blocksFor 1 [g,k])

private def leaf (w : Word) : Bool :=
  match unpack 0 w with
  | none => true
  | some gs => gs[3]? != some 9 || !(decide (labels gs).Nodup) ||
      decide (∃ t : Phase, upper t gs≤cost 0 gs)

private abbrev Root (g k : Gate) := ∀ d : Fin 4, d≠0 →
    BoundedRawSearch.checked (cap g k) leaf 9 (tailWord d g k) (ray (tailWord d g k))

private theorem excluded_of_roots (roots : ∀ g k, Root g k)
    (pre : List Gate) (g k : Gate) (len : pre.length=3) : ¬candidate (pre++[9,g,k]) := by
  intro h
  let gs := pre++[9,g,k]
  let ps := word (blocksFor 0 pre)
  let raw := word (blocksFor 0 gs)
  have length : ps.length=9 := by simp only [ps,size,len]
  let c := advance 0 pre
  obtain ⟨d,ne,block,next⟩ := anchor_digits c
  have expand : raw=ps++tailWord d g k := by
    dsimp only [raw,gs]
    rw [append_blocks]
    change (blocksFor 0 pre ++ fromGate c 9 :: blocksFor (frameRead c (fromGate c 9)).2 [g,k]).flatMap digits=_
    rw [next,block,List.flatMap_append]
    rfl
  have fit := cap_of_candidate pre g k len h
  change max (ray raw).1 (max (ray raw).2.1 (ray raw).2.2)≤cap g k at fit
  have boxed : ray raw≤((cap g k,cap g k,cap g k) : Ray) :=
    ⟨(max_le_iff.mp fit).1,(max_le_iff.mp (max_le_iff.mp fit).2).1,(max_le_iff.mp (max_le_iff.mp fit).2).2⟩
  have checked := BoundedRawSearch.reaches (cap g k) leaf ps (tailWord d g k)
    (length ▸ roots g k d ne) (expand ▸ boxed)
  rw [← expand] at checked
  have read : unpack 0 raw=some gs := by simp only [raw,unpack,parse_word,Option.map_some,gates_blocksFor]
  have idx : gs[3]?=some 9 := by simp [gs,len]
  have no : ¬∃ t : Phase, upper t gs≤cost 0 gs := fun ⟨t,le⟩ => (h.2.2.2 t).not_ge le
  have clean : (labels gs).Nodup := h.2.1
  simp [leaf,read,idx,clean,no] at checked

private theorem roots : ∀ g k, Root g k := by decide +kernel

/-- Gate nine cannot occur in frame four of a candidate six-gate tape. -/
theorem excluded (pre : List Gate) (g k : Gate) (len : pre.length=3) :
    ¬candidate (pre++[9,g,k]) := excluded_of_roots roots pre g k len

theorem cover_of_three (check : ∀ (pre tail : List Gate),
    pre.length<3 → pre.length+tail.length=5 →
    (let p := address 1 tail
     4*mass p+2*p.2.1+3*p.2.2≤822 ∧ (pre=[] → 2*mass p+p.2.1+2*p.2.2≤274)) →
    candidate (pre++9::tail) → pre++9::tail=first ∨ pre++9::tail=second)
    (a : SaturatedWindowObstruction.WordIndex 5) (h : candidate (gatesOf a)) :
    gatesOf a=first ∨ gatesOf a=second := by
  apply PenultimateGateSearch.cover_of_four _ a h
  intro pre tail lt len bound cand
  by_cases early : pre.length<3
  · exact check pre tail early len bound cand
  have three : pre.length=3 := by omega
  have two : tail.length=2 := by omega
  obtain ⟨g,k,rfl⟩ := List.length_eq_two.mp two
  exact False.elim (excluded pre g k three cand)

end D5.S3.Geometry.AngularReadouts.FourthGateSearch
