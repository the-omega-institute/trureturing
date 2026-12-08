/- GID: D5/S3/Geometry/AngularReadouts/ThirdGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThirdGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The only candidate with gate nine in frame three is classified using the three terminal residue increments. -/
import D5.S3.Geometry.AngularReadouts.FourthGateSearch

namespace D5.S3.Geometry.AngularReadouts.ThirdGateSearch
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness BoundedSlotPermanent
set_option autoImplicit false

/-- Each row packs nine 9-bit coordinate caps for the final three
    modulo-nine increments. The phase bound below validates every entry
    against all starting residues and the repeated-slot witness table. -/
private def rows : Fin 9 → Fin 9 → ℕ :=
  ![![28390854392056527719430, 28390855306850211990534, 28390854393843234134022, 208192819456397932517420, 207840780741103052655622, 28741342529457009213446, 151414605465624707612704, 151172384283673442651142, 28630662067626092006406],
    ![28390855095743976573958, 28390855308224601539078, 156144375904888674342945, 208192820898955715696684, 208089811786098131612678, 123328266465965349814298, 151413706504917859188768, 151356851726265964039174, 29008820322099210488838],
    ![28390854393430917267974, 156144377625555655213601, 155894749431323660146694, 208192819459213954676268, 278861989123447435834394, 123188673136827959885830, 151413704749135207391776, 344789410573910105656326, 28630662771313540860934],
    ![156144375901539002499617, 156144377731107299017249, 156144375905093356385825, 279166757880782880798267, 278925904456130732769825, 156384183574478167779873, 534672593935024206963313, 401707433925535169004065, 156623991249223098319393],
    ![155894749429536953732102, 28639886351845290947590, 123023895189161459086874, 279028316699441145075756, 208025248183695574043654, 28870469737972976095750, 533925389858140508930080, 151172384285047832199686, 156596321132083218235937],
    ![28639885437051606676486, 123023895399855383393306, 122838185001214184806406, 208331170036949277780524, 273953911501278096395270, 28741343233144458067974, 152160797880684470379552, 387540333949162128425505, 156134557105106518019078],
    ![123023895188771959223322, 123023897159088895702042, 123023895192612331110426, 454237529371743579324512, 453589548989639220016154, 123669531231343874712602, 387993199253678824399954, 387476420692370218562586, 123540404027638271194138],
    ![122838184999427478391814, 28575322749442733378566, 28390854396660732687366, 401809845781817491216428, 207840780742477442204166, 156245832993926822536225, 387532031739115633393696, 151421415328668521608198, 123079235423238013596698],
    ![28575321834649049107462, 28390856749409471302662, 28390855097530682988550, 208570977710938294081580, 208090407213087530172961, 156245237566937435226118, 151874873353108249919520, 151358095247051292423194, 123077992674997042678790]]

private def residueCap (a b c : Fin 9) := (rows a b >>> (9*c.val))%512

def cap (g k l : Gate) := residueCap (modNine g) (modNine k) (modNine l)

theorem cap_of_candidate (pre : List Gate) (g k l : Gate) (len : pre.length=2)
    (h : candidate (pre++[9,g,k,l])) : cost 0 (pre++[9,g,k,l])≤cap g k l := by
  let gs := pre++[9,g,k,l]
  let q := pre.foldl accumulate 1
  let r := modNine g
  let s := modNine k
  let u := modNine l
  have two : gs.take 2=pre := by dsimp only [gs]; rw [← len,List.take_left]
  have three : gs.take 3=pre++[9] := by simp [gs,List.take_append,len]
  have four : gs.take 4=pre++[9,g] := by simp [gs,List.take_append,len]
  have five : gs.take 5=pre++[9,g,k] := by simp [gs,List.take_append,len]
  have six : gs.take 6=gs := List.take_of_length_le (by simp [gs,len])
  have ends (t : Phase) :
      profile t gs 1=shifted t q ∧ profile t gs 2=shifted t q ∧
      profile t gs 3=shifted t (q+r) ∧ profile t gs 4=shifted t (q+r+s) ∧
      profile t gs 5=shifted t (q+r+s+u) := by
    change shifted t ((gs.take 2).foldl accumulate 1)=_ ∧ shifted t ((gs.take 3).foldl accumulate 1)=_ ∧
      shifted t ((gs.take 4).foldl accumulate 1)=_ ∧ shifted t ((gs.take 5).foldl accumulate 1)=_ ∧
      shifted t ((gs.take 6).foldl accumulate 1)=_
    rw [two,three,four,five,six]
    simp only [gs,List.foldl_append,fold_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,show modNine 9=0 by decide,zero_add,add_assoc,r,s,u,q,and_self]
  have choose : ∀ (p a b c : Fin 9), ∃ t : Phase,
      thirdLimit (shifted t (p+a)-shifted t p) (shifted t (p+a+b)-shifted t (p+a))
        (shifted t (p+a+b+c)-shifted t (p+a+b)) ≤ residueCap a b c+1 := by decide +kernel
  obtain ⟨t,bound⟩ := choose q r s u
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := ends t
  have hi := third_bound (profile t gs) (e₂.trans e₁.symm) 0
  change upper t gs≤_ at hi
  rw [e₂,e₃,e₄,e₅] at hi
  have lt := h.2.2.2 t
  change cost 0 gs<upper t gs at lt
  change cost 0 gs≤residueCap r s u
  omega

private def tailWord (d : Fin 4) (g k l : Gate) : Word := d::3::3::word (blocksFor 1 [g,k,l])

private def leaf (w : Word) : Bool :=
  match unpack 0 w with
  | none => true
  | some gs => gs[2]? != some 9 || !(decide (labels gs).Nodup) || gs==second ||
      decide (∃ t : Phase, upper t gs≤cost 0 gs)

private abbrev Root (g k l : Gate) :=
  let p := address 1 [g,k,l]
  4*mass p+2*p.2.1+3*p.2.2≤3*cap g k l → ∀ d : Fin 4, d≠0 →
    BoundedRawSearch.checked (cap g k l) leaf 6 (tailWord d g k l) (ray (tailWord d g k l))

private theorem classify_of_roots (roots : ∀ g k l, Root g k l)
    (pre : List Gate) (g k l : Gate) (len : pre.length=2) (h : candidate (pre++[9,g,k,l])) : pre++[9,g,k,l]=second := by
  let gs := pre++[9,g,k,l]
  let ps := word (blocksFor 0 pre)
  let raw := word (blocksFor 0 gs)
  have length : ps.length=6 := by simp only [ps,size,len]
  let c := advance 0 pre
  obtain ⟨d,ne,block,next⟩ := anchor_digits c
  have expand : raw=ps++tailWord d g k l := by
    dsimp only [raw,gs]
    rw [append_blocks]
    change (blocksFor 0 pre ++ fromGate c 9 :: blocksFor (frameRead c (fromGate c 9)).2 [g,k,l]).flatMap digits=_
    rw [next,block,List.flatMap_append]
    rfl
  have fit := cap_of_candidate pre g k l len h
  have budget := (suffix_budget pre [g,k,l] (cap g k l) 0 fit).1
  change max (ray raw).1 (max (ray raw).2.1 (ray raw).2.2)≤cap g k l at fit
  have boxed : ray raw≤((cap g k l,cap g k l,cap g k l) : Ray) :=
    ⟨(max_le_iff.mp fit).1,(max_le_iff.mp (max_le_iff.mp fit).2).1,(max_le_iff.mp (max_le_iff.mp fit).2).2⟩
  have checked := BoundedRawSearch.reaches (cap g k l) leaf ps (tailWord d g k l)
    (length ▸ roots g k l budget d ne) (expand ▸ boxed)
  rw [← expand] at checked
  have read : unpack 0 raw=some gs := by simp only [raw,unpack,parse_word,Option.map_some,gates_blocksFor]
  have idx : gs[2]?=some 9 := by simp [gs,len]
  have no : ¬∃ t : Phase, upper t gs≤cost 0 gs := fun ⟨t,le⟩ => (h.2.2.2 t).not_ge le
  have clean : (labels gs).Nodup := h.2.1
  simpa [leaf,read,idx,clean,no] using checked


private def gateAt (r k : Fin 8) : Gate := ⟨8*r.val+k.val,by omega⟩

private theorem row0 : ∀ k a b, Root (gateAt 0 k) a b := by decide +kernel
private theorem row1 : ∀ k a b, Root (gateAt 1 k) a b := by decide +kernel
private theorem row2 : ∀ k a b, Root (gateAt 2 k) a b := by decide +kernel
private theorem row3 : ∀ k a b, Root (gateAt 3 k) a b := by decide +kernel
private theorem row4 : ∀ k a b, Root (gateAt 4 k) a b := by decide +kernel
private theorem row5 : ∀ k a b, Root (gateAt 5 k) a b := by decide +kernel
private theorem row6 : ∀ k a b, Root (gateAt 6 k) a b := by decide +kernel
private theorem row7 : ∀ k a b, Root (gateAt 7 k) a b := by decide +kernel

private theorem roots (g : Gate) : ∀ a b, Root g a b := by
  let r : Fin 8 := ⟨g.val/8,by omega⟩
  let k : Fin 8 := ⟨g.val%8,by omega⟩
  have eq : g=gateAt r k := Fin.ext (by dsimp [gateAt,r,k]; omega)
  have rows (i : Fin 8) : ∀ j a b, Root (gateAt i j) a b := by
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

/-- All three choices of the anchor digit and all six preceding raw digits
    are covered for each of the three terminal gates. -/
theorem classify (pre : List Gate) (g k l : Gate) (len : pre.length=2) :
    candidate (pre++[9,g,k,l]) ↔ pre++[9,g,k,l]=second :=
  ⟨classify_of_roots roots pre g k l len,fun eq => eq ▸ examples_viable.2⟩

/-- Only positions one and two remain in the cover of all candidate tapes. -/
theorem cover_of_two_positions (check : ∀ (pre tail : List Gate),
    pre.length<2 → pre.length+tail.length=5 →
    (let p := address 1 tail
     4*mass p+2*p.2.1+3*p.2.2≤822 ∧ (pre=[] → 2*mass p+p.2.1+2*p.2.2≤274)) →
    candidate (pre++9::tail) → pre++9::tail=first ∨ pre++9::tail=second)
    (a : SaturatedWindowObstruction.WordIndex 5) (h : candidate (gatesOf a)) :
    gatesOf a=first ∨ gatesOf a=second := by
  apply FourthGateSearch.cover_of_three _ a h
  intro pre tail lt len bound cand
  by_cases early : pre.length<2
  · exact check pre tail early len bound cand
  have two : pre.length=2 := by omega
  have three : tail.length=3 := by omega
  obtain ⟨g,k,l,rfl⟩ := List.length_eq_three.mp three
  exact Or.inr ((classify pre g k l two).mp cand)

end D5.S3.Geometry.AngularReadouts.ThirdGateSearch
