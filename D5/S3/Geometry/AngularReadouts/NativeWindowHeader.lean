/- GID: D5/S3/Geometry/AngularReadouts/NativeWindowHeader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NativeWindowHeader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four frames and two disjoint native colors pin a unique neutral oriented header inside every directed palette and determine the axis ordering of every continuation. -/
import D5.S3.Geometry.AngularReadouts.DirectedRayHeader

namespace D5.S3.Geometry.AngularReadouts.NativeWindowHeader
open BlueprintRayAddress BlueprintAxisInformation IntervalBlueprintSlots IntervalSlotReader IntervalTape
open FreeSlotPolynomial FreeSlotUnique SlotCompletion DirectedRayHeader SortedRayRecords TwoSlotAxisWidths
set_option autoImplicit false

def headWord (g h : Gate) := [g,h,transpose h,transpose g]
def prefixDigits (g h : Gate) := word (blocksFor 0 (headWord g h))
def windows (ws : List Window) : List Window :=
  ⟨0,2,2⟩ :: ⟨2,4,1⟩ :: ws.map (SlotVisibleFrame.move 4)

private def up (s : Name) : Gate := Fin.ofNat 64 (8*s.val.1.val+s.val.2.val)
private def choosePair (a b : Name) : Gate × Gate :=
  let x := up a
  let y := up b
  if modNine x+modNine y=6 then (x,y)
  else if modNine x+modNine (transpose y)=6 then (x,transpose y)
  else if modNine (transpose x)+modNine y=6 then (transpose x,y)
  else (transpose x,transpose y)

theorem available (a b : Name) (hard : isDirected a b=true) :
    ∃ g h, name (slot g)=a ∧ name (slot h)=b ∧ modNine g+modNine h=6 ∧
      ∃ i, chamberTest (prefixDigits g h) i=true := by
  let q := choosePair a b
  refine ⟨q.1,q.2,?_⟩
  exact (show ∀ a b, isDirected a b=true →
    let p := choosePair a b
    name (slot p.1)=a ∧ name (slot p.2)=b ∧ modNine p.1+modNine p.2=6 ∧
      ∃ i, chamberTest (prefixDigits p.1 p.2) i=true by decide +kernel) a b hard

theorem neutral (g h : Gate) (q : Fin 9) : (headWord g h).foldl accumulate q=q := by
  change accumulate (accumulate (accumulate (accumulate q g) h) (transpose h)) (transpose g)=q
  rw [(same_slot_neutral h _).2,(same_slot_neutral g _).2]

private theorem exactly (g h x y : Gate) (v : Fin 9) (value : modNine g+modNine h=v) (nz : v≠0)
    (gx : slot g=slot x) (hy : slot h=slot y) :
    [x,y].foldl accumulate 1=1+v ↔ x=g ∧ y=h := by
  rw [readPair,add_right_inj]
  constructor
  · intro sum
    have signs : ∀ a b x y : Fin 9, (x=a ∨ x= -a) → (y=b ∨ y= -b) →
        a+b≠0 → x+y=a+b → x=a ∧ y=b := by decide
    obtain ⟨a,b⟩ := signs _ _ _ _ (options _ _ gx) (options _ _ hy) (value ▸ nz) (sum.trans value.symm)
    exact ⟨resolve _ _ gx.symm a,resolve _ _ hy.symm b⟩
  · rintro ⟨rfl,rfl⟩; exact value

private theorem localWindows (x y z u : Gate) (gs : List Gate) (ws : List Window) :
    tests (x::y::z::u::gs) (windows ws) ↔
    ([x,y].foldl accumulate 1=7 ∧ [z,u].foldl accumulate 1=4 ∧ tests gs ws) := by
  have shift (w : Window) : slice (x::y::z::u::gs) (SlotVisibleFrame.move 4 w)=slice gs w := by
    simp [slice,SlotVisibleFrame.move,Nat.add_comm 4 w.first,Nat.add_comm 4 w.last]
  simp only [tests,windows,List.forall_mem_cons,List.forall_mem_map,shift]
  rfl

/-- A candidate may use any ordered gates with the four specified unordered
    slots. The two windows select exactly the intended orders. -/
theorem locks (g h x y z u : Gate) (sum : modNine g+modNine h=6)
    (gx : slot g=slot x) (hy : slot h=slot y) (hz : slot h=slot z) (gu : slot g=slot u)
    (gs : List Gate) (ws : List Window) :
    tests (x::y::z::u::gs) (windows ws) ↔
      x=g ∧ y=h ∧ z=transpose h ∧ u=transpose g ∧ tests gs ws := by
  have inv : ∀ g, modNine (transpose g) = -modNine g := by decide
  have negsum : modNine (transpose h)+modNine (transpose g)=3 := by
    rw [inv,inv,← neg_add_rev,sum]; decide
  have first := exactly g h x y 6 sum (by decide) gx hy
  have last := exactly (transpose h) (transpose g) z u 3 negsum (by decide)
    ((same_slot_neutral h 0).1.trans hz) ((same_slot_neutral g 0).1.trans gu)
  rw [localWindows]
  change ( [x,y].foldl accumulate 1=1+(6:Fin 9) ∧ [z,u].foldl accumulate 1=1+(3:Fin 9) ∧ _) ↔ _
  rw [first,last]
  tauto

theorem sorted_read (g h : Gate) (i : Fin 6) (cert : chamberTest (prefixDigits g h) i=true) (gs : List Gate) :
    let full := headWord g h ++ gs
    readGates (gs.length+4) 0 (axes (key (encode (word (blocksFor 0 full)))) (undo i))=some full := by
  dsimp only
  obtain ⟨ds,eq⟩ : ∃ ds, word (blocksFor 0 (headWord g h++gs))=prefixDigits g h++ds := ⟨_,rfl⟩
  have e : axes (key (encode (word (blocksFor 0 (headWord g h++gs))))) (undo i) =
      encode (word (blocksFor 0 (headWord g h++gs))) := by rw [eq,encode_append,restore_word _ _ cert]
  rw [e]
  rw [show gs.length+4=(headWord g h++gs).length by simp [headWord]]
  exact read_encoded 0 _

end D5.S3.Geometry.AngularReadouts.NativeWindowHeader
