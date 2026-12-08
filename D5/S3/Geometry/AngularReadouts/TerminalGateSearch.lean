/- GID: D5/S3/Geometry/AngularReadouts/TerminalGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TerminalGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflect a complete bounded search on primitive integer rays to exclude gate nine from the last frame of a viable six-gate tape. -/
import D5.S3.Geometry.AngularReadouts.AnchoredGateCover
import D5.S3.Geometry.AngularReadouts.BoundedRawSearch

namespace D5.S3.Geometry.AngularReadouts.TerminalGateSearch
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness
set_option autoImplicit false

def onlyTape : List Gate := [63,15,58,45,52,9]

private def leaf (w : Word) : Bool :=
  match unpack 0 w with
  | none => true
  | some gs => gs.getLast? != some 9 || !(decide (labels gs).Nodup) || gs==onlyTape

private theorem geometry_of_roots
    (roots : ∀ d : Fin 4, d≠0 → BoundedRawSearch.checked 131 leaf 15 [d,3,3] (ray [d,3,3]))
    (pre : List Gate) (len : pre.length=5)
    (fit : cost 0 (pre++[9])≤131) (clean : (labels (pre++[9])).Nodup) : pre++[9]=onlyTape := by
  let gs := pre++[9]
  let ps := word (blocksFor 0 pre)
  let raw := word (blocksFor 0 gs)
  have length : ps.length=15 := by simp only [ps,size,len]
  obtain ⟨d,ne,block,_⟩ := anchor_digits (advance 0 pre)
  have expand : raw=ps++[d,3,3] := by
    dsimp only [raw,gs]
    rw [append_blocks]
    simp only [blocksFor,block,word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,digits,ps]
  have boxed : ray raw≤((131,131,131) : Ray) := by
    change max (ray raw).1 (max (ray raw).2.1 (ray raw).2.2)≤131 at fit
    exact ⟨(max_le_iff.mp fit).1,(max_le_iff.mp (max_le_iff.mp fit).2).1,(max_le_iff.mp (max_le_iff.mp fit).2).2⟩
  have classify := BoundedRawSearch.reaches 131 leaf ps [d,3,3] (length ▸ roots d ne) (expand ▸ boxed)
  rw [← expand] at classify
  have read : unpack 0 raw=some gs := by simp only [raw,unpack,parse_word,Option.map_some,gates_blocksFor]
  simpa [leaf,read,gs,clean] using classify

private theorem last_same (pre : List Gate) (len : pre.length=5) :
    profile (0,0) (pre++[9]) 5=profile (0,0) (pre++[9]) 4 := by
  have five : (pre++[9]).take 5=pre := by rw [← len,List.take_left]
  have six : (pre++[9]).take 6=pre++[9] := List.take_of_length_le (by simp [len])
  change shifted _ (((pre++[9]).take 6).foldl accumulate 1)=shifted _ (((pre++[9]).take 5).foldl accumulate 1)
  rw [five,six,List.foldl_append]
  exact congrArg _ ((by decide : ∀ q : Fin 9, accumulate q 9=q) _)

private theorem roots (d : Fin 4) (hd : d≠0) : BoundedRawSearch.checked 131 leaf 15 [d,3,3] (ray [d,3,3]) := by
  fin_cases d
  · contradiction
  all_goals decide +kernel

/-- Among all six-slot-distinct six-gate tapes ending in nine in the
    131-box at offset zero, only the displayed tape occurs. -/
theorem geometry (pre : List Gate) (len : pre.length=5)
    (fit : cost 0 (pre++[9])≤131) (clean : (labels (pre++[9])).Nodup) : pre++[9]=onlyTape :=
  geometry_of_roots roots pre len fit clean

/-- The remaining tape is dominated by a repeated-slot witness at phase zero. -/
theorem excluded
    (pre : List Gate) (len : pre.length=5) : ¬candidate (pre++[9]) := by
  intro h
  have lt := h.2.2.2 (0,0)
  have top := terminal_bound _ (last_same pre len) 0
  change upper (0,0) (pre++[9])≤132 at top
  have only := geometry pre len (by omega) h.2.1
  rw [only] at lt
  have fail : ¬cost 0 onlyTape<upper (0,0) onlyTape := by decide +kernel
  exact fail lt

end D5.S3.Geometry.AngularReadouts.TerminalGateSearch
