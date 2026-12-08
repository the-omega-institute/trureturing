/- GID: D5/S3/Geometry/AngularReadouts/TerminalGateSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TerminalGateSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflect a complete bounded search on primitive integer rays to exclude gate nine from the last frame of a viable six-gate tape. -/
import D5.S3.Geometry.AngularReadouts.AnchoredGateCover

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

/-- Traverse the four raw predecessors of a suffix, keeping its primitive coordinates. -/
private def scan : ℕ → Word → ℕ → ℕ → ℕ → Bool
  | 0,w,x,y,z => if x≤131 ∧ y≤131 ∧ z≤131 then leaf w else true
  | n+1,w,x,y,z =>
    let m := x+y+z
    if m>393 then true else
    let a := x+z
    let b := x+y
    let c := y+z
    (if a%2=0 ∧ b%2=0 then scan n (0::w) (a/2) (b/2) (c/2)
     else scan n (0::w) a b c) &&
      scan n (1::w) m y z && scan n (2::w) z m y && scan n (3::w) y z m

private def checked (n : ℕ) (w : Word) (p : Ray) := scan n w p.1 p.2.1 p.2.2=true

private theorem child (n : ℕ) (w : Word) (p : Ray) (d : Fin 4)
    (ok : checked (n+1) w p) (bound : mass p≤393) :
    checked n (d::w) (ReverseRayBox.step d p) := by
  obtain ⟨x,y,z⟩ := p
  change x+y+z≤393 at bound
  simp only [checked,scan,gt_iff_lt,ite_eq_right (Nat.not_lt.mpr bound),Bool.and_eq_true] at ok
  fin_cases d
  · change scan n (0::w) _ _ _=true
    have h := ok.1.1.1
    by_cases even : (x+z)%2=0 ∧ (x+y)%2=0
    · have ev : 2∣x+z ∧ 2∣x+y ∧ 2∣y+z := by omega
      simpa [ReverseRayBox.step,lift,ev.1,ev.2.1,ev.2.2] using
        (show scan n (0::w) ((x+z)/2) ((x+y)/2) ((y+z)/2)=true from by simpa only [ite_eq_left even] using h)
    · have no : ¬(2∣x+z ∧ 2∣x+y ∧ 2∣y+z) := by omega
      simpa [checked,ReverseRayBox.step,lift,no] using
        (show scan n (0::w) (x+z) (x+y) (y+z)=true from by simpa only [ite_eq_right even] using h)
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.1.1.2
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.1.2
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.2

/-- Pruning uses the suffix mass; a prefix outside the cube may still
    return to it, so the coordinate cutoff itself is applied only at leaves. -/
private theorem reaches (pre w : Word) (ok : checked pre.length w (ray w))
    (box : ray (pre++w)≤((131,131,131) : Ray)) : leaf (pre++w)=true := by
  induction pre using List.reverseRecOn generalizing w with
  | nil =>
    change (if _ then leaf w else true)=true at ok
    rwa [ite_eq_left (show (ray w).1≤131 ∧ (ray w).2.1≤131 ∧ (ray w).2.2≤131 from box)] at ok
  | append_singleton pre d ih =>
    have h₁ := suffix_mass (pre++[d]) w
    obtain ⟨hx,hy,hz⟩ := box
    have boxed : ray ((pre++[d])++w)≤((131,131,131) : Ray) := ⟨hx,hy,hz⟩
    let r := ray ((pre++[d])++w)
    change r.1≤131 at hx
    change r.2.1≤131 at hy
    change r.2.2≤131 at hz
    have limit : mass (ray w)≤393 := h₁.trans (show mass r≤393 by unfold mass; omega)
    have childOk := child pre.length w (ray w) d (by simpa only [List.length_append,List.length_singleton] using ok) limit
    rw [← ray_cons] at childOk
    simpa only [List.append_assoc,List.singleton_append] using
      ih (d::w) childOk (by simpa only [List.append_assoc,List.singleton_append] using boxed)

private theorem geometry_of_roots
    (roots : ∀ d : Fin 4, d≠0 → checked 15 [d,3,3] (ray [d,3,3]))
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
  have classify := reaches ps [d,3,3] (length ▸ roots d ne) (expand ▸ boxed)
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

private theorem roots (d : Fin 4) (hd : d≠0) : checked 15 [d,3,3] (ray [d,3,3]) := by
  fin_cases d
  · contradiction
  all_goals unfold checked; decide +kernel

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
