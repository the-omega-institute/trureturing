/- GID: D5/S3/Geometry/AngularReadouts/AnchoredGateCover
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AnchoredGateCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six possible positions of gate nine reduce the cover to boxed suffixes with an explicit affine mass bound. -/
import D5.S3.Geometry.AngularReadouts.ShiftedPrefixWitness

namespace D5.S3.Geometry.AngularReadouts.AnchoredGateCover
open BlueprintRayAddress ProjectiveRayTerminal ReverseRayBox PrimitiveGateReduction
open IntervalBlueprintSlots IntervalTape IntervalSlotReader FreeSlotPolynomial
open SlotBoxIncidence TernaryBoxPermanent TernaryWindowWitness ShiftedPrefixWitness
open BoundedSlotPermanent SortedRayRecords
set_option autoImplicit false

private def advance : Fin 3 → List Gate → Fin 3
  | c,[] => c
  | c,g::gs => advance (frameRead c (fromGate c g)).2 gs

private theorem append_blocks (xs ys : List Gate) (c : Fin 3) :
    blocksFor c (xs++ys)=blocksFor c xs ++ blocksFor (advance c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons g xs ih => simp only [List.cons_append,blocksFor,advance,ih]

/-- At gate 9 the incoming offset selects the first corner. The other two
    corners are always 3, and the outgoing offset is always 1. -/
theorem anchor_digits : ∀ c : Fin 3, ∃ d : Fin 4, d≠0 ∧
    fromGate c 9=(d,3,3) ∧ (frameRead c (fromGate c 9)).2=1 := by decide

private theorem gate_mass (d : Fin 4) (p : Ray) (ne : d≠0) :
    let q := ReverseRayBox.step d (ReverseRayBox.step 3 (ReverseRayBox.step 3 p))
    mass q=4*mass p+2*p.2.1+3*p.2.2 ∧ max q.1 (max q.2.1 q.2.2)=2*mass p+p.2.1+2*p.2.2 := by
  fin_cases d
  · contradiction
  all_goals simp [ReverseRayBox.step,lift,mass,max_def]
  all_goals (try split_ifs) <;> omega

/-- The cap bounds the suffix even before any earlier digits have been
    generated. At the first position the maximum-coordinate bound is exact. -/
theorem suffix_budget (pre tail : List Gate) (B : ℕ) (c : Fin 3)
    (fit : cost c (pre++9::tail)≤B) :
    let p := address 1 tail
    4*mass p+2*p.2.1+3*p.2.2≤3*B ∧
      (pre=[] → 2*mass p+p.2.1+2*p.2.2≤B) := by
  let p := address 1 tail
  let start := advance c pre
  let before := word (blocksFor c pre)
  let after := word (blocksFor 1 tail)
  obtain ⟨d,ne,digitsEq,next⟩ := anchor_digits start
  have expanded : word (blocksFor c (pre++9::tail))=before++d::3::3::after := by
    rw [append_blocks]
    change (blocksFor c pre ++ fromGate start 9 :: blocksFor (frameRead start (fromGate start 9)).2 tail).flatMap digits=_
    rw [next,digitsEq,List.flatMap_append]; rfl
  let q := ray (d::3::3::after)
  have exactGate : mass q=4*mass p+2*p.2.1+3*p.2.2 ∧
      max q.1 (max q.2.1 q.2.2)=2*mass p+p.2.1+2*p.2.2 := by
    have norm : q=ReverseRayBox.step d (ReverseRayBox.step 3 (ReverseRayBox.step 3 p)) := by
      simp only [q,ray_cons]; rfl
    rw [norm]
    exact gate_mass d p ne
  let root : Ray := address c (pre++9::tail)
  have rootEq : root=ray (before++d::3::3::after) := congrArg (fun w => primitive (encode w)) expanded
  change max root.1 (max root.2.1 root.2.2)≤B at fit
  obtain ⟨hx,hy,hz⟩ := (by simpa only [max_le_iff] using fit : root.1≤B ∧ root.2.1≤B ∧ root.2.2≤B)
  have growth : mass q ≤ mass root := rootEq ▸ suffix_mass before (d::3::3::after)
  refine ⟨exactGate.1 ▸ growth.trans (by unfold mass; omega),?_⟩
  intro empty
  have noDigits : before=[] := by simp [before,empty,blocksFor,word]
  have eq : root=q := by simpa only [noDigits,List.nil_append] using rootEq
  rw [eq,exactGate.2] at fit
  exact fit

/-- Only five unconstrained gates remain. Both the anchor position and
    the suffix's geometric pruning condition are enforced in each case. -/
theorem cover_of_positions (check : ∀ (i : Fin 6) (pre tail : List Gate),
    pre.length=i.val → pre.length+tail.length=5 →
    (let p := address 1 tail
     4*mass p+2*p.2.1+3*p.2.2≤822 ∧ (pre=[] → 2*mass p+p.2.1+2*p.2.2≤274)) →
    candidate (pre++9::tail) → pre++9::tail=first ∨ pre++9::tail=second)
    (a : SaturatedWindowObstruction.WordIndex 5) (h : candidate (gatesOf a)) :
    gatesOf a=first ∨ gatesOf a=second := by
  obtain ⟨g,mem,atSlot⟩ := List.mem_map.mp h.1
  have only : ∀ k : Gate, name (slot k)=rare → k=9 := by decide
  obtain rfl := only g atSlot
  obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp mem
  have len : (gatesOf a).length=6 := by simp [gatesOf]
  rw [eq] at h len ⊢
  simp only [List.length_append,List.length_cons] at len
  exact check ⟨pre.length,by omega⟩ pre tail rfl (by omega) (suffix_budget pre tail 274 0 h.2.2.1) h

end D5.S3.Geometry.AngularReadouts.AnchoredGateCover
