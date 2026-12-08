/- GID: D5/S3/Geometry/AngularReadouts/BoundedSlotDepth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoundedSlotDepth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Truncating the packed reader at twice the coordinate cap preserves arbitrary pinned-slot and interval decisions, with central defaults beyond the cutoff. -/
import D5.S3.Geometry.AngularReadouts.PinnedFreeSuffix

namespace D5.S3.Geometry.AngularReadouts.BoundedSlotDepth
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots IntervalSlotReader
open FreeSlotPolynomial SparseSlotOrientations SparsePinnedRay PinnedFreeSuffix
open SingleTerminalSlot SlotCompletion IntervalTape IntervalRayColoring
set_option autoImplicit false
variable {n : ℕ}

/-- Keep the original pin indices and window endpoints. Every index beyond
    the retained read has the central gate, whose residue is zero. -/
def check (m : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) : Bool :=
  match (BinaryDepthReader.primitiveAt (3*m) p).bind (BinaryDepthWindows.gateRuns c) with
  | none => false
  | some rs =>
    ws.all (fun w => decide (PackedSlotQueries.windowValue rs w=obs w.color)) &&
      ps.entries.all (fun x => decide (slot ((gateAt rs x.1.val).getD 63)=readName x.2))

private def good (ps : Pins n) (ws : List Window) (gs : List Gate) :=
  tests gs ws ∧ ∀ x ∈ ps.entries, slot (gs[x.1.val]?.getD 63)=readName x.2

private theorem check_iff (m : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    check m ps ws c p=true ↔ ∃ ks : List Block, ks.length=m ∧ p=primitive (encode (word ks)) ∧ good ps ws (gates c ks) := by
  have parsed (w : Word) (ks : List Block) : w=word ks ↔ SortedRayRecords.parse w=some ks :=
    ⟨fun eq => eq ▸ SortedRayRecords.parse_word ks,SortedRayRecords.parse_inverse w ks⟩
  have read (ks : List Block) : primitiveRead (3*m) p=some (word ks) ↔ ks.length=m ∧ p=primitive (encode (word ks)) := by
    rw [primitive_iff,SortedRayRecords.word_size]; simp
  simp_rw [← and_assoc,← read,← BinaryDepthReader.primitive_exact]
  cases h : BinaryDepthReader.primitiveAt (3*m) p with
  | none => simp [check,h]
  | some o =>
    simp only [Option.map_some,Option.some.injEq,parsed]
    have eq := BinaryDepthWindows.gates_exact c o
    cases hr : BinaryDepthWindows.gateRuns c o <;> cases hk : SortedRayRecords.parse o.view.1 <;>
      simp_all [check,good,List.all_eq_true,gateAt_exact,PackedSlotQueries.tests_exact]

private theorem ordinary (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    check n ps ws c p=true ↔ SparsePinnedRay.verify ps ws c p=true := by
  rw [check_iff,verify_iff,Reads]
  apply exists_congr
  intro ks
  rw [primitive_iff,SortedRayRecords.word_size,Nat.mul_right_inj (by decide : (3:ℕ)≠0)]
  rw [and_assoc]
  apply and_congr_right
  intro len
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  have inside : x.1.val<(gates c ks).length := by rw [gates_length,len]; exact x.1.isLt
  rw [List.getElem?_eq_getElem inside]
  simp

private theorem good_pad (ps : Pins n) (ws : List Window) (gs : List Gate) :
    good ps ws (gs++[63]) ↔ good ps ws gs := by
  have pref (j : ℕ) : prefixValue (gs++[63]) j=prefixValue gs j := by
    unfold prefixValue
    by_cases h : j≤gs.length
    · rw [List.take_append_of_le_length h]
    · rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by omega),List.foldl_append]
      exact (by decide : ∀ q : Fin 9, accumulate q 63=q) _
  have testsEq : tests (gs++[63]) ws ↔ tests gs ws := by
    apply forall_congr'
    intro w
    apply forall_congr'
    intro _
    by_cases h : w.first≤w.last
    · simp only [slice,endpoint_difference _ _ _ h,pref]
    · simp [slice,Nat.sub_eq_zero_of_le (by omega : w.last≤w.first)]
  have lookup (j : ℕ) : (gs++[63])[j]?.getD 63=gs[j]?.getD 63 := by
    by_cases h : j<gs.length
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : gs.length≤j)]
      cases j-gs.length <;> rfl
  simp only [good,testsEq,lookup]

private theorem pad_gates (ks : List Block) (c : Fin 3) :
    gates c (ks++[(0,0,0)])=gates c ks++[63] := by
  induction ks generalizing c with
  | nil => exact congrArg (fun g : Gate => [g]) ((by decide : ∀ d : Fin 3, (frameRead d (0,0,0)).1=63) c)
  | cons b ks ih => simp only [List.cons_append,gates,ih]

private theorem pad_ray (ks : List Block) :
    primitive (encode (word (ks++[(0,0,0)])))=primitive (encode (word ks)) := by
  simpa only [word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,digits] using pad (word ks)

private theorem step (m : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray)
    (deep : potential p≤3*m) : check (m+1) ps ws c p=true ↔ check m ps ws c p=true := by
  simp only [check_iff]
  constructor
  · rintro ⟨ks,sz,pt,ok⟩
    induction ks using List.reverseRecOn with
    | nil => simp at sz
    | append_singleton ks b _ =>
      have len : ks.length=m := by simpa using sz
      obtain rfl := block_zero ks [] b p (by simpa only [len] using deep) pt
      exact ⟨ks,len,pt.trans (pad_ray ks),(good_pad ..).mp (pad_gates ks c ▸ ok)⟩
  · rintro ⟨ks,len,pt,ok⟩
    exact ⟨ks++[(0,0,0)],by simp [len],pt.trans (pad_ray ks).symm,pad_gates ks c ▸ (good_pad ..).mpr ok⟩

/-- The packed verifier can use min(n,2B) frames for every tested triple in
    the box, including arbitrary or reversed windows and late pin indices. -/
theorem cutoff (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray)
    (box : p≤((B,B,B) : Ray)) : check (min n (2*B)) ps ws c p=SparsePinnedRay.verify ps ws c p := by
  apply Bool.eq_iff_iff.mpr
  rw [← ordinary]
  by_cases h : n≤2*B
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega : 2*B≤n)]
    have deep : potential p≤3*(2*B) := by
      change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
      unfold potential mass
      omega
    have add (k : ℕ) : check (2*B+k) ps ws c p=true ↔ check (2*B) ps ws c p=true := by
      induction k with
      | zero => rfl
      | succ k ih => exact (step (2*B+k) ps ws c p (deep.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))).trans ih
    simpa only [Nat.add_sub_of_le (by omega : 2*B≤n)] using (add (n-2*B)).symm

/-- Decide the existence of a primitive coordinate witness for the given
    offset by scanning the finite box at the truncated frame depth. -/
def feasible (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) : Bool :=
  decide (∃ p ∈ Finset.Iic ((B,B,B) : Ray), check (min n (2*B)) ps ws c p=true)

theorem feasible_iff (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    feasible B ps ws c=true ↔ ∃ p : Ray, p≤(B,B,B) ∧ SparsePinnedRay.verify ps ws c p=true := by
  simp only [feasible,decide_eq_true_eq,Finset.mem_Iic]
  apply exists_congr
  intro p
  exact and_congr_right fun box => by rw [cutoff B ps ws c p box]

end D5.S3.Geometry.AngularReadouts.BoundedSlotDepth
