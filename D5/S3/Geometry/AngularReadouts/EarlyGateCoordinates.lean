/- GID: D5/S3/Geometry/AngularReadouts/EarlyGateCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/EarlyGateCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted integer coordinate ranges cover all primitive suffixes at the two earliest anchor positions. -/
import D5.S3.Geometry.AngularReadouts.ThirdGateSearch
import D5.S3.Geometry.AngularReadouts.PhaseCostLookup

namespace D5.S3.Geometry.AngularReadouts.EarlyGateCoordinates
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader
open SlotBoxIncidence ReverseRayBox IntervalBlueprintSlots SortedRayRecords AnchoredGateCover
open TernaryWindowWitness ShiftedPrefixWitness
set_option autoImplicit false

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allBelow f k

theorem visit (f : ℕ → Bool) (n i : ℕ) (lt : i<n) (ok : allBelow f n=true) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : i=n
    · exact eq ▸ head
    · exact ih (by omega) tail

theorem extend_checked (f : ℕ → Bool) (n : ℕ) (head : f n=true) (tail : allBelow f n=true) :
    allBelow f (n+1)=true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

/- Compile each coordinate slice in a separate theorem so the kernel can
    release its reduction cache. The final theorem joins their proofs in order. -/
open Lean in
macro "certify_coordinate_slices " name:ident " using " f:ident " below " bound:num : command => do
  let mut cmds := #[]
  let mut prev ← `(term| rfl)
  for i in [:bound.getNat] do
    let here := mkIdent (name.getId.appendAfter s!"_through_{i}")
    let k := quote i
    let count := quote (i+1)
    let cmd ← `(command| private theorem $here : allBelow $f $count=true :=
      extend_checked $f $k (by decide +kernel) $prev)
    cmds := cmds.push cmd.raw
    prev ← `(term| $here)
  let doneCmd ← `(command| private theorem $name : allBelow $f $bound=true := $prev)
  return ⟨mkNullNode (cmds.push doneCmd.raw)⟩

/-- For a fixed first coordinate, enumerate the two remaining coordinates
    up to the intercepts of b*y+c*z≤room. -/
def slice (b c room : ℕ) (f : ℕ → ℕ → Bool) :=
  allBelow (fun y => allBelow (f y) ((room-b*y)/c+1)) (room/b+1)

theorem in_slice (b c room y z : ℕ) (hb : 0<b) (hc : 0<c) (f : ℕ → ℕ → Bool)
    (bound : b*y+c*z≤room) (ok : slice b c room f=true) : f y z=true := by
  have hy : y≤room/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; omega)
  have hz : z≤(room-b*y)/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have row := visit (fun i => allBelow (f i) ((room-b*i)/c+1)) (room/b+1) y (by omega) ok
  exact visit (f y) ((room-b*y)/c+1) z (by omega) row

/-- The reader discards triples with no primitive suffix at the specified
    depth. A suffix arising from a gate word is always reconstructed. -/
def decode (frames : ℕ) (p : Ray) := (primitiveRead (3*frames) p).bind (unpack 1)

theorem decode_address (tail : List Gate) :
    decode tail.length (address 1 tail)=some tail := by
  have read := (primitive_iff (3*tail.length) (address 1 tail) (word (blocksFor 1 tail))).mpr ⟨size ..,rfl⟩
  simp only [decode,read,Option.bind_some,unpack,parse_word,Option.map_some,gates_blocksFor]

def dominated (lo : ℕ) (gs : List Gate) : Bool :=
  decide (PhaseCostLookup.lookup (0,0) gs≤lo) ||
    decide (∃ t : Phase, PhaseCostLookup.lookup t gs≤lo)

theorem not_dominated (gs : List Gate) (len : gs.length=6) (lo : ℕ)
    (low : lo≤cost 0 gs) (h : candidate gs) : dominated lo gs=false := by
  have all (t : Phase) : lo<PhaseCostLookup.lookup t gs :=
    (PhaseCostLookup.exact_cost t gs len) ▸ low.trans_lt (h.2.2.2 t)
  have no : ¬∃ t : Phase, PhaseCostLookup.lookup t gs≤lo := fun ⟨t,le⟩ => (all t).not_ge le
  simp [dominated,no,(all (0,0)).not_ge]

def firstPoint (x y z : ℕ) : Bool :=
  match decode 5 (x,y,z) with
  | none => true
  | some tail => !(decide (labels (9::tail)).Nodup) || dominated (2*x+3*y+4*z) (9::tail)

def firstSlice (x : ℕ) := slice 3 4 (274-2*x) (firstPoint x)

theorem first_of_slices (rows : ∀ x : Fin 138, firstSlice x=true)
    (tail : List Gate) (len : tail.length=5) : ¬candidate (9::tail) := by
  intro h
  let p := address 1 tail
  have lo := (suffix_budget [] tail (cost 0 (9::tail)) 0 le_rfl).2 rfl
  change 2*mass p+p.2.1+2*p.2.2≤cost 0 (9::tail) at lo
  have low : 2*p.1+3*p.2.1+4*p.2.2≤cost 0 (9::tail) := by unfold mass at lo; omega
  have box := low.trans h.2.2.1
  have bound := rows ⟨p.1,by omega⟩
  have ok := in_slice 3 4 (274-2*p.1) p.2.1 p.2.2 (by decide) (by decide) (firstPoint p.1) (by omega) bound
  have read : decode 5 p=some tail := len ▸ decode_address tail
  have fail := not_dominated (9::tail) (by simp [len]) _ low h
  simp [firstPoint,read,h.2.1,fail] at ok

end D5.S3.Geometry.AngularReadouts.EarlyGateCoordinates
