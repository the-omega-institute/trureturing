/- GID: D5/S3/Geometry/AngularReadouts/FourFrameOuterShell
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourFrameOuterShell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The nine words outside cap 2304 use six slots. Deleting these words at any larger cap preserves the obstruction to the standard packed order-five permanent. -/
import D5.S3.Geometry.AngularReadouts.FourFrameRadius

namespace D5.S3.Geometry.AngularReadouts.FourFrameOuterShell
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction FourFrameRadius
open IntervalSlotReader IntervalBlueprintSlots SortedRayRecords FreeSlotPolynomial
set_option autoImplicit false

/-- Enumerate in the order in which lifts are applied, pruning a subtree
    as soon as its growth bound fits the cube. -/
def outsideWords (B : ℕ) : ℕ → Ray → List Word
  | 0,p => if p≤cube B then [] else [[]]
  | n+1,p => if mass p*2^n≤B then [] else (List.finRange 4).flatMap fun d =>
      (outsideWords B n (child p d)).map (d::·)

theorem mem_outside (B : ℕ) (ds : Word) (p : Ray) :
    ds∈outsideWords B ds.length p ↔ ¬ds.foldl child p≤cube B := by
  induction ds generalizing p with
  | nil => by_cases h : p≤cube B <;> simp [outsideWords,h]
  | cons d ds ih =>
    by_cases bound : mass p*2^ds.length≤B
    · simp [outsideWords,bound]
      exact (coarse p d ds).trans (monotone_cube bound)
    · simp [outsideWords,bound,ih,List.mem_flatMap,List.mem_map]

def nine : List Word := ([1,2,3] : List (Fin 4)).flatMap fun last =>
  ([1,2,3] : List (Fin 4)).map fun first => first :: List.replicate 10 0 ++ [last]

set_option maxRecDepth 16000 in
private theorem enumeration : (outsideWords 2304 12 (1,1,1)).map List.reverse=nine := by decide +kernel

theorem at_cap (w : Word) (len : w.length=12) : ¬primitive (encode w)≤cube 2304 ↔ w∈nine := by
  rw [←canonical,←mem_outside,List.length_reverse,len,←enumeration]
  simp

theorem shell (B : ℕ) (lower : 2304≤B) (upper : B<2560) (w : Word) (len : w.length=12) :
    ¬primitive (encode w)≤cube B ↔ w∈nine := by
  constructor
  · intro out
    exact (at_cap w len).mp fun h => out (h.trans (monotone_cube lower))
  · intro member inside
    have endpoints : ∀ w∈nine, ¬primitive (encode w)≤cube 2559 := by decide
    exact endpoints w member (inside.trans (monotone_cube (by omega)))

def alphabet : Finset Name := ([1,3,4,5,6,7] : List ℕ).toFinset.image (fun i => name (i,7))
theorem six : alphabet.card=6 := by decide

private theorem slot_table : ∀ c : Fin 3, ∀ w∈nine,
    ∀ g∈(unpack c w).getD [], name (slot g)∈alphabet := by decide

theorem outside_slots (B : ℕ) (lower : 2304≤B) (c : Fin 3) (gs : Fin 4 → Gate)
    (out : ¬address c (List.ofFn gs)≤cube B) (i : Fin 4) : name (slot (gs i))∈alphabet := by
  let w := word (blocksFor c (List.ofFn gs))
  have len : w.length=12 := by simp [w,size]
  have member := (at_cap w len).mp (fun h => out (h.trans (monotone_cube lower)))
  apply slot_table c w member
  simp only [w,unpack,parse_word,Option.map_some,gates_blocksFor,Option.getD_some,List.mem_ofFn]
  exact ⟨i,rfl⟩

open FullBoxGradient FourFramePacking SaturatedSlotMultiplicity MvPolynomial
open IntervalTape RunCoefficientWitness in
theorem packed_cap {v : ℕ} (B : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s : Name, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ),
      aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l))
    (eq : aeval f (BoxCoefficientTickets.polynomial B 12 c ws row)=Statement.perm ℚ 5) :
    B<2304 := by
  by_contra! lower
  exact PackedPermanentObstruction.native_cut B 4 c ws row f extra alphabet (by rw [six]; decide)
    (outside_slots B lower c) table eq

end D5.S3.Geometry.AngularReadouts.FourFrameOuterShell
