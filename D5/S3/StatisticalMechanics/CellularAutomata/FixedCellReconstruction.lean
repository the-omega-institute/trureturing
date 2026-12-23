/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reconstruction of a Boolean cell, synchronous world and two-step nested cell from retained frames and controls. -/

import Init.Data.BitVec.Lemmas
import Mathlib.Logic.Equiv.Basic

/-!
# Reconstruction of second-order Boolean cells

The phase is supplied as a permutation of the six-bit control.
The local force uses four fixed two-input modes for each coordinate.
The two-frame state supplies the old current frame to a synchronous
field reconstruction after the forward update.
-/

set_option autoImplicit false

namespace FixedCellReconstruction

abbrev Frame := BitVec 3
abbrev Control := BitVec 6
abbrev Cell := Frame × Frame × Control

def past (h : Cell) : Frame := h.1
def current (h : Cell) : Frame := h.2.1
def control (h : Cell) : Control := h.2.2

def bits (x y z : Bool) : Frame :=
  (BitVec.ofBool z ++ BitVec.ofBool y) ++ BitVec.ofBool x

def gate (n : Frame) (axis : Nat) (m : BitVec 2) : Bool :=
  let a := n.getLsbD ((axis + 1) % 3)
  let b := n.getLsbD ((axis + 2) % 3)
  if m = 0 then false else if m = 1 then true else if m = 2 then a else !(a && b)

def force (n : Frame) (u : Control) : Frame :=
  bits (gate n 0 (u.extractLsb' 0 2)) (gate n 1 (u.extractLsb' 2 2))
    (gate n 2 (u.extractLsb' 4 2))

def cellStep (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) : Cell :=
  (current h, (past h ^^^ force (current h) (control h)) ^^^ e, phase (control h ^^^ δ))

def cellUndo (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) : Cell :=
  let u := phase.symm (control h) ^^^ δ
  ((current h ^^^ force (past h) u) ^^^ e, past h, u)

private theorem xor_twice {w : Nat} (a b : BitVec w) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_twice_pair {w : Nat} (a b c : BitVec w) :
    ((((a ^^^ b) ^^^ c) ^^^ b) ^^^ c) = a := by
  rw [BitVec.xor_assoc (a ^^^ b) c b, BitVec.xor_comm c b, ← BitVec.xor_assoc,
    xor_twice, xor_twice]

/-- A known field and rewrite give two-sided reconstruction of all three slots. -/
theorem cell_roundtrip (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) :
    let forward := cellStep phase e δ
    cellUndo phase e δ (forward h) = h ∧
    forward (cellUndo phase e δ h) = h := by
  dsimp only
  rcases h with ⟨p,n,u⟩
  constructor <;>
    simp only [cellUndo, cellStep, current, control, past, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, xor_twice, xor_twice_pair]

private theorem archive_step (phase : Control ≃ Control) (e : Frame) (δ : Control)
    (h : Cell) : past (cellStep phase e δ h) = current h := rfl

abbrev World (ι : Type) := ι → Cell

/-- A synchronous field depends only on the old current frame at each site. -/
def worldStep {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) : World ι :=
  fun i => cellStep phase (mix (fun j => current (w j)) i) (δ i) (w i)

def worldUndo {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) : World ι :=
  fun i => cellUndo phase (mix (fun j => past (w j)) i) (δ i) (w i)

/-- The stored old currents recover the entire field in the inverse direction. -/
theorem world_roundtrip {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) :
    let forward := worldStep phase mix δ
    worldUndo phase mix δ (forward w) = w ∧
    forward (worldUndo phase mix δ w) = w := by
  dsimp only
  constructor
  · funext i
    exact (cell_roundtrip phase (mix (fun j => current (w j)) i) (δ i) (w i)).1
  · have hc : (fun j => current (worldUndo phase mix δ w j)) =
        (fun j => past (w j)) := rfl
    funext i
    unfold worldStep
    rw [hc]
    exact (cell_roundtrip phase (mix (fun j => past (w j)) i) (δ i) (w i)).2

/-- The child stores the rewrite for the parent after two local child steps. -/
def childStep (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) : Cell × Cell :=
  let c := cellStep phase (current s.1) 0 (cellStep phase (current s.1) 0 s.2)
  (cellStep phase e (control c ^^^ 42) s.1, c)

def childUndo (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) : Cell × Cell :=
  (cellUndo phase e (control s.2 ^^^ 42) s.1,
    cellUndo phase (past s.1) 0 (cellUndo phase (past s.1) 0 s.2))

/-- Both directions restore the two cells using only the new parent and child states. -/
theorem child_roundtrip (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) :
    let forward := childStep phase e
    childUndo phase e (forward s) = s ∧
    forward (childUndo phase e s) = s := by
  dsimp only
  rcases s with ⟨m,c⟩
  constructor
  · simp only [childUndo, childStep, archive_step, (cell_roundtrip _ _ _ _).1]
  · have hc : current (cellUndo phase e (control c ^^^ 42) m) = past m := rfl
    simp only [childUndo, childStep, hc, (cell_roundtrip _ _ _ _).2]

end FixedCellReconstruction
