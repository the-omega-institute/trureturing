/- GID: D5/S3/Combinatorics/Polycubes/Formula42Address
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/Formula42Address
   mirror-E: none(waiver:book-explicit-address-bijections)
   anchors: []
   utility: none
   digest: Binary coproduct addresses, gate nibbles and a 64-bit tile prefix. -/

import D5.S3.Combinatorics.Polycubes.ChairTile64Window
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! The typed address maps and physical bit order of Formula 42. -/

set_option autoImplicit false

namespace Formula42Address

abbrev Brick := Bool × Bool × Bool
abbrev Cell := Brick × Bool
abbrev Gate := Bool × Bool → Bool
abbrev Address := Cell ⊕ (Gate ⊕ (Brick ⊕ Bool))

private def brickIndex (b : Brick) : Nat :=
  b.1.toNat + 2 * b.2.1.toNat + 4 * b.2.2.toNat

private def cellIndex (q : Cell) : Nat :=
  brickIndex q.1 + 8 * q.2.toNat

private def gateIndex (g : Gate) : Nat :=
  (g (false, false)).toNat + 2 * (g (false, true)).toNat +
    4 * (g (true, false)).toNat + 8 * (g (true, true)).toNat

private def decodeCell (n : Nat) : Cell :=
  ((n.testBit 0, n.testBit 1, n.testBit 2), n.testBit 3)

private def decodeGate (n : Nat) : Gate :=
  fun (u, v) => n.testBit (2 * u.toNat + v.toNat)

private def addressIndex : Address → Nat
  | .inl c => cellIndex c
  | .inr (.inl g) => 16 + gateIndex g
  | .inr (.inr (.inl b)) => 32 + brickIndex b
  | .inr (.inr (.inr p)) => 40 + p.toNat

def decodeAddress (i : Fin 42) : Address :=
  if i.val < 16 then .inl (decodeCell i.val)
  else if i.val < 32 then .inr (.inl (decodeGate (i.val - 16)))
  else if i.val < 40 then .inr (.inr (.inl (decodeCell (i.val - 32)).1))
  else .inr (.inr (.inr ((i.val - 40).testBit 0)))

private theorem cell_ok : ∀ c : Cell, cellIndex c < 16 ∧ decodeCell (cellIndex c) = c := by
  decide +kernel

private theorem brick_ok : ∀ b : Brick,
    brickIndex b < 8 ∧ (decodeCell (brickIndex b)).1 = b := by
  decide +kernel

private theorem gate_bit (g : Gate) (a : Bool × Bool) :
    decodeGate (gateIndex g) a = g a := by
  unfold decodeGate gateIndex
  generalize h0 : g (false, false) = b0, h1 : g (false, true) = b1,
    h2 : g (true, false) = b2, h3 : g (true, true) = b3
  rcases a with ⟨u, v⟩
  cases u <;> cases v <;> simp only [h0, h1, h2, h3] <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    rfl

private theorem gate_bound (g : Gate) : gateIndex g < 16 := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  unfold gateIndex
  have := bit (g (false, false))
  have := bit (g (false, true))
  have := bit (g (true, false))
  have := bit (g (true, true))
  omega

private theorem address_bound (x : Address) : addressIndex x < 42 := by
  rcases x with c | g | b | p
  · exact Nat.lt_trans (cell_ok c).1 (by decide)
  · have := gate_bound g
    simp only [addressIndex]
    omega
  · have := (brick_ok b).1
    simp only [addressIndex]
    omega
  · cases p <;> decide

def encodeAddress (x : Address) : Fin 42 := ⟨addressIndex x, address_bound x⟩

private theorem address_right : ∀ i : Fin 42, encodeAddress (decodeAddress i) = i := by
  decide +kernel

private theorem address_left (x : Address) : decodeAddress (encodeAddress x) = x := by
  rcases x with c | g | b | p
  · simpa [decodeAddress, encodeAddress, addressIndex, (cell_ok c).1] using (cell_ok c).2
  · have h := gate_bound g
    simp only [decodeAddress, encodeAddress, addressIndex]
    have hlo : ¬ 16 + gateIndex g < 16 := by omega
    have hhi : 16 + gateIndex g < 32 := by omega
    simp only [hlo, hhi, ite_false, ite_true, Nat.add_sub_cancel_left, Sum.inr.injEq, Sum.inl.injEq]
    exact funext (gate_bit g)
  · have h := (brick_ok b).1
    simp only [decodeAddress, encodeAddress, addressIndex]
    have h0 : ¬ 32 + brickIndex b < 16 := by omega
    have h1 : ¬ 32 + brickIndex b < 32 := by omega
    have h2 : 32 + brickIndex b < 40 := by omega
    simpa only [h0, h1, h2, ite_false, ite_true, Nat.add_sub_cancel_left,
      Sum.inr.injEq, Sum.inl.injEq] using (brick_ok b).2
  · cases p <;> rfl

/-- The decoder reads four consecutive, tagged slices and recovers every input. -/
theorem address_round_trips (i : Fin 42) (x : Address) :
    let encode := encodeAddress
    encode (decodeAddress i) = i ∧ decodeAddress (encode x) = x ∧
    Fintype.card Cell = 16 ∧ Fintype.card Gate = 16 ∧
    Fintype.card Brick = 8 ∧ Fintype.card Bool = 2 ∧ Fintype.card Address = 42 := by
  exact ⟨address_right i, address_left x, by decide, by decide,
    by decide, by decide, by decide⟩

/-- The four bits of a cell, starting at the x coordinate, are the four gate values. -/
def cellToGate (q : Cell) : Gate := decodeGate (cellIndex q)

def gateToCell (g : Gate) : Cell :=
  ((g (false, false), g (false, true), g (true, false)), g (true, true))

private theorem dimension_capacity (d : Nat) : 2 ^ d * 2 = 2 ^ (2 ^ 2 : Nat) ↔ d = 3 := by
  rw [← Nat.pow_succ]
  exact (Nat.pow_right_inj (by decide : 1 < 2)).trans (by omega)

/-- The two nibble maps are inverse. Their canonical examples are NAND and XOR. -/
theorem gate_round_trips (c : Cell) (g : Gate) :
    let toGate := cellToGate
    gateToCell (toGate c) = c ∧ toGate (gateToCell g) = g ∧
    toGate ((true, true, true), false) = (fun a => !(a.1 && a.2)) ∧
    toGate ((false, true, true), false) = (fun a => xor a.1 a.2) ∧
    (∀ d : Nat, 2 ^ d * 2 = 2 ^ (2 ^ 2 : Nat) ↔ d = 3) := by
  refine ⟨(cell_ok c).2, ?_, ?_, ?_, dimension_capacity⟩
  · change decodeGate (gateIndex g) = g
    exact funext (gate_bit g)
  · funext a
    rcases a with ⟨u, v⟩
    cases u <;> cases v <;> rfl
  · funext a
    rcases a with ⟨u, v⟩
    cases u <;> cases v <;> rfl

/-- Physical placement interchanges the two full lower slabs. -/
def slabAddress (i : Fin 42) : Fin 42 :=
  if i.val < 32 then Fin.ofNat 42 (i.val ^^^ 16) else i

private def prefixMask (first count : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 (2 ^ count - 1)) <<< first

private theorem prefixMask_bit (first count i : Nat) (hi : i < 64) :
    (prefixMask first count).getLsbD i = decide (first ≤ i ∧ i < first + count) := by
  simp only [prefixMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  have hd : i - first < 64 := by omega
  simp [hi, hd]
  by_cases h : first ≤ i
  · have hiff : i - first < count ↔ i < first + count := by omega
    simp [h, hiff, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem adjacent_masks (a b c : Nat) :
    prefixMask a b ||| prefixMask (a + b) c = prefixMask a (b + c) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_or, prefixMask_bit _ _ _ hi]
  by_cases h₁ : a ≤ i ∧ i < a + b
  · have h : a ≤ i ∧ i < a + (b + c) := by omega
    simp [h₁, h]
  · by_cases h₂ : a + b ≤ i ∧ i < a + b + c
    · have h : a ≤ i ∧ i < a + (b + c) := by omega
      simp [h₂, h]
    · have h : ¬ (a ≤ i ∧ i < a + (b + c)) := by omega
      simp [h₁, h₂, h]

private theorem disjoint_masks (a b c d : Nat) (h : a + b ≤ c) :
    prefixMask a b &&& prefixMask c d = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, prefixMask_bit _ _ _ hi]
  by_cases h₁ : a ≤ i ∧ i < a + b
  · have h₂ : ¬ (c ≤ i ∧ i < c + d) := by omega
    simp [h₁, h₂]
  · simp [h₁]

private theorem prefix_carry (n : Nat) :
    prefixMask 0 n + (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ n) := by
  rw [prefixMask, BitVec.shiftLeft_zero]
  change BitVec.ofNat 64 (2 ^ n - 1) + BitVec.ofNat 64 1 = _
  rw [BitVec.ofNat_add_ofNat]
  congr
  have hp := Nat.two_pow_pos n
  omega

/-- Low-to-high coordinate order of the four-by-four-by-four tile. -/
def voxelIndex (x y z : Fin 4) : Nat := x.val + 4 * y.val + 16 * z.val

private theorem voxelIndex_lt (x y z : Fin 4) : voxelIndex x y z < 64 := by
  simp only [voxelIndex]
  omega

private theorem slab_geometry (x y z : Fin 4) :
    let i := voxelIndex x y z
    (prefixMask 0 16).getLsbD i = decide (z.val = 0) ∧
    (prefixMask 16 16).getLsbD i = decide (z.val = 1) ∧
    (prefixMask 32 8).getLsbD i = decide (z.val = 2 ∧ y.val < 2) ∧
    (prefixMask 40 2).getLsbD i = decide (z.val = 2 ∧ y.val = 2 ∧ x.val < 2) := by
  dsimp only
  have hi := voxelIndex_lt x y z
  rw [prefixMask_bit 0 16 _ hi, prefixMask_bit 16 16 _ hi,
    prefixMask_bit 32 8 _ hi, prefixMask_bit 40 2 _ hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [decide_eq_decide] <;> unfold voxelIndex <;> omega

private theorem occupied_prefix :
    prefixMask 0 16 ||| prefixMask 16 16 ||| prefixMask 32 8 ||| prefixMask 40 2 =
      prefixMask 0 42 := by
  calc
    _ = prefixMask 0 32 ||| prefixMask 32 8 ||| prefixMask 40 2 := by
      rw [show prefixMask 0 16 ||| prefixMask 16 16 = prefixMask 0 32 from
        adjacent_masks 0 16 16]
    _ = prefixMask 0 40 ||| prefixMask 40 2 := by
      rw [show prefixMask 0 32 ||| prefixMask 32 8 = prefixMask 0 40 from
        adjacent_masks 0 32 8]
    _ = prefixMask 0 42 := adjacent_masks 0 40 2

private theorem pin_geometry (x y z : Fin 4) :
    ((1 : BitVec 64) <<< (ChairTile64Window.position 0).val).getLsbD (voxelIndex x y z) =
      decide (x.val = 2 ∧ y.val = 2 ∧ z.val = 2) := by
  have hpin : (ChairTile64Window.position 0).val = 42 := rfl
  rw [hpin, BitVec.getLsbD_shiftLeft]
  change (_ && _ && (1#64).getLsbD _) = _
  rw [BitVec.getLsbD_one]
  have hi := voxelIndex_lt x y z
  simp only [hi, decide_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [voxelIndex] at *
  omega

/-- The typed address swap and the physical carry agree with the four prefix slabs. -/
theorem prefix_staircase :
    let place := slabAddress
    (∀ i : Fin 42, place (place i) = i ∧
      (i.val < 16 → 16 ≤ (place i).val ∧ (place i).val < 32) ∧
      (16 ≤ i.val → i.val < 32 → (place i).val < 16) ∧
      (32 ≤ i.val → place i = i)) ∧
    let logic := prefixMask 0 16
    let cell := prefixMask 16 16
    let brick := prefixMask 32 8
    let lead := prefixMask 40 2
    let occupied := logic ||| cell ||| brick ||| lead
    let pin := (1 : BitVec 64) <<< (ChairTile64Window.position 0).val
    let body := ~~~ChairTile64Window.windowMask
    let collar := ChairTile64Window.windowMask &&& ~~~pin
    let upperBody := body &&& ~~~occupied
    (∀ x y z : Fin 4,
      let i := voxelIndex x y z
      (logic.getLsbD i = true ↔ z.val = 0) ∧
      (cell.getLsbD i = true ↔ z.val = 1) ∧
      (brick.getLsbD i = true ↔ z.val = 2 ∧ y.val < 2) ∧
      (lead.getLsbD i = true ↔ z.val = 2 ∧ y.val = 2 ∧ x.val < 2) ∧
      (pin.getLsbD i = true ↔ x.val = 2 ∧ y.val = 2 ∧ z.val = 2)) ∧
    (∀ i : Fin 64, (occupied.getLsbD i.val = true ↔ i.val < 42)) ∧
    pin ||| collar = ChairTile64Window.windowMask ∧
    body = 0x33FF33FFFFFFFFFF ∧ collar = 0xCC00C80000000000 ∧
    upperBody = 0x33FF300000000000 ∧
    logic = 0x000000000000FFFF ∧ cell = 0x00000000FFFF0000 ∧
    brick = 0x000000FF00000000 ∧ lead = 0x0000030000000000 ∧
    logic.cpop = 16 ∧ cell.cpop = 16 ∧ brick.cpop = 8 ∧ lead.cpop = 2 ∧
    (logic &&& cell) = 0 ∧ (logic &&& brick) = 0 ∧ (logic &&& lead) = 0 ∧
    (cell &&& brick) = 0 ∧ (cell &&& lead) = 0 ∧ (brick &&& lead) = 0 ∧
    cell.getLsbD 21 = true ∧ occupied = 0x000003FFFFFFFFFF ∧ occupied.cpop = 42 ∧
    (occupied &&& body) = occupied ∧ occupied + 1 = pin ∧
    (~~~occupied) = 0xFFFFFC0000000000 ∧ (~~~occupied).cpop = 22 ∧
    (~~~occupied) = (pin ||| collar ||| upperBody) ∧
    (pin &&& collar) = 0 ∧ (pin &&& upperBody) = 0 ∧ (collar &&& upperBody) = 0 ∧
    pin.cpop = 1 ∧ collar.cpop = 7 ∧ upperBody.cpop = 14 ∧
    Fintype.card Cell + Fintype.card Bool = 18 ∧
    Fintype.card Gate + Fintype.card Brick = 24 ∧
    18 = 2 * (3 ^ 2 : Nat) ∧ 24 = 3 * (2 ^ 3 : Nat) ∧ 42 = 18 + 24 ∧
    21 = 9 + 12 ∧ (~~~(42 : BitVec 6)) = 21 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro x y z
    obtain ⟨h₁, h₂, h₃, h₄⟩ := slab_geometry x y z
    simp only [h₁, h₂, h₃, h₄, pin_geometry x y z, decide_eq_true_eq, iff_self, and_self]
  · intro i
    rw [occupied_prefix, prefixMask_bit 0 42 _ i.isLt]
    simp
  · have separated :
        prefixMask 0 16 &&& prefixMask 16 16 = 0 ∧
        prefixMask 0 16 &&& prefixMask 32 8 = 0 ∧
        prefixMask 0 16 &&& prefixMask 40 2 = 0 ∧
        prefixMask 16 16 &&& prefixMask 32 8 = 0 ∧
        prefixMask 16 16 &&& prefixMask 40 2 = 0 ∧
        prefixMask 32 8 &&& prefixMask 40 2 = 0 :=
      ⟨disjoint_masks 0 16 16 16 (by decide), disjoint_masks 0 16 32 8 (by decide),
        disjoint_masks 0 16 40 2 (by decide), disjoint_masks 16 16 32 8 (by decide),
        disjoint_masks 16 16 40 2 (by decide), disjoint_masks 32 8 40 2 (by decide)⟩
    have carry :
        (prefixMask 0 16 ||| prefixMask 16 16 ||| prefixMask 32 8 ||| prefixMask 40 2) + 1 =
          (1 : BitVec 64) <<< (ChairTile64Window.position 0).val := by
      rw [occupied_prefix, prefix_carry]
      rfl
    rcases separated with ⟨m01, m02, m03, m12, m13, m23⟩
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      m01, m02, m03, m12, m13, m23, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, carry, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

end Formula42Address
