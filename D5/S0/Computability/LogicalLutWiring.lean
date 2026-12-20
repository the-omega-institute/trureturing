/- GID: D5/S0/Computability/LogicalLutWiring
    generality: I
    mirror-B: none(waiver:implementation-specific-finite-wiring)
    mirror-E: none(waiver:implementation-specific-finite-wiring)
    anchors: []
    utility: none
    digest: The two NAND cones and the exact six-input logical LUT word used by §38.47. -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.BitVec

namespace LogicalLutWiring

abbrev Word := BitVec 64
abbrev Gate := Nat × Nat

def table (f : Fin 64 → Bool) : Word :=
  (List.finRange 64).foldl
    (fun word m => if f m then word ||| ((1 : Word) <<< m.val) else word) 0

def scalar (m : Fin 64) : Bool :=
  (if m.val.testBit 0 then xor (m.val.testBit 1) (m.val.testBit 2)
    else m.val.testBit 3 && m.val.testBit 4) ^^ m.val.testBit 5

def inputs : List Word :=
  0 :: ~~~(0 : Word) :: (List.range 6).map (fun axis => table (fun m => m.val.testBit axis))

def evaluateWith (nand : α → α → α) (fallback : α)
    (wires : List α) (gates : List Gate) : List α :=
  gates.foldl
    (fun acc (a, b) => acc ++ [nand (acc[a]?.getD fallback) (acc[b]?.getD fallback)]) wires

def evaluate (gates : List Gate) : List Word :=
  evaluateWith (fun a b => ~~~(a &&& b)) 0 inputs gates

def firstCone : List Gate :=
  [(3,4), (3,8), (4,8), (9,10), (5,6), (12,12), (2,11), (2,2),
    (15,13), (14,16), (17,7), (17,18), (7,18), (19,20)]

def secondCone : List Gate :=
  [(3,4), (3,8), (4,8), (9,10), (5,6), (12,12), (11,7), (11,14),
    (7,14), (15,16), (13,7), (13,18), (7,18), (19,20), (2,17), (2,2),
    (23,21), (22,24)]

def topological (gates : List Gate) : Prop :=
  ∀ i : Fin gates.length, gates[i].1 < 8 + i.val ∧ gates[i].2 < 8 + i.val

def selectLUT (word : Word) (m : Fin 64) : Bool :=
  (word >>> m.val).getLsbD 0

private theorem map_read (f : α → β) (fallback : α) (values : List α) (i : ℕ) :
    (values.map f)[i]?.getD (f fallback) = f (values[i]?.getD fallback) := by
  rw [List.getElem?_map]
  cases values[i]? <;> rfl

private theorem map_evaluateWith (f : α → β) (gateA : α → α → α) (gateB : β → β → β)
    (h : ∀ a b, f (gateA a b) = gateB (f a) (f b)) (fallback : α)
    (wires : List α) (gates : List Gate) :
    (evaluateWith gateA fallback wires gates).map f =
      evaluateWith gateB (f fallback) (wires.map f) gates := by
  induction gates generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨a, b⟩
    simp only [evaluateWith, List.foldl_cons] at ih ⊢
    rw [ih, List.map_append, List.map_cons, List.map_nil, h,
      ← map_read f fallback wires a, ← map_read f fallback wires b]

private theorem input_selects :
    ∀ m : Fin 64, inputs.map (fun w => selectLUT w m) =
      false :: true :: (List.range 6).map (fun axis => m.val.testBit axis) := by
  decide +kernel

private theorem evaluation_at_address (m : Fin 64) (gates : List Gate) :
    (evaluate gates).map (fun w => selectLUT w m) =
      evaluateWith (fun a b => !(a && b)) false
        (false :: true :: (List.range 6).map (fun axis => m.val.testBit axis)) gates := by
  unfold evaluate
  rw [map_evaluateWith (fun w => selectLUT w m) (fun a b => ~~~(a &&& b))
    (fun a b => !(a && b)) (fun a b => by simp [selectLUT, m.isLt])]
  rw [input_selects]
  simp [selectLUT]

/-- The two topological NAND cones compute the same six-input LUT word.
The table uses bit 0 as the least significant input and records all 64 cases. -/
theorem logical_lut_init :
    topological firstCone ∧
    topological secondCone ∧
    (evaluate firstCone)[21]? = some 0x82D7D7D77D282828 ∧
    (evaluate secondCone)[25]? = some 0x82D7D7D77D282828 ∧
    table scalar = 0x82D7D7D77D282828 ∧
    (∀ m : Fin 64, selectLUT 0x82D7D7D77D282828 m = scalar m) ∧
    ((List.finRange 64).filter (selectLUT 0x82D7D7D77D282828)).length = 32 := by
  have h1 : topological firstCone := by
    unfold topological
    decide +kernel
  have h2 : topological secondCone := by
    unfold topological
    decide +kernel
  have h3 : (evaluate firstCone)[21]? = some 0x82D7D7D77D282828 := by decide +kernel
  have h4 : (evaluate secondCone)[25]? = some 0x82D7D7D77D282828 := by decide +kernel
  have h5 : table scalar = 0x82D7D7D77D282828 := by decide +kernel
  have h6 : ∀ m : Fin 64, selectLUT 0x82D7D7D77D282828 m = scalar m := by decide +kernel
  have h7 : ((List.finRange 64).filter (selectLUT 0x82D7D7D77D282828)).length = 32 := by decide +kernel
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

#print axioms logical_lut_init

end LogicalLutWiring
