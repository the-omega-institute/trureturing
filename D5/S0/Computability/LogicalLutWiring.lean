/- GID: D5/S0/Computability/LogicalLutWiring
    generality: G
    mirror-B: D5/B/S0/Computability/LogicalLutWiring
    mirror-E: none(waiver:symbolic-readout-equivalence)
    anchors: []
    utility: none
    digest: Selecting one bit commutes with evaluating a list of bitwise NAND gates. -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.BitVec

namespace LogicalLutWiring

abbrev Word := BitVec 64
abbrev Gate := Nat × Nat

/-- Append a fresh NAND wire for each gate. Invalid references read the fallback. -/
def evaluateWith (nand : α → α → α) (fallback : α)
    (wires : List α) (gates : List Gate) : List α :=
  gates.foldl
    (fun acc (a, b) => acc ++ [nand (acc[a]?.getD fallback) (acc[b]?.getD fallback)]) wires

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
    rcases g with ⟨a,b⟩
    simp only [evaluateWith, List.foldl_cons] at ih ⊢
    rw [ih, List.map_append, List.map_cons, List.map_nil, h,
      ← map_read f fallback wires a, ← map_read f fallback wires b]

/-- Selecting an address in every word commutes with the whole NAND evaluation. -/
theorem evaluation_at_address :
    let read := fun (m : Fin 64) (word : Word) => selectLUT word m
    ∀ (m : Fin 64) (wires : List Word) (gates : List Gate),
      (evaluateWith (fun a b => ~~~(a &&& b)) 0 wires gates).map (read m) =
        evaluateWith (fun a b => !(a && b)) false (wires.map (read m)) gates := by
  intro read m wires gates
  have hnand (a b : Word) : read m (~~~(a &&& b)) = !(read m a && read m b) := by
    simp [read, selectLUT]
  have hzero : read m 0 = false := by simp [read, selectLUT]
  rw [map_evaluateWith (read m) (fun a b => ~~~(a &&& b))
    (fun a b => !(a && b)) hnand, hzero]

end LogicalLutWiring
