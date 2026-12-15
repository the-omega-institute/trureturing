import Mathlib.Data.Rat.Defs
namespace NativeSlotRows

def weight (i j m : Nat) : ℚ :=
  let cost := fun a => if i = a ∨ j = a ∨ m = a then (1:ℚ) else -(1732050808/1000000000)
  1 + (5316543*cost 4 + 14462702*cost 5)/100000000

def row (v : List ℕ) (i : ℕ) : ℚ :=
  let x := fun k => ((v[k]?.getD 0 : ℕ) : ℚ)
  (List.range v.length).foldl (fun s j => s + x j +
    if i < j then (x i + 2*x j)/weight i j v.length
    else if j < i then 2*(x j + 2*x i)/weight j i v.length else 0) 0

def vectors : List (List ℕ) := [[10000000000],
  [5838503527,10000000000],
  [4867912915,6548212843,10000000000],
  [4605150776,5614861885,7191689464,10000000000],
  [5435368819,6325993545,7565686288,9409683872,10000000000]]

set_option maxHeartbeats 3000000 in
theorem rows : vectors.map List.length = [1,2,3,4,5] ∧
    ∀ v ∈ vectors, ∀ i ∈ List.range v.length,
    0 < v[i]?.getD 0 ∧ row v i < (220298626/10000000:ℚ) * v[i]?.getD 0 ∧
    ∀ j ∈ List.range v.length, i < j → 0 < weight i j v.length := by decide +kernel

theorem constants :
    (1732050808/1000000000:ℚ)^2 > 3 ∧
    (1414213562373/1000000000000:ℚ)^2 < 2 ∧
    (2-1414213562373/1000000000000:ℚ)^2 * (220298626/10000000) <
    (1962592514/1000000000:ℚ)^3 := by decide +kernel

#print axioms rows
#print axioms constants
end NativeSlotRows
