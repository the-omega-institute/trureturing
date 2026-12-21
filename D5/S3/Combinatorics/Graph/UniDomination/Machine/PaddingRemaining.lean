import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCutoffTransducer
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellEvaluator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram

/-- The exact finite prime-search interval for the graph order. -/
theorem firstWithin_paddingPrime (d m : Nat) :
    let b := paddingPrimeBound d m
    firstWithin (fun q => decide q.Prime) (b+1) b = some (paddingPrime d m) := by
  let b := paddingPrimeBound d m
  let q := paddingPrime d m
  have h := paddingPrime_spec d m
  apply firstWithin_eq_some.mpr
  refine ⟨by omega, by omega, decide_eq_true h.2.1, ?_⟩
  intro p hp hlt
  apply decide_eq_false
  intro hprime
  have hle : q ≤ p := by
    unfold q paddingPrime
    exact Nat.find_min' _ ⟨by change b < p; omega, hprime⟩
  omega

/-- The outstanding finite instruction contracts, with the cell contract
stated directly on the matrix payload and natural counters. -/
theorem padWord_polyTime_of_remaining_programs (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {Seed Cell : Type} (seed : Program 14 Seed) (cell : Program 14 Cell)
    (es : Encoding Seed) (ec : Encoding Cell)
    (seedCost cellCost : Nat → Nat)
    (hsPoly : PolynomialBound seedCost) (hcPoly : PolynomialBound cellCost)
    (hseed : ∀ m (A : AdjacencyMatrix m), ∃ u ≤ seedCost m,
      Exec seed seed.start (cutoffOutput m (List.ofFn A.bits)) u
        (true, crossingInput d m (List.ofFn A.bits)))
    (hcell : ∀ m (A : AdjacencyMatrix m),
      let q := paddingPrime d m
      let t := paddingIsolates a d m hd h₁ h₄
      let n := paddedOrder m q t
      let data := List.ofFn A.bits
      let frame := emissionFrame a d m hd h₁ h₄ data
      ∀ i f acc, i < n*n →
        ∃ u ≤ cellCost m, Exec cell cell.start (cellState frame i f acc) u
          (flatCellFromCounters m q t data i, cellState frame i f acc)) :
    PolyTime (padWord a d hd h₁ h₄) := by
  refine padWord_polyTime_of_primeSeed_and_cell a d hd h₁ h₄ seed cell
    es ec seedCost cellCost hsPoly hcPoly hseed ?_
  intro m A
  dsimp only
  intro i f acc hi
  exact (flatCellFromCounters_eq A (paddingPrime d m) (paddingIsolates a d m hd h₁ h₄) i) ▸
    hcell m A i f acc hi

#print axioms firstWithin_paddingPrime
#print axioms padWord_polyTime_of_remaining_programs
#print axioms cutoffWord_polyTime
#print axioms exec_firstCrossing
#print axioms exec_crossingAndEmission
#print axioms flatCellFromCounters_eq

end GraphDomination45946.MachinePadding

namespace GraphDomination45946.MachinePadding
open Complexity StackProgram

/-- A uniform instruction bound for a cell of the counted emitter. -/
def paddingCellCost (d m : Nat) : Nat :=
  800*(32*(paddingOrderCoefficient d*(m+1)+1)^2+1)

theorem paddingCellCost_polynomial (d : Nat) : PolynomialBound (paddingCellCost d) :=
  let hlin := PolynomialBound.identity.add (PolynomialBound.constant 1)
  let horder := (PolynomialBound.constant (paddingOrderCoefficient d)).mul hlin
  let hsize := (PolynomialBound.constant 32).mul ((horder.add (PolynomialBound.constant 1)).pow 2)
  (PolynomialBound.constant 800).mul (hsize.add (PolynomialBound.constant 1))

/-- The finite cell evaluator discharges the exact row-major emitter contract. -/
theorem exec_paddingCell (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    (m : Nat) (A : AdjacencyMatrix m) :
    let q := paddingPrime d m
    let t := paddingIsolates a d m hd h₁ h₄
    let n := paddedOrder m q t
    let data := List.ofFn A.bits
    let frame := emissionFrame a d m hd h₁ h₄ data
    ∀ i f acc, i < n*n →
      ∃ u ≤ paddingCellCost d m,
        Exec finiteCellEvaluator.program finiteCellEvaluator.program.start (cellState frame i f acc) u
          (flatCellFromCounters m q t data i, cellState frame i f acc) := by
  let q := paddingPrime d m
  let t := paddingIsolates a d m hd h₁ h₄
  let n := paddedOrder m q t
  let data := List.ofFn A.bits
  let w := sourceCutoffNat m+q+2+t
  let frame := emissionFrame a d m hd h₁ h₄ data
  dsimp only
  intro i f acc hi
  change i < n*n at hi
  let r := cellState frame i f acc
  let B := 32*(n+1)^2
  have hq : 0 < q := (paddingPrime_spec d m).2.1.pos
  have hm : m ≤ n := by unfold n paddedOrder; omega
  have ht : t ≤ n := by unfold n paddedOrder; omega
  have ho : polarityOrder q ≤ n := by unfold n paddedOrder; omega
  have hqo : q+1 ≤ polarityOrder q := by unfold polarityOrder; omega
  have hqn : q+1 ≤ n := hqo.trans ho
  have hn : 0 < n := by omega
  have hn₂ : n*n = n^2 := (pow_two n).symm
  have hbudget : 3*n^2 + 18*n + 3 ≤ B := by
    unfold B
    rw [show (n+1)^2 = n^2+2*n+1 by ring]
    omega
  have hwt := sourceCutoffNat_le m
  have hw : w ≤ B := by unfold w; omega
  have hRow : i/n < n := (Nat.div_lt_iff_lt_mul hn).mpr hi
  have hCol : i%n < n := Nat.mod_lt i hn
  have hProd := Nat.mul_le_mul hm (Nat.le_of_lt hRow)
  have hIdx : m*(i/n)+i%n ≤ B := by omega
  have hData : data.length ≤ B := by
    have h := Nat.mul_le_mul hm hm
    simp [data]
    omega
  have hSq : 3*(q+1)^2 ≤ B := by
    have h := Nat.pow_le_pow_left hqn 2
    omega
  have hout := run_finiteCellEvaluator r m q t i w B hq hi rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) hSq (by omega) hIdx hw
    (by omega) hData
  have hlinear : n ≤ paddingOrderCoefficient d*(m+1) :=
    paddedOrder_le_linear d m t (paddingIsolates_spec a d m hd h₁ h₄).2.1
  have hs := Nat.pow_le_pow_left (Nat.add_le_add_right hlinear 1) 2
  have hc : 800*(B+1) ≤ paddingCellCost d m := by unfold paddingCellCost B; omega
  exact hout.weaken hc

/-- With the evaluator installed, the only program contract is the prime seed. -/
theorem padWord_polyTime_of_remaining_seed (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {Seed : Type} (seed : Program 14 Seed) (es : Encoding Seed)
    (seedCost : Nat → Nat) (hsPoly : PolynomialBound seedCost)
    (hseed : ∀ m (A : AdjacencyMatrix m), ∃ u ≤ seedCost m,
      Exec seed seed.start (cutoffOutput m (List.ofFn A.bits)) u
        (true, crossingInput d m (List.ofFn A.bits))) :
    PolyTime (padWord a d hd h₁ h₄) :=
  padWord_polyTime_of_remaining_programs a d hd h₁ h₄ seed finiteCellEvaluator.program
    es finiteCellEvaluator.encoding seedCost (paddingCellCost d) hsPoly (paddingCellCost_polynomial d)
    hseed (exec_paddingCell a d hd h₁ h₄)

#print axioms finiteCellEvaluator
#print axioms paddingCellCost_polynomial
#print axioms exec_paddingCell
#print axioms padWord_polyTime_of_remaining_seed

end GraphDomination45946.MachinePadding
