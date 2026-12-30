import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H2
import Mathlib.Algebra.BigOperators.Fin

/- Source-only pilot: actual H2 entry (0,13) and complete dominance row 0. -/

open scoped BigOperators

namespace PauliDirectGramDraft.ResidualFiniteQueriesPilot

private theorem array_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs.toList[i]? = some v) :
    xs[i]! = v := by
  have h' : xs[i]? = some v := by
    simpa only [Array.getElem?_toList] using h
  rw [getElem!_def, h']

private theorem dot_eq_single {n : Nat} (u v : Fin n → Int) (k0 : Fin n)
    (hz : ∀ k, k ≠ k0 → u k = 0) :
    (∑ k, u k * v k) = u k0 * v k0 := by
  apply Finset.sum_eq_single k0
  · intro k _ hk
    rw [hz k hk, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_univ k0)).elim

private theorem entry_of_dot {b : IntegerResidualBlock} {i j : Fin b.dimension}
    {g r s : Int} (hg : b.gnum i j = g) (hr : b.rnum i j = r)
    (hdot : (∑ k, b.cnum i k * b.cnum j k) = s)
    (h : (b.gramMultiplier : Int) * g =
      (b.factorSquareMultiplier : Int) * s + r) : b.EntryIdentity i j := by
  unfold IntegerResidualBlock.EntryIdentity
  rw [hg, hr, hdot]
  exact h

private theorem row_of_queries {b : IntegerResidualBlock} {i : Fin b.dimension}
    (v : Fin b.dimension → Int) (hv : ∀ j, b.rnum i j = v j)
    (h : (b.commonDenominator : Int) +
      200 * (∑ j, if i = j then 0 else |v j|) ≤ 200 * v i) :
    b.RowDominates i := by
  unfold IntegerResidualBlock.RowDominates
  simpa only [hv] using h

local instance : NeZero IntegerResidualGenerated.H2.dimension := ⟨by decide⟩

private theorem factor_0_00 :
    IntegerResidualGenerated.H2.cnum 0 0 = 20174964 := by
  change IntegerResidualGenerated.H2.factorNumerators[0]! = 20174964
  apply array_query
  decide +kernel

private theorem factor_0_01 :
    IntegerResidualGenerated.H2.cnum 0 1 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[1]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_02 :
    IntegerResidualGenerated.H2.cnum 0 2 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[2]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_03 :
    IntegerResidualGenerated.H2.cnum 0 3 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[3]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_04 :
    IntegerResidualGenerated.H2.cnum 0 4 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[4]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_05 :
    IntegerResidualGenerated.H2.cnum 0 5 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[5]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_06 :
    IntegerResidualGenerated.H2.cnum 0 6 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[6]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_07 :
    IntegerResidualGenerated.H2.cnum 0 7 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[7]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_08 :
    IntegerResidualGenerated.H2.cnum 0 8 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[8]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_09 :
    IntegerResidualGenerated.H2.cnum 0 9 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[9]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_10 :
    IntegerResidualGenerated.H2.cnum 0 10 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[10]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_11 :
    IntegerResidualGenerated.H2.cnum 0 11 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[11]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_12 :
    IntegerResidualGenerated.H2.cnum 0 12 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[12]! = 0
  apply array_query
  decide +kernel

private theorem factor_0_13 :
    IntegerResidualGenerated.H2.cnum 0 13 = 0 := by
  change IntegerResidualGenerated.H2.factorNumerators[13]! = 0
  apply array_query
  decide +kernel

private theorem factor_13_00 :
    IntegerResidualGenerated.H2.cnum 13 0 = (-9129887) := by
  change IntegerResidualGenerated.H2.factorNumerators[182]! = (-9129887)
  apply array_query
  decide +kernel

private theorem gram_0_13 :
    IntegerResidualGenerated.H2.gnum 0 13 = (-2999746415483600640) := by
  change IntegerResidualGenerated.H2.gramNumerators[13]! = (-2999746415483600640)
  apply array_query
  decide +kernel

private theorem residual_0_00 :
    IntegerResidualGenerated.H2.rnum 0 0 = 8142797993014237696 := by
  change IntegerResidualGenerated.H2.residualNumerators[0]! = 8142797993014237696
  apply array_query
  decide +kernel

private theorem residual_0_01 :
    IntegerResidualGenerated.H2.rnum 0 1 = (-1698920459808) := by
  change IntegerResidualGenerated.H2.residualNumerators[1]! = (-1698920459808)
  apply array_query
  decide +kernel

private theorem residual_0_02 :
    IntegerResidualGenerated.H2.rnum 0 2 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[2]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_03 :
    IntegerResidualGenerated.H2.rnum 0 3 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[3]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_04 :
    IntegerResidualGenerated.H2.rnum 0 4 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[4]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_05 :
    IntegerResidualGenerated.H2.rnum 0 5 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[5]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_06 :
    IntegerResidualGenerated.H2.rnum 0 6 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[6]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_07 :
    IntegerResidualGenerated.H2.rnum 0 7 = (-10932249279380) := by
  change IntegerResidualGenerated.H2.residualNumerators[7]! = (-10932249279380)
  apply array_query
  decide +kernel

private theorem residual_0_08 :
    IntegerResidualGenerated.H2.rnum 0 8 = 0 := by
  change IntegerResidualGenerated.H2.residualNumerators[8]! = 0
  apply array_query
  decide +kernel

private theorem residual_0_09 :
    IntegerResidualGenerated.H2.rnum 0 9 = 0 := by
  change IntegerResidualGenerated.H2.residualNumerators[9]! = 0
  apply array_query
  decide +kernel

private theorem residual_0_10 :
    IntegerResidualGenerated.H2.rnum 0 10 = 0 := by
  change IntegerResidualGenerated.H2.residualNumerators[10]! = 0
  apply array_query
  decide +kernel

private theorem residual_0_11 :
    IntegerResidualGenerated.H2.rnum 0 11 = 0 := by
  change IntegerResidualGenerated.H2.residualNumerators[11]! = 0
  apply array_query
  decide +kernel

private theorem residual_0_12 :
    IntegerResidualGenerated.H2.rnum 0 12 = (-16425886494732) := by
  change IntegerResidualGenerated.H2.residualNumerators[12]! = (-16425886494732)
  apply array_query
  decide +kernel

private theorem residual_0_13 :
    IntegerResidualGenerated.H2.rnum 0 13 = 16425886494732 := by
  change IntegerResidualGenerated.H2.residualNumerators[13]! = 16425886494732
  apply array_query
  decide +kernel

private theorem factor_row_zero (k : Fin IntegerResidualGenerated.H2.dimension)
    (hk : k ≠ 0) : IntegerResidualGenerated.H2.cnum 0 k = 0 := by
  change Fin 14 at k
  fin_cases k
  · exact (hk rfl).elim
  · exact factor_0_01
  · exact factor_0_02
  · exact factor_0_03
  · exact factor_0_04
  · exact factor_0_05
  · exact factor_0_06
  · exact factor_0_07
  · exact factor_0_08
  · exact factor_0_09
  · exact factor_0_10
  · exact factor_0_11
  · exact factor_0_12
  · exact factor_0_13

private def row0Values : Fin 14 → Int :=
  ![8142797993014237696, (-1698920459808), (-10932249279380), (-10932249279380), (-10932249279380), (-10932249279380), (-10932249279380), (-10932249279380), 0, 0, 0, 0, (-16425886494732), 16425886494732]

private theorem row0_queries (j : Fin IntegerResidualGenerated.H2.dimension) :
    IntegerResidualGenerated.H2.rnum 0 j = row0Values j := by
  change Fin 14 at j
  fin_cases j
  · exact residual_0_00
  · exact residual_0_01
  · exact residual_0_02
  · exact residual_0_03
  · exact residual_0_04
  · exact residual_0_05
  · exact residual_0_06
  · exact residual_0_07
  · exact residual_0_08
  · exact residual_0_09
  · exact residual_0_10
  · exact residual_0_11
  · exact residual_0_12
  · exact residual_0_13

theorem H2_entry_0_13 : IntegerResidualGenerated.H2.EntryIdentity 0 13 := by
  apply entry_of_dot (g := (-2999746415483600640)) (r := 16425886494732)
    (s := (20174964 : Int) * (-9129887)) gram_0_13 residual_0_13
  · rw [dot_eq_single (fun k => IntegerResidualGenerated.H2.cnum 0 k)
      (fun k => IntegerResidualGenerated.H2.cnum 13 k) 0 factor_row_zero,
      factor_0_00, factor_13_00]
  · change (500 : Int) * (-2999746415483600640) =
      8142849 * ((20174964 : Int) * (-9129887)) + 16425886494732
    decide +kernel

theorem H2_dominates_0 : IntegerResidualGenerated.H2.RowDominates 0 := by
  apply row_of_queries row0Values row0_queries
  change (814284900000000000000 : Int) +
    200 * (∑ j : Fin 14, if (0 : Fin 14) = j then 0 else |row0Values j|) ≤
      200 * row0Values 0
  rw [← Fin.sum_ofFn]
  decide +kernel

end PauliDirectGramDraft.ResidualFiniteQueriesPilot
