import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate15EmptyFirst

/-! Length-fifteen certificates using the unit-imbalance budget. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

private theorem reject_3_2 : hasWitness15InFirstGroup 8 3 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_3_3 : hasWitness15InFirstGroup 8 3 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_3_4 : hasWitness15InFirstGroup 8 3 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_3_5 : hasWitness15InFirstGroup 8 3 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_3_6 : hasWitness15InFirstGroup 8 3 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_2 : hasWitness15InFirstGroup 8 4 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_3 : hasWitness15InFirstGroup 8 4 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_4 : hasWitness15InFirstGroup 8 4 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_5 : hasWitness15InFirstGroup 8 4 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_6 : hasWitness15InFirstGroup 8 4 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_4_7 : hasWitness15InFirstGroup 8 4 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_2 : hasWitness15InFirstGroup 8 5 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_3 : hasWitness15InFirstGroup 8 5 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_4 : hasWitness15InFirstGroup 8 5 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_5 : hasWitness15InFirstGroup 8 5 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_6 : hasWitness15InFirstGroup 8 5 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_7 : hasWitness15InFirstGroup 8 5 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_5_8 : hasWitness15InFirstGroup 8 5 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_2 : hasWitness15InFirstGroup 8 6 2 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_3 : hasWitness15InFirstGroup 8 6 3 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_4 : hasWitness15InFirstGroup 8 6 4 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_5 : hasWitness15InFirstGroup 8 6 5 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_6 : hasWitness15InFirstGroup 8 6 6 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_7 : hasWitness15InFirstGroup 8 6 7 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

private theorem reject_6_8 : hasWitness15InFirstGroup 8 6 8 = false :=
  reject15_of_unitGroup (by decide) (by decide) (by decide +kernel)

/-- All first groups have been excluded for base order eight. -/
theorem check15_8 : hasWitness 8 15 = false := by
  apply hasWitness15_eq_false_of_firstGroups
  intro size hsize b hb
  have hs := List.mem_range'_1.mp hsize
  have hbr := List.mem_range'_1.mp hb
  have sz : size = 3 ∨ size = 4 ∨ size = 5 ∨ size = 6 := by omega
  by_cases late : 9 ≤ b
  · let i : Fin 4 := ⟨size - 3, by omega⟩
    let j : Fin 7 := ⟨b - 9, by omega⟩
    simpa only [i, j, show size - 3 + 3 = size by omega,
      show b - 9 + 9 = b by omega] using check15_8_largeSecond i j
  rcases sz with rfl | rfl | rfl | rfl
  · have casesB : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    rcases casesB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_3_2
    · exact reject_3_3
    · exact reject_3_4
    · exact reject_3_5
    · exact reject_3_6
    · exact check15_8_size3_second7
    · exact check15_8_size3_second8
  · have casesB : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    rcases casesB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_4_2
    · exact reject_4_3
    · exact reject_4_4
    · exact reject_4_5
    · exact reject_4_6
    · exact reject_4_7
    · exact check15_8_size4_second8
  · have casesB : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    rcases casesB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_5_2
    · exact reject_5_3
    · exact reject_5_4
    · exact reject_5_5
    · exact reject_5_6
    · exact reject_5_7
    · exact reject_5_8
  · have casesB : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    rcases casesB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_6_2
    · exact reject_6_3
    · exact reject_6_4
    · exact reject_6_5
    · exact reject_6_6
    · exact reject_6_7
    · exact reject_6_8

#print axioms check15_8

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
