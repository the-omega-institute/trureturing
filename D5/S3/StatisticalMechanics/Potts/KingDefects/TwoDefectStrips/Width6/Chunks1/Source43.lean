/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Chunks1/Source43
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Chunks1/Source43
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Certificate.transition_counts,D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Forward.structural_certificate
   digest: Width-six source states 309 through 312. -/

/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (consumed helpers on the live path of HardinA229753.result)
own_rows: proof_shape=content; consumers=successor_rows
successor_rows: proof_shape=content; consumers=Width6.Certificate.canonical_successors
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Sources
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Chunks1.Source42
/-! Successor multisets at explicit canonical source states. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Chunks1.Source43
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Sources
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem own_rows : ∀ i : Fin 4,
    successors (sources ⟨309+i.val, by omega⟩).1 (sources ⟨309+i.val, by omega⟩).2.val =
      classList (cl (sources ⟨309+i.val, by omega⟩).1
        (sources ⟨309+i.val, by omega⟩).2.val) := by
  have budget (a b d : Nat) : a + b ≤ d ↔ a ≤ d ∧ b ≤ d - a := by omega
  have crossing_defects (p r : Row) : bondDefects between p r =
      bondDefects (between.filter fun e => e.1 = e.2) p r +
        bondDefects (between.filter fun e => e.1 ≠ e.2) p r := by
    unfold bondDefects
    rw [Finset.filter_comm (p := fun e : Fin 6 × Fin 6 => e.1 = e.2) (q := fun e => p e.1 = r e.2),
      Finset.filter_comm (p := fun e : Fin 6 × Fin 6 => e.1 ≠ e.2) (q := fun e => p e.1 = r e.2),
      Finset.card_filter_add_card_filter_not]
  simp only [successors, crossing_defects, Nat.add_assoc, budget, ite_and, ← Nat.sub_sub]
  intro i
  fin_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem successor_rows : ∀ i : Fin 313,
    successors (sources ⟨0+i.val, by omega⟩).1 (sources ⟨0+i.val, by omega⟩).2.val =
      classList (cl (sources ⟨0+i.val, by omega⟩).1
        (sources ⟨0+i.val, by omega⟩).2.val) := by
  intro i
  by_cases hi : i.val < 309
  · exact Chunks1.Source42.successor_rows ⟨i.val, hi⟩
  · have h := own_rows ⟨i.val - 309, by omega⟩
    have he : 309 + (i.val - 309) = 0 + i.val := by omega
    simpa only [he] using h

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Chunks1.Source43
