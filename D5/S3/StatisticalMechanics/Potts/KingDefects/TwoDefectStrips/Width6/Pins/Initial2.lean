/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Initial2
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Initial2
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Certificate.transition_counts,D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Forward.structural_certificate
   digest: Coordinate certificates for the width-six transfer. -/
/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (consumed helpers on the live path of HardinA229753.result)
own_certificate: proof_shape=content; consumers=certificate
certificate: proof_shape=content; consumers=Width6.Pins.Initial3.certificate
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial1
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
/-! Finite coordinate identities for exact-budget transfer. -/
open scoped BigOperators
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial2
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem own_certificate : ∀ s : Fin 12,
    (∑ r : Row, if bondDefects horizontal r r ≤ 2 ∧
      cl r (2 - bondDefects horizontal r r) = (⟨24+s.val, by omega⟩ : Fin 96) then (1 : ℤ) else 0) = initial (⟨24+s.val, by omega⟩ : Fin 96) := by
  simp_rw [← (finFunctionFinEquiv (m := 4) (n := 6)).symm.sum_comp,
    Finset.sum_boole, ← List.toFinset_finRange (4 ^ 6),
    List.Nodup.card_eq_countP (List.nodup_finRange _)]
  decide +kernel

theorem certificate : ∀ s : Fin 24,
    (∑ r : Row, if bondDefects horizontal r r ≤ 2 ∧
      cl r (2 - bondDefects horizontal r r) = (⟨12+s.val, by omega⟩ : Fin 96) then (1 : ℤ) else 0) = initial (⟨12+s.val, by omega⟩ : Fin 96) := by
  intro s
  by_cases hs : s.val < 12
  · exact Pins.Initial1.certificate ⟨s.val, hs⟩
  · have h := own_certificate ⟨s.val - 12, by omega⟩
    have he : 24 + (s.val - 12) = 12 + s.val := by omega
    simpa only [he] using h

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Initial2
