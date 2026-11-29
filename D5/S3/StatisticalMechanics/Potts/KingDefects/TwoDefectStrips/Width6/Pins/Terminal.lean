/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Terminal
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Pins/Terminal
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Certificate.transition_counts,D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Forward.structural_certificate
   digest: Coordinate certificates for the width-six transfer. -/
/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (consumed helpers on the live path of HardinA229753.result)
certificate: proof_shape=content; consumers=Width6.Forward.structural_certificate
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
/-! Finite coordinate identities for exact-budget transfer. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Terminal
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233166KingStrip
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ p (d : Fin 3), Valid p d.val →
    terminal (cl p d.val) = (if d.val = 0 then 1 else 0) := by
  have check : ∀ a b c e f : Fin 4, ∀ d : Fin 3,
      Valid (![0, a, b, c, e, f] : Row) d.val →
      terminal (cl (![0, a, b, c, e, f] : Row) d.val) =
        (if d.val = 0 then 1 else 0) := by
    simp only [Valid, horizontal_eq_sum_adjacent]
    intro a
    fin_cases a <;> decide +kernel
  intro p d hp
  let q : Row := fun j => p 0 ^^^ p j
  have hq0 : q 0 = 0 := Fin.xor_self _
  have hq : q = ![0, q 1, q 2, q 3, q 4, q 5] := by
    funext j
    fin_cases j
    · exact hq0
    all_goals rfl
  have hv : Valid q d.val := by
    simpa only [Valid, q, bondDefects, xor_cancel] using hp
  have hc : cl q d.val = cl p d.val := by
    simp only [q, cl, xor_cancel]
  rw [← hc]
  have checked := check (q 1) (q 2) (q 3) (q 4) (q 5) d
  rw [← hq] at checked
  exact checked hv

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Terminal
