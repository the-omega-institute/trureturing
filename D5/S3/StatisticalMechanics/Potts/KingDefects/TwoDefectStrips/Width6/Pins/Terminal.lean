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
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
/-! Finite coordinate identities for exact-budget transfer. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Terminal
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ p (d : Fin 3), Valid p d.val →
    terminal (cl p d.val) = (if d.val = 0 then 1 else 0) := by
  have check : ∀ a : Fin 2, ∀ b c e f : Fin 4, ∀ d : Fin 3,
      Valid (![0, a.castAdd 2, b, c, e, f] : Row) d.val →
      terminal (cl (![0, a.castAdd 2, b, c, e, f] : Row) d.val) = (if d.val = 0 then 1 else 0) := by
    simp only [Valid, horizontal_eq_sum_adjacent]
    intro a
    fin_cases a <;> decide +kernel
  intro p d hp
  obtain ⟨q, ⟨hq, e, he⟩, _⟩ := canonical_exists_unique p
  have valid : Valid q d.val := by
    rw [he]
    simpa only [Valid, bondDefects, Function.comp_apply, e.injective.eq_iff] using hp
  have label : cl q d.val = cl p d.val := by
    rw [he]
    simp only [cl, Function.comp_apply, e.injective.eq_iff]
  have first : q 0 = 0 := by
    by_contra h
    obtain ⟨j, hj, _⟩ := hq 0 0 (Fin.pos_iff_ne_zero.mpr h)
    exact (Fin.not_lt_zero j) hj
  have second : (q 1).val < 2 := by
    by_contra! h
    obtain ⟨j, hj, found⟩ := hq 1 1 (by simpa [Fin.lt_def] using (show 1 < (q 1).val by omega))
    have jzero : j = 0 := by
      apply Fin.ext
      have bound : j.val < 1 := hj
      omega
    rw [jzero, first] at found
    exact (by decide : (0 : Fin 4) ≠ 1) found
  have row : q = ![0, (q 1).castLT second |>.castAdd 2, q 2, q 3, q 4, q 5] := by
    funext j
    fin_cases j
    · exact first
    · rfl
    all_goals rfl
  rw [← label]
  have h := check ((q 1).castLT second) (q 2) (q 3) (q 4) (q 5) d
  rw [← row] at h
  exact h valid

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Pins.Terminal
