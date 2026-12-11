/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFloorEvidence
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-checked-floor-certificates)
   anchors: []
   utility: none
   digest: The exact replay rows supply the rational floors of the four-factor reduction. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorReduction
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.TripleFloors

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

private def floorIndices : List (List ℕ × ℕ) :=
  (List.range 5).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      (List.range 25).filterMap fun c =>
        let q := tripleFloorQ a b c
        if q = 0 then none else some ([a, b, c], q)

set_option maxHeartbeats 0 in
private theorem floorIndices_eq :
    floorIndices = tripleFloorRows.map (fun r => (r.orders, r.denominator)) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem floorIndex_bounds {a b c : ℕ} (hq : tripleFloorQ a b c ≠ 0) :
    a < 5 ∧ b < 8 ∧ c < 25 := by
  unfold tripleFloorQ at hq
  split at hq <;> omega

private theorem mem_floorIndices_iff {a b c q : ℕ} :
    ([a, b, c], q) ∈ floorIndices ↔
      tripleFloorQ a b c ≠ 0 ∧ tripleFloorQ a b c = q := by
  simp only [floorIndices, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, _, j, _, k, _, he⟩
    split at he
    · contradiction
    · rename_i hn
      have hkey := Option.some.inj he
      have horders := congrArg Prod.fst hkey
      simp only [List.cons.injEq, and_true] at horders
      rcases horders with ⟨rfl, rfl, rfl⟩
      exact ⟨hn, congrArg Prod.snd hkey⟩
  · rintro ⟨hn, rfl⟩
    obtain ⟨ha, hb, hc⟩ := floorIndex_bounds hn
    exact ⟨a, ha, b, hb, c, hc, by simp [hn]⟩

/-- Replay rows match exactly the nonzero entries of the reduction table,
including their order triples and denominators. -/
theorem tripleFloorRow_iff {a b c q : ℕ} :
    (∃ r ∈ tripleFloorRows, r.orders = [a, b, c] ∧ r.denominator = q) ↔
      tripleFloorQ a b c ≠ 0 ∧ tripleFloorQ a b c = q := by
  rw [← mem_floorIndices_iff, floorIndices_eq]
  simp only [List.mem_map, Prod.mk.injEq]

/-- The signed weighted spectrum used in polynomial replay is exactly the
spectrum in the reduction, with the same time argument and normalization. -/
theorem tripleSpectrum_eq_normalizedSpectrum (a b c : ℕ) (t : ℝ) :
    tripleSpectrum a b c t = normalizedSpectrum [a, b, c] t := by
  let u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1) := default
  rw [← triple_amplitude_eq_spectrum a b c u t, triple_amplitude_eq_normalizedSpectrum]

theorem tripleFloorEvidence : TripleFloorEvidence := by
  intro a b c hq t
  obtain ⟨r, hr, horders, hdenom⟩ := tripleFloorRow_iff.mpr ⟨hq, rfl⟩
  have hfloor := (tripleFloorRows_verified hr).2.2.2 t
  rw [horders, hdenom] at hfloor
  rw [tripleSpectrum_eq_normalizedSpectrum]
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hfloor.le

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
