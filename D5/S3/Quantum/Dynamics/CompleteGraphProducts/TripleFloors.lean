/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Strict floors for the tabulated triple spectra and the mixed pair. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch1
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch2
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch3
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch4
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch5
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch6
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch7
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch8
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorBatch9

/-! Strict direct-product return floors for the finite arity-four cutoff. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

private def certifiedTriples : List CertifiedFloorRow :=
  floorBatch1 ++ floorBatch2 ++ floorBatch3 ++ floorBatch4 ++ floorBatch5 ++
    floorBatch8 ++ floorBatch9 ++ floorBatch6 ++ floorBatch7

/-- The strict triple floors in increasing lexicographic order of the shifted orders. -/
def tripleFloorRows : List FloorRow := certifiedTriples.map Subtype.val

theorem tripleFloorRows_length : tripleFloorRows.length = 62 := by decide +kernel

theorem tripleFloorRows_verified {r : FloorRow} (h : r ∈ tripleFloorRows) : r.Verified := by
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp h
  exact row.property

/-- Every tabulated floor applies at every vertex and every real time. -/
theorem triple_floor_of_replay {a b c : ℕ} {r : FloorRow}
    (hr : r ∈ tripleFloorRows) (ho : r.orders = [a, b, c])
    (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    (1 : ℝ) / r.denominator < ‖amplitude (tripleGraph a b c) u t‖ := by
  have h := (tripleFloorRows_verified hr).2.2.2 t
  rw [ho] at h
  rwa [triple_amplitude_eq_normalizedSpectrum]

/-- The return amplitude for complete graphs of orders three and four has a strict floor of
one ninth. -/
theorem pair23_strict_floor (u : Fin 3 × Fin 4) (t : ℝ) :
    (1 : ℝ) / 9 < ‖amplitude (pairGraph 2 3) u t‖ := by
  rw [pair_amplitude_eq_normalizedSpectrum]
  exact pair23FloorRow.property.2.2.2 t

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
