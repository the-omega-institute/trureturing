/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantExclusion
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/EightPointProjection.tenPoint_secant_occupancy_eight; premises=D5/S3/Geometry/LineAllEvenTenPoint/SixPointDeterminantExclusion.lineAllEven_quotient_card_ne_six
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Six Point Determinant Exclusion). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantSchedules
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointDeterminantRows

/-! Exact exclusion of every parity-admissible six-point sweep. -/

namespace LineAllEven42059.Sweep.RealSweep

open scoped Classical

private theorem determinantSchedule1_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule1) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (0, 1)) (f := (2, 3))
    (by decide +kernel) (by decide +kernel)
  have h1 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (0, 3)) (f := (2, 4))
    (by decide +kernel) (by decide +kernel)
  have h3 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (1, 3)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h5 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (1, 4)) (f := (0, 5))
    (by decide +kernel) (by decide +kernel)
  have h7 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (3, 4)) (f := (3, 5))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 0) (e := (0, 1)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (0, 1) (0, 3)) =
      determinantRowValue x y (edgeDeterminantRow (0, 1) (2, 3))
      - determinantRowValue x y (edgeDeterminantRow (0, 3) (2, 4))
      + determinantRowValue x y (edgeDeterminantRow (1, 3) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (1, 4) (0, 5))
      + determinantRowValue x y (edgeDeterminantRow (3, 4) (3, 5)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h1, h3, h5, h7] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule2_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule2) : False := by
  have h4 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (2, 4)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h8 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (1, 5)) (f := (0, 4))
    (by decide +kernel) (by decide +kernel)
  have h10 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (3, 5)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (3, 4)) (f := (1, 2))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 0) (e := (0, 1)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (0, 1) (0, 3)) =
      -determinantRowValue x y (edgeDeterminantRow (2, 4) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (1, 5) (0, 4))
      + determinantRowValue x y (edgeDeterminantRow (3, 5) (0, 2))
      - determinantRowValue x y (edgeDeterminantRow (3, 4) (1, 2)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h4, h8, h10, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule3_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule3) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (1, 2)) (f := (3, 4))
    (by decide +kernel) (by decide +kernel)
  have h5 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (1, 3)) (f := (1, 5))
    (by decide +kernel) (by decide +kernel)
  have h9 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (2, 5)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (4, 5)) (f := (0, 1))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 1) (e := (0, 2)) (f := (0, 4))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (0, 2) (0, 4)) =
      determinantRowValue x y (edgeDeterminantRow (1, 2) (3, 4))
      - determinantRowValue x y (edgeDeterminantRow (1, 3) (1, 5))
      - determinantRowValue x y (edgeDeterminantRow (2, 5) (0, 3))
      + determinantRowValue x y (edgeDeterminantRow (4, 5) (0, 1)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h5, h9, h11] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule4_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule4) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (1, 2)) (f := (3, 4))
    (by decide +kernel) (by decide +kernel)
  have h8 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (0, 5)) (f := (1, 3))
    (by decide +kernel) (by decide +kernel)
  have h9 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (2, 5)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (4, 5)) (f := (0, 1))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (2, 3)) (f := (0, 1))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 1) (e := (1, 4)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (1, 4) (0, 2)) =
      -determinantRowValue x y (edgeDeterminantRow (1, 2) (3, 4))
      - determinantRowValue x y (edgeDeterminantRow (0, 5) (1, 3))
      + determinantRowValue x y (edgeDeterminantRow (2, 5) (0, 3))
      - determinantRowValue x y (edgeDeterminantRow (4, 5) (0, 1))
      - determinantRowValue x y (edgeDeterminantRow (2, 3) (0, 1)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h8, h9, h11, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule5_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule5) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (1, 2)) (f := (3, 4))
    (by decide +kernel) (by decide +kernel)
  have h2 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (0, 2)) (f := (3, 5))
    (by decide +kernel) (by decide +kernel)
  have h4 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (0, 4)) (f := (1, 5))
    (by decide +kernel) (by decide +kernel)
  have h9 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (0, 1)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 3) (e := (2, 4)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (2, 4) (2, 5)) =
      determinantRowValue x y (edgeDeterminantRow (1, 2) (3, 4))
      - determinantRowValue x y (edgeDeterminantRow (0, 2) (3, 5))
      + determinantRowValue x y (edgeDeterminantRow (0, 4) (1, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 1) (0, 3)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h2, h4, h9] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule6_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule6) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (1, 2)) (f := (3, 4))
    (by decide +kernel) (by decide +kernel)
  have h2 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (0, 2)) (f := (3, 5))
    (by decide +kernel) (by decide +kernel)
  have h4 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (0, 4)) (f := (1, 5))
    (by decide +kernel) (by decide +kernel)
  have h6 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (2, 4)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (2, 3)) (f := (0, 1))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 0) (e := (1, 2)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (1, 2) (0, 2)) =
      -determinantRowValue x y (edgeDeterminantRow (1, 2) (3, 4))
      + determinantRowValue x y (edgeDeterminantRow (0, 2) (3, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 4) (1, 5))
      + determinantRowValue x y (edgeDeterminantRow (2, 4) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (2, 3) (0, 1)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h2, h4, h6, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule7_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule7) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (0, 1)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have h7 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (1, 4)) (f := (0, 5))
    (by decide +kernel) (by decide +kernel)
  have h9 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (2, 4)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (2, 5)) (f := (1, 3))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (4, 5)) (f := (2, 3))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 3) (e := (2, 4)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (2, 4) (2, 5)) =
      determinantRowValue x y (edgeDeterminantRow (0, 1) (0, 2))
      + determinantRowValue x y (edgeDeterminantRow (1, 4) (0, 5))
      - determinantRowValue x y (edgeDeterminantRow (2, 4) (0, 3))
      + determinantRowValue x y (edgeDeterminantRow (2, 5) (1, 3))
      - determinantRowValue x y (edgeDeterminantRow (4, 5) (2, 3)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h7, h9, h11, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule8_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule8) : False := by
  have h1 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (1, 3)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h3 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (0, 3)) (f := (2, 4))
    (by decide +kernel) (by decide +kernel)
  have h5 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (0, 5)) (f := (1, 4))
    (by decide +kernel) (by decide +kernel)
  have h10 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (0, 1)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 4) (e := (3, 5)) (f := (3, 4))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (3, 5) (3, 4)) =
      determinantRowValue x y (edgeDeterminantRow (1, 3) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 3) (2, 4))
      + determinantRowValue x y (edgeDeterminantRow (0, 5) (1, 4))
      - determinantRowValue x y (edgeDeterminantRow (0, 1) (0, 2)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h1, h3, h5, h10] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule9_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule9) : False := by
  have h7 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (0, 5)) (f := (2, 4))
    (by decide +kernel) (by decide +kernel)
  have h8 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (1, 5)) (f := (0, 4))
    (by decide +kernel) (by decide +kernel)
  have h10 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (3, 5)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (1, 4)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (3, 4)) (f := (1, 2))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 0) (e := (2, 3)) (f := (0, 1))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (2, 3) (0, 1)) =
      -determinantRowValue x y (edgeDeterminantRow (0, 5) (2, 4))
      + determinantRowValue x y (edgeDeterminantRow (1, 5) (0, 4))
      - determinantRowValue x y (edgeDeterminantRow (3, 5) (0, 2))
      - determinantRowValue x y (edgeDeterminantRow (1, 4) (0, 2))
      + determinantRowValue x y (edgeDeterminantRow (3, 4) (1, 2)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h7, h8, h10, h11, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule10_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule10) : False := by
  have h1 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (0, 1)) (f := (4, 5))
    (by decide +kernel) (by decide +kernel)
  have h3 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (0, 3)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h8 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (0, 2)) (f := (0, 4))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (3, 4)) (f := (1, 2))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 2) (e := (1, 3)) (f := (1, 5))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (1, 3) (1, 5)) =
      -determinantRowValue x y (edgeDeterminantRow (0, 1) (4, 5))
      + determinantRowValue x y (edgeDeterminantRow (0, 3) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 2) (0, 4))
      - determinantRowValue x y (edgeDeterminantRow (3, 4) (1, 2)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h1, h3, h8, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule11_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule11) : False := by
  have h0 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (0, 1)) (f := (2, 3))
    (by decide +kernel) (by decide +kernel)
  have h1 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (0, 1)) (f := (4, 5))
    (by decide +kernel) (by decide +kernel)
  have h3 := sweep_same_event_row_eq_zero hx hs
    (index := 1) (e := (0, 3)) (f := (2, 5))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (1, 4)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have h12 := sweep_same_event_row_eq_zero hx hs
    (index := 5) (e := (3, 4)) (f := (1, 2))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 2) (e := (0, 5)) (f := (1, 3))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (0, 5) (1, 3)) =
      determinantRowValue x y (edgeDeterminantRow (0, 1) (2, 3))
      + determinantRowValue x y (edgeDeterminantRow (0, 1) (4, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 3) (2, 5))
      - determinantRowValue x y (edgeDeterminantRow (1, 4) (0, 2))
      + determinantRowValue x y (edgeDeterminantRow (3, 4) (1, 2)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h0, h1, h3, h11, h12] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

private theorem determinantSchedule12_impossible {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x)
    (hs : realSchedule (List.range 6) x y = determinantSchedule12) : False := by
  have h3 := sweep_same_event_row_eq_zero hx hs
    (index := 0) (e := (3, 4)) (f := (3, 5))
    (by decide +kernel) (by decide +kernel)
  have h7 := sweep_same_event_row_eq_zero hx hs
    (index := 2) (e := (0, 5)) (f := (1, 4))
    (by decide +kernel) (by decide +kernel)
  have h9 := sweep_same_event_row_eq_zero hx hs
    (index := 3) (e := (2, 5)) (f := (1, 3))
    (by decide +kernel) (by decide +kernel)
  have h11 := sweep_same_event_row_eq_zero hx hs
    (index := 4) (e := (2, 4)) (f := (0, 3))
    (by decide +kernel) (by decide +kernel)
  have hp := sweep_next_event_row_pos hx hs
    (index := 0) (e := (1, 2)) (f := (0, 2))
    (by decide +kernel) (by decide +kernel)
  have hz : determinantRowValue x y (edgeDeterminantRow (1, 2) (0, 2)) =
      -determinantRowValue x y (edgeDeterminantRow (3, 4) (3, 5))
      - determinantRowValue x y (edgeDeterminantRow (0, 5) (1, 4))
      + determinantRowValue x y (edgeDeterminantRow (2, 5) (1, 3))
      - determinantRowValue x y (edgeDeterminantRow (2, 4) (0, 3)) := by
    norm_num [determinantRowValue, edgeDeterminantRow, orientedDetTerm]
    ring
  rw [h3, h7, h9, h11] at hz
  exact (ne_of_gt hp) (by simpa only [zero_add, add_zero, sub_zero, neg_zero] using hz)

theorem realSchedule_not_mem_paritySixSchedules {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x) :
    realSchedule (List.range 6) x y ∉ paritySixSchedules := by
  intro h
  rw [paritySixSchedules_eq_determinantSchedules] at h
  simp only [determinantSchedules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  · exact determinantSchedule1_impossible hx hs
  · exact determinantSchedule2_impossible hx hs
  · exact determinantSchedule3_impossible hx hs
  · exact determinantSchedule4_impossible hx hs
  · exact determinantSchedule5_impossible hx hs
  · exact determinantSchedule6_impossible hx hs
  · exact determinantSchedule7_impossible hx hs
  · exact determinantSchedule8_impossible hx hs
  · exact determinantSchedule9_impossible hx hs
  · exact determinantSchedule10_impossible hx hs
  · exact determinantSchedule11_impossible hx hs
  · exact determinantSchedule12_impossible hx hs

theorem realSchedule_not_mem_weightedSixSchedules {x y : ℕ → ℝ}
    (hx : IncreasingAbscissa x) (weights : Weights) :
    (realSchedule (List.range 6) x y, weights) ∉ weightedSixSchedules :=
  fun h => realSchedule_not_mem_paritySixSchedules hx
    (schedule_mem_paritySixSchedules_of_weighted h)

/-- A spanning ten-point line-all-even set in real three-space has
no six-point quotient along a nonzero direction. -/
theorem lineAllEven_quotient_card_ne_six {S : Finset LiftedPoint} {d : LiftedPoint}
    (hd : d ≠ 0) (hCard : S.card = 10)
    (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤) (hLines : LineAllEven S) :
    (S.image (directionProjection d)).card ≠ 6 := by
  intro hSix
  obtain ⟨e, p, _, hx, hw, _⟩ :=
    lineAllEven_quotient_mem_weightedSixSchedules hd hCard hSpan hLines hSix
  exact realSchedule_not_mem_weightedSixSchedules hx
    (fiberWeights S (directionProjection d) p) hw

end LineAllEven42059.Sweep.RealSweep

#check LineAllEven42059.Sweep.RealSweep.lineAllEven_quotient_card_ne_six
#print axioms LineAllEven42059.Sweep.RealSweep.realSchedule_not_mem_paritySixSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.realSchedule_not_mem_weightedSixSchedules
#print axioms LineAllEven42059.Sweep.RealSweep.lineAllEven_quotient_card_ne_six
