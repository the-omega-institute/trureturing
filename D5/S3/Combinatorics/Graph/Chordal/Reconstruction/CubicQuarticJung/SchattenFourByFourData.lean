/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/SchattenFourByFourData
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integer four-site matrix family and its exact even-power trace data. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Integer matrices for the common Schatten witness -/

namespace SimpleGraph.CubicQuarticJung

open Matrix

private abbrev IntMatrix4 := Matrix (Fin 4) (Fin 4) ℤ

private def generators : Fin 3 → IntMatrix4 :=
  ![!![-1, 0, 0, -1; 0, -1, 1, 0; 0, 1, 1, 0; -1, 0, 0, 1],
    !![-1, -1, 0, 0; -1, 1, 0, 0; 0, 0, -1, 1; 0, 0, 1, 1],
    !![-1, 0, -1, 0; 0, 1, 0, 1; -1, 0, 1, 0; 0, 1, 0, -1]]

private def signs : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The integer sites specified by the four even-product sign rows. -/
def integerSchattenSite (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  ∑ j : Fin 3, signs i j • generators j

private noncomputable def castSite : IntMatrix4 →+* Matrix (Fin 4) (Fin 4) ℂ :=
  (Int.castRingHom ℂ).mapMatrix

/-- The same integer sites regarded as complex matrices. -/
noncomputable def schattenFourByFourSite (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  castSite (integerSchattenSite i)

private theorem castSite_trace (M : IntMatrix4) :
    (castSite M).trace.re = (M.trace : ℝ) := by
  have h := AddMonoidHom.map_trace (Int.castRingHom ℂ) M
  change (M.trace : ℂ) = (castSite M).trace at h
  rw [← h, Complex.intCast_re]

private theorem integer_symmetry : ∀ i j l, integerSchattenSite i j l =
    integerSchattenSite i l j := by
  intro i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide +kernel

private theorem site_hermitian (i : Fin 4) : (schattenFourByFourSite i).IsHermitian := by
  ext j l
  change star (↑(integerSchattenSite i l j) : ℂ) = ↑(integerSchattenSite i j l)
  rw [integer_symmetry i l j]
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction computes the integer matrix powers for all four sites.
private theorem integer_site_traces : ∀ i : Fin 4,
    ((integerSchattenSite i) ^ 4).trace = 288 ∧
    ((integerSchattenSite i) ^ 6).trace = 3456 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction computes the integer matrix powers for all distinct pairs.
private theorem integer_pair_traces : ∀ i j : Fin 4, i ≠ j →
    ((integerSchattenSite i - integerSchattenSite j) ^ 4).trace = 1792 ∧
    ((integerSchattenSite i - integerSchattenSite j) ^ 6).trace = 53248 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction verifies both odd power sums entry by entry.
private theorem integer_stationary_entries : ∀ j l : Fin 4,
    (∑ i : Fin 4, (integerSchattenSite i) ^ 3) j l = 0 ∧
    (∑ i : Fin 4, (integerSchattenSite i) ^ 5) j l = 0 := by
  intro j l
  fin_cases j <;> fin_cases l <;> decide +kernel

private theorem site_traces (i : Fin 4) :
    ((schattenFourByFourSite i) ^ 4).trace.re = 288 ∧
    ((schattenFourByFourSite i) ^ 6).trace.re = 3456 := by
  constructor
  · rw [schattenFourByFourSite, ← map_pow, castSite_trace, (integer_site_traces i).1]
    norm_num
  · rw [schattenFourByFourSite, ← map_pow, castSite_trace, (integer_site_traces i).2]
    norm_num

private theorem pair_traces (i j : Fin 4) (h : i ≠ j) :
    ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 4).trace.re = 1792 ∧
    ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 6).trace.re = 53248 := by
  constructor
  · rw [schattenFourByFourSite, schattenFourByFourSite, ← map_sub, ← map_pow,
      castSite_trace, (integer_pair_traces i j h).1]
    norm_num
  · rw [schattenFourByFourSite, schattenFourByFourSite, ← map_sub, ← map_pow,
      castSite_trace, (integer_pair_traces i j h).2]
    norm_num

private theorem site_cube_sum : ∑ i : Fin 4, (schattenFourByFourSite i) ^ 3 = 0 := by
  have h : ∑ i : Fin 4, (integerSchattenSite i) ^ 3 = 0 := by
    ext j l
    exact (integer_stationary_entries j l).1
  simpa only [map_sum, map_pow, map_zero, schattenFourByFourSite] using congrArg castSite h

private theorem site_fifth_sum : ∑ i : Fin 4, (schattenFourByFourSite i) ^ 5 = 0 := by
  have h : ∑ i : Fin 4, (integerSchattenSite i) ^ 5 = 0 := by
    ext j l
    exact (integer_stationary_entries j l).2
  simpa only [map_sum, map_pow, map_zero, schattenFourByFourSite] using congrArg castSite h

/-- Exact traces and stationary sums for the common integer witness. -/
theorem schatten_four_by_four_trace_data :
    (∀ i, (schattenFourByFourSite i).IsHermitian) ∧
    (∀ i, ((schattenFourByFourSite i) ^ 4).trace.re = 288 ∧
      ((schattenFourByFourSite i) ^ 6).trace.re = 3456) ∧
    (∀ i j, i ≠ j →
      ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 4).trace.re = 1792 ∧
      ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 6).trace.re = 53248) ∧
    (∑ i : Fin 4, (schattenFourByFourSite i) ^ 3 = 0) ∧
    (∑ i : Fin 4, (schattenFourByFourSite i) ^ 5 = 0) :=
  ⟨site_hermitian, site_traces, pair_traces, site_cube_sum, site_fifth_sum⟩

end SimpleGraph.CubicQuarticJung
