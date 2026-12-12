/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorRows
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-checked-floor-certificates)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors.pair23_strict_floor; instance=D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch1.pair23FloorRow
   digest: Checked floor rows certify the polynomial data and strict return floor. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorSpectrum

/-! Replay the complete-graph floor table with exact integer arithmetic.
Each row records shifted orders, the floor denominator, the degree, and
the two endpoint evaluations of the compressed Chebyshev polynomial. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

open Polynomial FloorPositivity

structure FloorRow where
  orders : List ℕ
  denominator : ℕ
  degree : ℕ
  atNegOne : ℤ
  atOne : ℤ
  deriving DecidableEq

private def negateVariable : List ℤ → List ℤ
  | [] => []
  | c :: p => c :: (negateVariable p).map (-·)

private theorem value_negateVariable (p : List ℤ) (x : ℝ) :
    value (negateVariable p) x = value p (-x) := by
  induction p with
  | nil => simp [negateVariable]
  | cons c p ih =>
    rw [negateVariable, value_cons, value_cons,
      show (negateVariable p).map (-·) = scale (-1) (negateVariable p) by simp [scale], value_scale, ih]
    push_cast
    ring

private theorem value_at_one (p : List ℤ) : value p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp
  | cons c p ih => simp [ih]

/-- The degree and endpoint values checked against the replay record. -/
def FloorRow.matchesPolynomial (r : FloorRow) : Bool :=
  let p := floorCoeffs r.orders r.denominator r.degree
  decide (p.length = r.degree + 1) && decide (p.getLastD 0 ≠ 0) &&
    decide ((negateVariable p).sum = r.atNegOne) && decide (p.sum = r.atOne)

theorem FloorRow.polynomial_data {r : FloorRow} (h : r.matchesPolynomial = true) :
    let p := floorCoeffs r.orders r.denominator r.degree
    (ofCoeffList p).natDegree = r.degree ∧
      value p (-1) = (r.atNegOne : ℝ) ∧ value p 1 = (r.atOne : ℝ) := by
  let p := floorCoeffs r.orders r.denominator r.degree
  change (decide (p.length = r.degree + 1) && decide (p.getLastD 0 ≠ 0) &&
    decide ((negateVariable p).sum = r.atNegOne) && decide (p.sum = r.atOne)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, hlead⟩, hminus⟩, hplus⟩
  change (ofCoeffList p).natDegree = r.degree ∧
    value p (-1) = (r.atNegOne : ℝ) ∧ value p 1 = (r.atOne : ℝ)
  refine ⟨?_, ?_, by rw [value_at_one, hplus]⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    · simpa only [coeff_ofCoeffList, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        hlen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD] using hlead
  · rw [← value_negateVariable, value_at_one, hminus]

def FloorRow.accepts (r : FloorRow) (den : ℤ) (endpoints : List ℤ) : Bool :=
  r.matchesPolynomial && checkFloor r.orders r.denominator r.degree den endpoints

/-- The measured polynomial data and the strict floor for the same weighted spectrum. -/
def FloorRow.Verified (r : FloorRow) : Prop :=
  let p := floorCoeffs r.orders r.denominator r.degree
  (ofCoeffList p).natDegree = r.degree ∧
    value p (-1) = (r.atNegOne : ℝ) ∧ value p 1 = (r.atOne : ℝ) ∧
    ∀ t : ℝ, (1 : ℝ) / r.denominator < ‖normalizedSpectrum r.orders t‖

abbrev CertifiedFloorRow := {r : FloorRow // r.Verified}

/-- A row verifies the exact replay polynomial and the associated strict floor. -/
theorem FloorRow.sound {r : FloorRow} {den : ℤ} {endpoints : List ℤ}
    (h : r.accepts den endpoints = true) : r.Verified := by
  simp only [FloorRow.accepts, Bool.and_eq_true] at h
  obtain ⟨hd, hl, hr⟩ := polynomial_data h.1
  exact ⟨hd, hl, hr, checkFloor_sound h.2⟩

def certifyFloorRow (r : FloorRow) (den : ℤ) (endpoints : List ℤ)
    (h : r.accepts den endpoints = true) : CertifiedFloorRow := ⟨r, FloorRow.sound h⟩

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
