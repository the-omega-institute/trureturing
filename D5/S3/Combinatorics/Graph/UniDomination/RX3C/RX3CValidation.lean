/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CValidation
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Validation for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CValidationDistinct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Foucaud45946.Machine
open Complexity GraphDomination45946 GraphDomination45946.MachinePadding CellBlock

/-- Test the three incidence conditions on the parser's sized large frame. -/
def largeIncidenceValidator : CellBlock :=
  both (checkLines false) (both (checkLines true) checkDistinct)

def incidenceValidationCost (length : Nat) : Nat :=
  linesCost length + (linesCost length + distinctCost length + 1) + 1

private theorem bitCost_polynomial : PolynomialBound bitCost :=
  (PolynomialBound.constant 50).mul (PolynomialBound.identity.add (PolynomialBound.constant 1))

private theorem scanCost_polynomial (cost : Nat → Nat) (h : PolynomialBound cost) :
    PolynomialBound (fun length => scanCost length (cost length)) := by
  have h₁ := ((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 6)
  have h₂ := (PolynomialBound.identity.mul (h.add (PolynomialBound.constant 1))).add
    (PolynomialBound.constant 2)
  exact (h₁.add h₂).add (PolynomialBound.identity.add (PolynomialBound.constant 3))

private theorem lineCost_polynomial : PolynomialBound lineCost := by
  have h₁ := ((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 6)
  have h₂ := (PolynomialBound.identity.mul (bitCost_polynomial.add (PolynomialBound.constant 3))).add
    (PolynomialBound.constant 2)
  exact (h₁.add h₂).add (PolynomialBound.identity.add (PolynomialBound.constant 90))

private theorem pairCost_polynomial : PolynomialBound pairCost := by
  have h₁ := ((PolynomialBound.constant 8).mul PolynomialBound.identity).add (PolynomialBound.constant 8)
  have h₂ := scanCost_polynomial (fun n => 2*bitCost n+1)
    (((PolynomialBound.constant 2).mul bitCost_polynomial).add (PolynomialBound.constant 1))
  exact (h₁.add (h₂.add (PolynomialBound.constant 1))).add (PolynomialBound.constant 1)

theorem incidenceValidationCost_polynomial : PolynomialBound incidenceValidationCost := by
  have hLines := scanCost_polynomial lineCost lineCost_polynomial
  have hDistinct := scanCost_polynomial _ (scanCost_polynomial pairCost pairCost_polynomial)
  exact (hLines.add ((hLines.add hDistinct).add (PolynomialBound.constant 1))).add
    (PolynomialBound.constant 1)

theorem run_largeIncidenceValidator (p : Nat) (data : Word) (hp : 8 ≤ p)
    (hsquare : data.length = (3*p)*(3*p)) :
    Run largeIncidenceValidator (sourceFrame p data) (decide (IncidenceValid (payloadBits p data)))
      (sourceFrame p data) (incidenceValidationCost (p+1+data.length)) := by
  let r := sourceFrame p data
  let n := 3*p
  let length := p+1+data.length
  have hdata : r 11 = data := rfl
  have hsize : n*n ≤ length := by
    change (3*p)*(3*p) ≤ p+1+data.length
    rw [← hsquare]
    omega
  have horder : n ≤ length := by
    have hpos : 1 ≤ n := by dsimp [n]; omega
    have hmul : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hpos
    exact hmul.trans hsize
  have frame : ValidationFrame r n length :=
    ⟨rfl,hsize,by rw [hdata]; dsimp [length]; omega,rfl,rfl,rfl,rfl,rfl⟩
  have rows := run_checkLines false r n length frame horder rfl rfl rfl rfl rfl
  have cols := run_checkLines true r n length frame horder rfl rfl rfl rfl rfl
  have distinct := run_checkDistinct r n length frame horder rfl rfl rfl rfl
  have e := run_both rows (run_both cols distinct)
  rw [hdata] at e
  change Run largeIncidenceValidator r _ r (incidenceValidationCost length) at e
  have hbit :
      (decide (∀ i : Fin n, countOnes (lineBit false data n i.val) n = 3) &&
        (decide (∀ j : Fin n, countOnes (lineBit true data n j.val) n = 3) &&
          decide (∀ i j : Fin n, i.val < j.val → RowsDifferAt data n i.val j.val))) =
        decide (IncidenceValid (payloadBits p data)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    rw [IncidenceValid]
    simp only [show 0 < p by omega, true_and, n, lineCount_row, lineCount_col, distinctRows_iff]
  rw [hbit] at e
  exact e

theorem largeIncidenceValidation : LargeIncidenceValidation :=
  ⟨largeIncidenceValidator, incidenceValidationCost, incidenceValidationCost_polynomial,
    run_largeIncidenceValidator⟩

theorem rx3cToPacking_polyRed : PolyRed rx3cLanguage (thresholdLanguage 4 1) :=
  rx3cToPacking_polyRed_of_validation largeIncidenceValidation

end Foucaud45946.Machine
