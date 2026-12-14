import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients
import Reg.Support.SingleDependentReadout

/-! Observations of the normalized Bessel correction on the integer grid. -/

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ × ℕ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ r uv => correctionAt r uv) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (r : ℕ) (uv : ℕ × ℕ), 0 < r →
    R.readout () r uv =
      (-1 : ℚ) ^ r * (squareProduct uv.1 * squareProduct uv.2).coeff r /
        ((uv.1 : ℚ) + uv.2 + 1)

private theorem at_origin : correctionAt 1 (0, 0) = 0 := by
  rw [correctionAt_eq_signed_coefficient 1 (0, 0) (by decide)]
  norm_num [squareProduct, Polynomial.coeff_one]

private theorem at_one : correctionAt 1 (1, 0) = -1 / 2 := by
  rw [correctionAt_eq_signed_coefficient 1 (1, 0) (by decide)]
  norm_num [squareProduct, Fin.prod_univ_succ, Polynomial.coeff_add, Polynomial.coeff_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 1 (1, 0) (by decide)
  have ha := correctionAt_eq_signed_coefficient 1 (1, 0) (by decide)
  rw [← ha, at_one] at he
  change (0 : ℚ) = -1 / 2 at he
  norm_num at he

def family : Registration arena (type_of% @correctionAt_eq_signed_coefficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@correctionAt_eq_signed_coefficient, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(1 : ℕ), ((0, 0) : ℕ × ℕ), ((1, 0) : ℕ × ℕ), by
    change correctionAt 1 (0, 0) ≠ correctionAt 1 (1, 0)
    rw [at_origin, at_one]
    norm_num⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@correctionAt_eq_signed_coefficient) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r uv => correctionAt r uv) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients
