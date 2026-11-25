import Batteries.Tactic.OpenPrivate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries

/-! Source registration for the literal six-row coefficient. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179Ladder (counting_bridge a)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer (initial_values L)
open _root_.LeanInformationAudit

open PowerSeries (C coeff rescale)
open private literalCoefficients from
  D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries

noncomputable section

attribute [local irreducible] a L

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ n => literalCoefficient n) (fun e => nomatch e)

def shifted : Realization signature :=
  realize signature (fun _ _ n => literalCoefficient n + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n =
    coeff n (rescale 64 numerator * (C (48 : ℚ) * rescale 64 denominator)⁻¹)

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  have actual_eq := rational_coefficients 0
  have shifted_eq := h 0
  change literalCoefficient 0 + 1 =
    coeff 0 (rescale 64 numerator * (C (48 : ℚ) * rescale 64 denominator)⁻¹) at shifted_eq
  have hzero : (literalCoefficient 0) + 0 = literalCoefficient 0 + 1 :=
    (add_zero _).trans (actual_eq.trans shifted_eq.symm)
  exact zero_ne_one (add_left_cancel hzero)

private theorem actual_dependence : actual.readout () () 2 ≠ actual.readout () () 3 := by
  have h2 := counting_bridge (n := 2) (by decide)
  have h3 := counting_bridge (n := 3) (by decide)
  have hL2 : (L 2 : ℤ) = 1458 := initial_values 0
  have hL3 : (L 3 : ℤ) = 23346 := initial_values 1
  rw [hL2] at h2
  rw [hL3] at h3
  norm_num at h2 h3
  have distinct : (a 2 : ℤ) ≠ (a 3 : ℤ) := by omega
  change literalCoefficient 2 ≠ literalCoefficient 3
  have readout (n : ℕ) (hn : n ≠ 0) : literalCoefficient n = (a n : ℚ) := by
    simp only [literalCoefficient, literalCoefficients, hn, if_false, Int.cast_natCast]
  rw [readout 2 (by decide), readout 3 (by decide)]
  intro h
  exact distinct (by exact_mod_cast h)

def family : Registration arena (type_of% @rational_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_coefficients, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (P := Unit) (X := fun _ => ℕ) (Y := fun _ => ℚ) arena.Law actual shifted shifted_fails
  dependence := by
    intro i
    cases i
    exact ⟨(), (2 : ℕ), (3 : ℕ), actual_dependence⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@rational_coefficients) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries.rational_coefficients.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => literalCoefficient n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries
