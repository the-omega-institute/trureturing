import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergFourPart
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Source-bound observations of the generating polynomial, cut enumerator and series. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart

open _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPart
open _root_.D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Polynomial
open scoped BigOperators

noncomputable section

namespace SeriesMulStep

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature (fun _ r d => series r d) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r d : ℕ), R.readout () r d * (X ^ d - 1) = X ^ (r * d) - 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := h 1 1
  change (0 : ℤ[X]) * (X ^ 1 - 1) = X ^ (1 * 1 : ℕ) - 1 at h1
  rw [zero_mul, Nat.mul_one, pow_one] at h1
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  exact sub_ne_zero.mpr hX h1.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨2, 0, 1, ?_⟩
  change series 2 0 ≠ series 2 1
  intro h
  have he := congrArg (eval (0 : ℤ)) h
  norm_num [series, Fin.sum_univ_succ, eval_add, eval_pow] at he

def sourceRegistration : Registration arena (type_of% @series_mul_step) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@series_mul_step, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@series_mul_step) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPart.series_mul_step.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart.SeriesMulStep.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r d => series r d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPart
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SeriesMulStep

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature (fun _ _ n => compositionPolynomial n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ), 12 ≤ n → 4 ∣ n →
    (1 + X + X ^ 2 + X ^ 3) * r.readout () () n =
      gauss (n - 1) 3 * (1 + X ^ (n + 1) + X ^ (2 * (n + 1)) + X ^ (3 * (n + 1)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h12 := h 12 (by decide) (by decide)
  change (1 + X + X ^ 2 + X ^ 3) * (0 : ℤ[X]) = _ at h12
  have he := congrArg (eval (1 : ℤ)) h12
  norm_num [gauss, eval_mul, eval_add, eval_pow] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 12, 16, ?_⟩
  change compositionPolynomial 12 ≠ compositionPolynomial 16
  intro h
  have h12 := congrArg (eval (1 : ℤ)) (composition_identity 12 (by decide) (by decide))
  have h16 := congrArg (eval (1 : ℤ)) (composition_identity 16 (by decide) (by decide))
  rw [h] at h12
  norm_num [gauss, eval_mul, eval_add, eval_pow] at h12 h16
  omega

def sourceRegistration : Registration arena (type_of% @composition_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composition_identity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@composition_identity) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPart.composition_identity.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => compositionPolynomial n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def gaussLatticeActual : Realization signature :=
  realize signature (fun _ _ L => gauss (L + 3) 3) (fun e => nomatch e)

abbrev gaussLatticeArena : Arena where
  signature := signature
  Law r := ∀ (L : ℕ), r.readout () () L = ∑ p : Point L, X ^ rank p.val

private theorem gaussLattice_rejected : ¬ gaussLatticeArena.Law rejected := by
  intro h
  have h0 := h 0
  change (0 : ℤ[X]) = _ at h0
  rw [← gauss_lattice 0] at h0
  have he := congrArg (eval (1 : ℤ)) h0
  norm_num [gauss, eval_add, eval_pow] at he

private theorem gaussLattice_dependence : ObservationalDependence signature gaussLatticeActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change gauss (0 + 3) 3 ≠ gauss (1 + 3) 3
  intro h
  have he := congrArg (eval (1 : ℤ)) h
  norm_num [gauss, eval_add, eval_pow] at he

def gaussLatticeSourceRegistration : Registration gaussLatticeArena (type_of% @gauss_lattice) where
  actual := gaussLatticeActual
  bridge := Iff.rfl
  variation := ⟨@gauss_lattice, rejected, gaussLattice_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity gaussLatticeArena.Law
    gaussLatticeActual rejected gaussLattice_rejected
  dependence := gaussLattice_dependence

def gaussLatticeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gauss_lattice) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPart.gauss_lattice.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart.gaussLatticeSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨gaussLatticeArena⟩
  objectArena := .source ⟨gaussLatticeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gaussLatticeArena ⟨gaussLatticeSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ L => gauss (L + 3) 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPart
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

def seriesFourActual : Realization signature :=
  realize signature (fun _ _ d => series 4 d) (fun e => nomatch e)

abbrev seriesFourArena : Arena where
  signature := signature
  Law r := ∀ (d : ℕ), r.readout () () d = 1 + X ^ d + X ^ (2 * d) + X ^ (3 * d)

private theorem seriesFour_rejected : ¬ seriesFourArena.Law rejected := by
  intro h
  have he := congrArg (eval (1 : ℤ)) (h 0)
  norm_num [rejected, realize, eval_add, eval_pow] at he

private theorem seriesFour_dependence : ObservationalDependence signature seriesFourActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change series 4 0 ≠ series 4 1
  rw [series_four, series_four]
  intro h
  have he := congrArg (eval (0 : ℤ)) h
  norm_num [eval_add, eval_pow] at he

def seriesFourSourceRegistration : Registration seriesFourArena (type_of% @series_four) where
  actual := seriesFourActual
  bridge := Iff.rfl
  variation := ⟨@series_four, rejected, seriesFour_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity seriesFourArena.Law
    seriesFourActual rejected seriesFour_rejected
  dependence := seriesFour_dependence

def seriesFourRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@series_four) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPart.series_four.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart.seriesFourSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨seriesFourArena⟩
  objectArena := .source ⟨seriesFourArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seriesFourArena ⟨seriesFourSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ d => series 4 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPart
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

def chainSeriesActual : Realization signature :=
  realize signature (fun _ _ C => series 4 C) (fun e => nomatch e)

abbrev chainSeriesArena : Arena where
  signature := signature
  Law r := ∀ (C : ℕ), series 4 1 * series C 4 = series C 1 * r.readout () () C

private theorem chainSeries_rejected : ¬ chainSeriesArena.Law rejected := by
  intro h
  have h1 := h 1
  change series 4 1 * series 1 4 = series 1 1 * 0 at h1
  rw [series_four] at h1
  have he := congrArg (eval (1 : ℤ)) h1
  norm_num [series, Fin.sum_univ_succ, eval_mul, eval_add, eval_pow] at he

def chainSeriesSourceRegistration : Registration chainSeriesArena (type_of% @chainSeries) where
  actual := chainSeriesActual
  bridge := Iff.rfl
  variation := ⟨@chainSeries, rejected, chainSeries_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity chainSeriesArena.Law
    chainSeriesActual rejected chainSeries_rejected
  dependence := seriesFour_dependence

def chainSeriesRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@chainSeries) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPart.chainSeries.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart.chainSeriesSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨chainSeriesArena⟩
  objectArena := .source ⟨chainSeriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chainSeriesArena ⟨chainSeriesSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ C => series 4 C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPart
