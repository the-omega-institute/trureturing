import D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source audits for paired squared-threshold realizability and ratio certification. -/

open LeanInformationAudit
open D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold

universe u

private abbrev integerReadout := signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization integerReadout :=
  realize integerReadout (fun _ _ n => n) (fun e => nomatch e)

private def rejected : Realization integerReadout :=
  realize integerReadout (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev realizationArena : Arena where
  signature := integerReadout
  Law Q := ∀ {ι : Type u} [Fintype ι] (rows : ι → Row) (opened : ι → Bool)
      (x y : ℤ) (_ : ∀ i, (rows i).valid (opened i)),
    (∀ m : ℤ, (∃ z : ℤ, z ^ 2 ≤ m ∧ ∀ i, (rows i).pair (opened i) x y z m) ↔
      (leastThreshold rows opened x y : ℤ) ≤ Q.readout () () m ∧
        ∀ i, opened i = true → (m : ℚ) < (rows i).score x y) ∧
    ((∃ z m : ℤ, z ^ 2 ≤ m ∧ ∀ i, (rows i).pair (opened i) x y z m) ↔
      ∀ i, opened i = true → (leastThreshold rows opened x y : ℚ) < (rows i).score x y)

set_option linter.checkUnivs false in
private abbrev boundArena : Arena where
  signature := integerReadout
  Law Q := ∀ {ι : Type u} (rows : ι → Row) (opened : ι → Bool)
      (sign lower upper : Comparison opened) (x y z m l j k scale c d e f : ℤ)
      (_ : ∀ i, (rows i).valid (opened i)) (_ : z ^ 2 ≤ m)
      (_ : ∀ i, (rows i).pair (opened i) x y z m)
      (_ : 0 < l * j)
      (_ : rows sign.openRow = ⟨l, j, k, scale⟩)
      (_ : rows sign.closedRow = ⟨l, -j, k, scale⟩)
      (_ : 0 < d) (_ : 0 < f)
      (p q r s : ℤ) (_ : 0 ≤ p) (_ : 0 ≤ q) (_ : 0 < p + q)
      (_ : 0 ≤ r) (_ : 0 ≤ s) (_ : 0 < r + s)
      (_ : ∀ u v : ℤ, lower.gap rows u v = (p * u + q * v) * (d * v - c * u))
      (_ : ∀ u v : ℤ, upper.gap rows u v = (r * u + s * v) * (e * u - f * v)),
    0 < x * y ∧ c * |x| < d * |y| ∧ f * |y| < e * |x| ∧
      (d * e - c * f = 1 → d + f ≤ |Q.readout () () x|)

private theorem realization_bad : ¬ realizationArena.{u}.Law rejected := by
  intro h
  let rows : ULift.{u} Empty → Row := fun i => nomatch i.down
  let opened : ULift.{u} Empty → Bool := fun i => nomatch i.down
  have h' := (h rows opened 0 0 (fun i => nomatch i.down)).1 (-1)
  have hlow : (leastThreshold rows opened 0 0 : ℤ) = 0 := by simp [leastThreshold]
  have hpossible := h'.mpr ⟨by rw [hlow]; exact le_rfl, fun i => nomatch i.down⟩
  obtain ⟨z, hz, _⟩ := hpossible
  have := sq_nonneg z
  omega

private def witnessRows (i : ULift.{u} (Fin 6)) : Row :=
  ![⟨1, 1, 0, 1⟩, ⟨1, -1, 0, 1⟩, ⟨0, 1, 0, 2⟩,
    ⟨1, 0, 0, 2⟩, ⟨1, 0, 0, 4⟩, ⟨0, 1, 0, 1⟩] i.down

private def witnessPattern (i : ULift.{u} (Fin 6)) : Bool := i.down.val % 2 == 0

private def sign : Comparison (witnessPattern.{u}) := ⟨⟨0⟩, ⟨1⟩, rfl, rfl⟩
private def lower : Comparison (witnessPattern.{u}) := ⟨⟨2⟩, ⟨3⟩, rfl, rfl⟩
private def upper : Comparison (witnessPattern.{u}) := ⟨⟨4⟩, ⟨5⟩, rfl, rfl⟩

private theorem bound_bad : ¬ boundArena.{u}.Law rejected := by
  intro h
  have hv (i : ULift.{u} (Fin 6)) : (witnessRows i).valid (witnessPattern i) := by
    rcases i with ⟨i⟩
    fin_cases i <;> norm_num [witnessRows, witnessPattern, Row.valid, Row.pair, Row.normSq]
  have hall (i : ULift.{u} (Fin 6)) : (witnessRows i).pair (witnessPattern i) 2 3 0 12 := by
    rcases i with ⟨i⟩
    fin_cases i <;> norm_num [witnessRows, witnessPattern, Row.valid, Row.pair, Row.normSq]
  have h' := h witnessRows witnessPattern sign lower upper
    2 3 0 12 1 1 0 1 1 1 2 1 hv (by decide) hall (by decide) rfl rfl
    (by decide) (by decide) 2 2 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro a b; norm_num [Comparison.gap, witnessRows, lower, Row.denominator, Row.normSq, Row.planar]; ring)
    (by intro a b; norm_num [Comparison.gap, witnessRows, upper, Row.denominator, Row.normSq, Row.planar]; ring)
  exact (show ¬ (1 + 1 : ℤ) ≤ |(0 : ℤ)| by decide) (h'.2.2.2 (by decide))

private theorem actual_depends : ObservationalDependence integerReadout actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℤ) ≠ 1
  decide

def realizationSource.{U} : Registration realizationArena.{U} (type_of% @realization_iff.{U}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realization_iff.{U}, rejected, realization_bad⟩
  sensitivity := sensitivity realizationArena.Law actual rejected realization_bad
  dependence := actual_depends

def boundSource.{U} : Registration boundArena.{U} (type_of% @coordinate_bound.{U}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coordinate_bound.{U}, rejected, bound_bad⟩
  sensitivity := sensitivity boundArena.Law actual rejected bound_bad
  dependence := actual_depends

def realizationAudit.{U} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@realization_iff.{U}) (Realization integerReadout) Unit Unit where
  unitName := .str ``realization_iff "audit"
  realizationName := ``realizationSource
  realizationSource := none
  generated := false
  arena := .source ⟨realizationArena.{U}⟩
  objectArena := .source ⟨realizationArena.{U}⟩
  catalog := .anonymous
  localNames := false
  realization := .source realizationArena.{U} ⟨realizationSource.{U}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integerReadout (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundAudit.{U} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coordinate_bound.{U}) (Realization integerReadout) Unit Unit where
  unitName := .str ``coordinate_bound "audit"
  realizationName := ``boundSource
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{U}⟩
  objectArena := .source ⟨boundArena.{U}⟩
  catalog := .anonymous
  localNames := false
  realization := .source boundArena.{U} ⟨boundSource.{U}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integerReadout (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
