import D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed registrations for the one-step Pell cap and the finite chart fold. -/

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Fin 3, ℚ) (fun _ => Coefficients) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ q p => normalizedSquare (frameDephase q.2 q.1 p.payload))
    (fun e => nomatch e)

private def withoutPinch : Realization signature :=
  realize signature (fun _ _ p => normalizedSquare p.payload) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : Fin 3) {c M : ℚ} {p : Coefficients},
    0 < c → c ≤ 1 → M < 1 → 0 < p.w → 0 ≤ p.z → HasCap M p.chart →
      R.readout () ⟨r, c⟩ p = (p.step c r).payload ∧ HasCap (rowCap c r M) (p.step c r).chart

private def witness (x : ℚ) : Coefficients := ⟨1, x, 3/5, 3/5, 1⟩

private theorem withoutPinchFails : ¬ arena.Law withoutPinch := by
  intro h
  have cap : HasCap 0 (witness (4/5)).chart := by
    norm_num [HasCap, Coefficients.chart, witness]
  have bad := (h 2 (c := 1/2) (p := witness (4/5))
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) cap).1
  have erased : withoutPinch.readout () ⟨2, 1/2⟩ (witness (4/5)) 0 1 = 1/5 := by
    decide +kernel
  have expected : ((witness (4/5)).step (1/2) 2).payload 0 1 = 40/173 := by
    decide +kernel
  have entry := congrArg (fun Y : Mat => Y 0 1) bad
  change withoutPinch.readout () ⟨2, 1/2⟩ (witness (4/5)) 0 1 =
    ((witness (4/5)).step (1/2) 2).payload 0 1 at entry
  rw [erased, expected] at entry
  norm_num at entry

private theorem actualDepends : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1/2⟩, witness (4/5), witness (1/2), ?_⟩
  intro h
  have first : actual.readout () ⟨2, 1/2⟩ (witness (4/5)) 0 1 = 40/173 := by
    decide +kernel
  have second : actual.readout () ⟨2, 1/2⟩ (witness (1/2)) 0 1 = 25/134 := by
    decide +kernel
  have entry := congrArg (fun Y : Mat => Y 0 1) h
  change actual.readout () ⟨2, 1/2⟩ (witness (4/5)) 0 1 =
    actual.readout () ⟨2, 1/2⟩ (witness (1/2)) 0 1 at entry
  rw [first, second] at entry
  norm_num at entry

/-- Register the matrix readout of the one-step Pell cap. -/
def source : Registration arena (type_of% @frameDephase_normalizedSquare_relativeMinusCap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameDephase_normalizedSquare_relativeMinusCap, withoutPinch,
    withoutPinchFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    withoutPinch withoutPinchFails
  dependence := actualDepends

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameDephase_normalizedSquare_relativeMinusCap) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
      "frameDephase_normalizedSquare_relativeMinusCap")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ q p => normalizedSquare (frameDephase q.2 q.1 p.payload)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev chartSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : List (Fin 3), ℚ) (fun _ => Coefficients) (fun _ => Chart)

private def chartActual : Realization chartSignature :=
  realize chartSignature (fun _ params p => chartFold params.2 params.1 p.chart)
    (fun e => nomatch e)

private def skipRows : Realization chartSignature :=
  realize chartSignature (fun _ _ p => p.chart) (fun e => nomatch e)

private abbrev chartArena : Arena where
  signature := chartSignature
  Law R := ∀ (rows : List (Fin 3)) {c : ℚ} {p : Coefficients},
    0 < c → 0 < p.w → 0 < p.x → 0 ≤ p.z → 0 < p.a → 0 < p.b →
      (rows.foldl (fun q r => q.step c r) p).chart = R.readout () ⟨rows, c⟩ p

private def seed : Coefficients := ⟨1 / 4, 1 / 5, 3 / 20, 3 / 20, 1 / 4⟩

private theorem skipRowsFails : ¬ chartArena.Law skipRows := by
  intro h
  have bad := h [0] (c := 9 / 10) (p := seed)
    (by norm_num) (by norm_num [seed]) (by norm_num [seed]) (by norm_num [seed])
    (by norm_num [seed]) (by norm_num [seed])
  have advanced : ((seed.step (9 / 10) 0).chart).h = 1 / 361 := by decide +kernel
  have skipped : seed.chart.h = 0 := by decide +kernel
  have coord := congrArg Chart.h bad
  change (seed.step (9 / 10) 0).chart.h = seed.chart.h at coord
  rw [advanced, skipped] at coord
  norm_num at coord

private theorem chartDepends : ObservationalDependence chartSignature chartActual := by
  intro _
  refine ⟨⟨[0], 9 / 10⟩, seed, {seed with z := 0}, ?_⟩
  intro h
  have first : (chartFold (9 / 10) [0] seed.chart).h = 1 / 361 := by decide +kernel
  have second : (chartFold (9 / 10) [0] {seed with z := 0}.chart).h = 1 / 19 := by
    decide +kernel
  have coord := congrArg Chart.h h
  change (chartFold (9 / 10) [0] seed.chart).h =
    (chartFold (9 / 10) [0] {seed with z := 0}.chart).h at coord
  rw [first, second] at coord
  norm_num at coord

/-- The terminal chart readout of the chronological Pell fold. -/
def chartSource : Registration chartArena (type_of% @Coefficients.chart_foldl) where
  actual := chartActual
  bridge := Iff.rfl
  variation := ⟨@Coefficients.chart_foldl, skipRows, skipRowsFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity chartArena.Law chartActual
    skipRows skipRowsFails
  dependence := chartDepends

def chartRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Coefficients.chart_foldl) (Realization chartSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap.Coefficients "chart_foldl")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap.chartSource
  realizationSource := none
  generated := false
  arena := .source ⟨chartArena⟩
  objectArena := .source ⟨chartArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chartArena ⟨chartSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chartSignature
    (fun _ params p => chartFold params.2 params.1 p.chart) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
