import D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Typed registrations for the generic and fixed-seed Pell prefix bounds. -/

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : List (Fin 3), ℚ) (fun _ => Coefficients) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature
    (fun _ params p =>
      params.1.foldl (fun Y r => normalizedSquare (frameDephase params.2 r Y)) p.payload)
    (fun e => nomatch e)

private def withoutPinch : Realization signature :=
  realize signature
    (fun _ params p => params.1.foldl (fun Y _ => normalizedSquare Y) p.payload)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (rows : List (Fin 3)) {c : ℚ} {p : Coefficients},
    0 < c → c ≤ 1 → retentionParameter c ≤ 3743 / 36257 →
    0 < p.w → 0 ≤ p.z → HasCap (137 / 10000) p.chart →
      let q := rows.foldl (fun q r => q.step c r) p
      R.readout () ⟨rows, c⟩ p = q.payload ∧
        0 < q.w ∧ 0 ≤ q.z ∧ HasCap (137 / 10000) q.chart

private def witness (x : ℚ) : Coefficients := ⟨1, x, 3/5, 3/5, 1⟩

private theorem withoutPinchFails : ¬ arena.Law withoutPinch := by
  intro h
  have cap : HasCap (137 / 10000) (witness (4/5)).chart := by
    norm_num [HasCap, Coefficients.chart, witness]
  have bad := (h [2] (c := 9/10) (p := witness (4/5))
    (by norm_num) (by norm_num) (by norm_num [retentionParameter])
    (by decide) (by decide) cap).1
  have erased : withoutPinch.readout () ⟨[2], 9/10⟩ (witness (4/5)) 0 1 = 1/5 := by
    decide +kernel
  have expected : ((witness (4/5)).step (9/10) 2).payload 0 1 = 1000/4829 := by
    decide +kernel
  have entry := congrArg (fun Y : Mat => Y 0 1) bad
  change withoutPinch.readout () ⟨[2], 9/10⟩ (witness (4/5)) 0 1 =
    ((witness (4/5)).step (9/10) 2).payload 0 1 at entry
  rw [erased, expected] at entry
  norm_num at entry

private theorem actualDepends : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨[2], 9/10⟩, witness (4/5), witness (1/2), ?_⟩
  intro h
  have first : actual.readout () ⟨[2], 9/10⟩ (witness (4/5)) 0 1 = 1000/4829 := by
    decide +kernel
  have second : actual.readout () ⟨[2], 9/10⟩ (witness (1/2)) 0 1 = 625/3854 := by
    decide +kernel
  have entry := congrArg (fun Y : Mat => Y 0 1) h
  change actual.readout () ⟨[2], 9/10⟩ (witness (4/5)) 0 1 =
    actual.readout () ⟨[2], 9/10⟩ (witness (1/2)) 0 1 at entry
  rw [first, second] at entry
  norm_num at entry

/-- The terminal matrix readout of the chronological retained Pell fold. -/
def source : Registration arena (type_of% @native_cap_foldl) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_cap_foldl, withoutPinch, withoutPinchFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    withoutPinch withoutPinchFails
  dependence := actualDepends

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_cap_foldl) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap "native_cap_foldl")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap.source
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
    (fun _ params p =>
      params.1.foldl (fun Y r => normalizedSquare (frameDephase params.2 r Y)) p.payload)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev seedSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (List (Fin 3)) (fun _ => ℚ) (fun _ => Mat)

private def seedActual : Realization seedSignature :=
  realize seedSignature
    (fun _ rows c => rows.foldl (fun Y r => normalizedSquare (frameDephase c r Y))
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10))
    (fun e => nomatch e)

private abbrev seedArena : Arena where
  signature := seedSignature
  Law R := ∀ (rows : List (Fin 3)) {c : ℚ},
    0 < c → c ≤ 1 → retentionParameter c ≤ 3743 / 36257 →
    ∃ q : Coefficients,
      R.readout () rows c = q.payload ∧ 0 < q.w ∧ 0 ≤ q.z ∧ HasCap (137 / 10000) q.chart

private def depolarized : Realization seedSignature :=
  realize seedSignature (fun _ _ _ => (1 / 4 : ℚ) • (1 : Mat)) (fun e => nomatch e)

private theorem depolarizedFails : ¬ seedArena.Law depolarized := by
  intro h
  obtain ⟨q, hq, _, _, hcap⟩ :=
    h [2] (c := 9 / 10) (by norm_num) (by norm_num) (by norm_num [retentionParameter])
  have hentry := congrArg (fun Y : Mat => Y 0 1) hq
  have hzero : depolarized.readout () [2] (9 / 10) 0 1 = 0 := by decide +kernel
  have hx : q.payload 0 1 = q.x := by
    norm_num [Coefficients.payload, square, Matrix.one_apply]
  change depolarized.readout () [2] (9 / 10) 0 1 = q.payload 0 1 at hentry
  rw [hzero, hx] at hentry
  have hu := hcap.1
  change 0 < 2 * q.x / (q.w + q.z) at hu
  rw [← hentry] at hu
  norm_num at hu

private theorem seedDepends : ObservationalDependence seedSignature seedActual := by
  intro _
  refine ⟨[2], 1, 9 / 10, ?_⟩
  intro h
  have first : seedActual.readout () [2] 1 0 1 = 1 / 5 := by decide +kernel
  have second : seedActual.readout () [2] (9 / 10) 0 1 = 1000 / 4829 := by decide +kernel
  have hentry := congrArg (fun Y : Mat => Y 0 1) h
  change seedActual.readout () [2] 1 0 1 = seedActual.readout () [2] (9 / 10) 0 1 at hentry
  rw [first, second] at hentry
  norm_num at hentry

/-- The terminal matrix of the fixed Pell seed as retention varies at a fixed row history. -/
def seedSource : Registration seedArena (type_of% @native_seed_foldl) where
  actual := seedActual
  bridge := Iff.rfl
  variation := ⟨@native_seed_foldl, depolarized, depolarizedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity seedArena.Law seedActual
    depolarized depolarizedFails
  dependence := seedDepends

def seedRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_seed_foldl) (Realization seedSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap "native_seed_foldl")
    "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap.seedSource
  realizationSource := none
  generated := false
  arena := .source ⟨seedArena⟩
  objectArena := .source ⟨seedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seedArena ⟨seedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seedSignature
    (fun _ rows c => rows.foldl (fun Y r => normalizedSquare (frameDephase c r Y))
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap
