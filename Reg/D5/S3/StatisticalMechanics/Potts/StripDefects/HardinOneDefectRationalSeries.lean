import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The integer coefficient readouts of the five formal series. -/

namespace Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries

open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit PowerSeries

noncomputable section


abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

private def rejected (f : ℕ → ℤ) : Realization signature :=
  realize signature (fun _ _ n => f n + 1) (fun e => nomatch e)

private abbrev coefficientArena (num q : List ℤ) : Arena where
  signature := signature
  Law R := mk (R.readout () ()) = poly num * invOfUnit (poly q ^ 2) 1

private theorem rejected_law {f : ℕ → ℤ} {num q : List ℤ}
    (h : mk f = poly num * invOfUnit (poly q ^ 2) 1) :
    ¬ (coefficientArena num q).Law (rejected f) := by
  intro hr
  have he := congrArg (coeff 0) (hr.trans h.symm)
  simp only [coeff_mk, rejected, realize] at he
  omega

namespace A229529

open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip (a)

abbrev arena : Arena := coefficientArena [2, -12, 36, -32, 8] [1, -5, 2]

def family : Registration arena
    (type_of% @a229529_series) :=
  {
    actual := realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e)
    bridge := Iff.rfl
    variation := ⟨a229529_series, rejected _, rejected_law a229529_series⟩
    sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
      _ _ _ (rejected_law a229529_series)
    dependence := by
      intro role
      refine ⟨(), 0, 1, ?_⟩
      change (a 1 : ℤ) ≠ (a 2 : ℤ)
      have h0 : (a 1 : ℤ) = 2 := seed529 0
      have h1 : (a 2 : ℤ) = 8 := seed529 1
      intro he
      exact (by decide : (2 : ℤ) ≠ 8) (h0.symm.trans (he.trans h1)) }

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a229529_series) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries.A229529.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A229529

namespace A229530

open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip (a)

abbrev arena : Arena := coefficientArena [6, -48, 199, -274, 105] [1, -7, 4]

def family : Registration arena
    (type_of% @a229530_series) :=
  {
    actual := realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e)
    bridge := Iff.rfl
    variation := ⟨a229530_series, rejected _, rejected_law a229530_series⟩
    sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
      _ _ _ (rejected_law a229530_series)
    dependence := by
      intro role
      refine ⟨(), 0, 1, ?_⟩
      change (a 1 : ℤ) ≠ (a 2 : ℤ)
      have h0 : (a 1 : ℤ) = 6 := seed530 0
      have h1 : (a 2 : ℤ) = 36 := seed530 1
      intro he
      exact (by decide : (6 : ℤ) ≠ 36) (h0.symm.trans (he.trans h1)) }

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a229530_series) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries.A229530.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A229530

namespace A229531

open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531Strip (a)

abbrev arena : Arena := coefficientArena [16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64] [1, -14, 45, -15, -36, 19, -2]

def family : Registration arena
    (type_of% @a229531_series) :=
  {
    actual := realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e)
    bridge := Iff.rfl
    variation := ⟨a229531_series, rejected _, rejected_law a229531_series⟩
    sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
      _ _ _ (rejected_law a229531_series)
    dependence := by
      intro role
      refine ⟨(), 0, 1, ?_⟩
      change (a 1 : ℤ) ≠ (a 2 : ℤ)
      have h0 : (a 1 : ℤ) = 16 := seed531 0
      have h1 : (a 2 : ℤ) = 112 := seed531 1
      intro he
      exact (by decide : (16 : ℤ) ≠ 112) (h0.symm.trans (he.trans h1)) }

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a229531_series) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries.A229531.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A229531

namespace A229535

open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229535Strip (a)

abbrev arena : Arena := coefficientArena [0, 4, -8, 4] [1, -2, -2]

def family : Registration arena
    (type_of% @a229535_series) :=
  {
    actual := realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e)
    bridge := Iff.rfl
    variation := ⟨a229535_series, rejected _, rejected_law a229535_series⟩
    sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
      _ _ _ (rejected_law a229535_series)
    dependence := by
      intro role
      refine ⟨(), 0, 1, ?_⟩
      change (a 1 : ℤ) ≠ (a 2 : ℤ)
      have h0 : (a 1 : ℤ) = 0 := seed535 0
      have h1 : (a 2 : ℤ) = 4 := seed535 1
      intro he
      exact (by decide : (0 : ℤ) ≠ 4) (h0.symm.trans (he.trans h1)) }

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a229535_series) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries.A229535.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A229535

namespace A229536

open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229536Strip (a)

abbrev arena : Arena := coefficientArena [0, 20, -62, 33, 40, -3, -16, 4] [1, -3, -4, 2]

def family : Registration arena
    (type_of% @a229536_series) :=
  {
    actual := realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e)
    bridge := Iff.rfl
    variation := ⟨a229536_series, rejected _, rejected_law a229536_series⟩
    sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
      _ _ _ (rejected_law a229536_series)
    dependence := by
      intro role
      refine ⟨(), 0, 1, ?_⟩
      change (a 1 : ℤ) ≠ (a 2 : ℤ)
      have h0 : (a 1 : ℤ) = 0 := seed536 0
      have h1 : (a 2 : ℤ) = 20 := seed536 1
      intro he
      exact (by decide : (0 : ℤ) ≠ 20) (h0.symm.trans (he.trans h1)) }

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a229536_series) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries.A229536.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => (a (j + 1) : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A229536

end
end Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
