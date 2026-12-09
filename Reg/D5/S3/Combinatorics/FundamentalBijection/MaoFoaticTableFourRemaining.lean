import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readings for Mao's pointwise identities and the two shared counting invariants. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining

open LeanInformationAudit Equiv
open _root_.D5.S3.Combinatorics.FundamentalBijection
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun _ => ℤ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

namespace Row6

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = fix p 0 - fix (inversionDihedral p) 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row6 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) at bad
  have h : fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row6) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row6, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row6) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row6.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row6.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row6

namespace Row6Caption

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = -fix p (Fin.last n) - (-fix (inversionDihedral p) (Fin.last n))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row6_caption (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) at bad
  have h : fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row6_caption) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row6_caption, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row6_caption) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row6Caption.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row6Caption.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row6Caption

namespace Row5Caption

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = -fix p (Fin.last n) - (-fix (MaoFoaticRowFive.inversionRotation p) (Fin.last n))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row5_caption (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) at bad
  have h : fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) (Fin.last 0) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row5_caption) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row5_caption, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row5_caption) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row5Caption.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row5Caption.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row5Caption

namespace Row10

private def actual : Realization signature :=
  realize signature (fun _ _n p => weakExcedances p + excedances p) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, (Equiv.swap 0 1) * (Equiv.swap 1 2), ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = excedances p - excedances (rotationInversion p) + ((n + 1 : ℕ) : ℤ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row10 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = weakExcedances (1 : Perm (Fin 1)) + excedances (1 : Perm (Fin 1)) at bad
  have h : weakExcedances (1 : Perm (Fin 1)) + excedances (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row10) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row10, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row10) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row10.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row10.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row10

namespace Row11

private def actual : Realization signature :=
  realize signature (fun _ _n p => weakExcedances p + excedances p) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, (Equiv.swap 0 1) * (Equiv.swap 1 2), ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = excedances p - excedances (rotationRotation p) + ((n + 1 : ℕ) : ℤ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row11 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = weakExcedances (1 : Perm (Fin 1)) + excedances (1 : Perm (Fin 1)) at bad
  have h : weakExcedances (1 : Perm (Fin 1)) + excedances (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row11) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row11, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row11) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row11.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row11.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row11

namespace Row12

private def actual : Realization signature :=
  realize signature (fun _ _n p => leftMaxima p - rightMinima p) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, (Equiv.swap 0 1) * (Equiv.swap 1 2), ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = leftMaxima p - leftMaxima (rotationInversion p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row12 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = leftMaxima (1 : Perm (Fin 1)) - rightMinima (1 : Perm (Fin 1)) at bad
  have h : leftMaxima (1 : Perm (Fin 1)) - rightMinima (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row12) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row12, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row12) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row12.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row12.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row12

namespace Row13

private def actual : Realization signature :=
  realize signature (fun _ _n p => leftMaxima p - rightMinima p) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, (Equiv.swap 0 1) * (Equiv.swap 1 2), ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = leftMaxima p - leftMaxima (rotationRotation p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row13 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (-1 : ℤ) = leftMaxima (1 : Perm (Fin 1)) - rightMinima (1 : Perm (Fin 1)) at bad
  have h : leftMaxima (1 : Perm (Fin 1)) - rightMinima (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @table4_row13) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row13, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row13) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row13.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Row13.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row13

namespace Deficiency

private def actual : Realization signature :=
  realize signature (fun _ _n p => deficiencies (conjugatedRotation p)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, Equiv.swap 0 1, ?_⟩
  change deficiencies (conjugatedRotation (1 : Perm (Fin 3))) ≠
    deficiencies (conjugatedRotation (Equiv.swap 0 1 : Perm (Fin 3)))
  rw [deficiencies_conjugatedRotation, deficiencies_conjugatedRotation]
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = deficiencies p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  change (-1 : ℤ) = deficiencies (1 : Perm (Fin 1)) at bad
  have h : deficiencies (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @deficiencies_conjugatedRotation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@deficiencies_conjugatedRotation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deficiencies_conjugatedRotation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Deficiency.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.Deficiency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Deficiency

namespace RightMinimum

private def actual : Realization signature :=
  realize signature (fun _ _n p => rightMinima (conjugatedRotation p)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 1, Equiv.swap 0 1, ?_⟩
  change rightMinima (conjugatedRotation (1 : Perm (Fin 3))) ≠
    rightMinima (conjugatedRotation (Equiv.swap 0 1 : Perm (Fin 3)))
  rw [rightMinima_conjugatedRotation, rightMinima_conjugatedRotation]
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = rightMinima p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  change (-1 : ℤ) = rightMinima (1 : Perm (Fin 1)) at bad
  have h : rightMinima (1 : Perm (Fin 1)) ≠ (-1 : ℤ) := by decide_cbv
  exact h bad.symm

def family : Registration arena (type_of% @rightMinima_conjugatedRotation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rightMinima_conjugatedRotation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rightMinima_conjugatedRotation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.RightMinimum.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining.RightMinimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightMinimum

end Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
