import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readings of the endpoint statistic for Mao's Table 4 identities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open LeanInformationAudit Equiv
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun _ => ℤ)

private abbrev Statistic := ∀ {n : ℕ}, Perm (Fin (n + 1)) → ℤ

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

private abbrev arena (rhs : Statistic) : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))), f.readout () n p = rhs p

private theorem rejected_law (rhs : Statistic) (good : (arena rhs).Law actual) :
    ¬ (arena rhs).Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  rw [← good (1 : Perm (Fin 1))] at bad
  change (1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) 0 at bad
  omega

private def rhs3 : Statistic := fun {n} p =>
  -fix p (Fin.last n) - lastToFirst p -
    (-fix (foatic rotation complement p) (Fin.last n) - lastToFirst (foatic rotation complement p))

private abbrev arena3 : Arena := arena rhs3

def family3 : Registration arena3 (type_of% @table4_row3) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row3, rejected, rejected_law rhs3 @table4_row3⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena3.Law actual rejected (rejected_law rhs3 @table4_row3)
  dependence := dependence

private def rhs4 : Statistic := fun {n} p =>
  fix p 0 + lastToFirst p -
    (fix (foatic rotation reversal p) 0 + lastToFirst (foatic rotation reversal p))

private abbrev arena4 : Arena := arena rhs4

def family4 : Registration arena4 (type_of% @table4_row4) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row4, rejected, rejected_law rhs4 @table4_row4⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena4.Law actual rejected (rejected_law rhs4 @table4_row4)
  dependence := dependence

private def rhs7 : Statistic := fun {n} p =>
  fix p 0 - fix (foatic antidiagonal Equiv.symm p) 0

private abbrev arena7 : Arena := arena rhs7

def family7 : Registration arena7 (type_of% @table4_row7) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row7, rejected, rejected_law rhs7 @table4_row7⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena7.Law actual rejected (rejected_law rhs7 @table4_row7)
  dependence := dependence

private def rhs7_alternate : Statistic := fun {n} p =>
  -fix p (Fin.last n) - (-fix (foatic antidiagonal Equiv.symm p) (Fin.last n))

private abbrev arena7_alternate : Arena := arena rhs7_alternate

def family7_alternate : Registration arena7_alternate (type_of% @table4_row7_alternate) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row7_alternate, rejected, rejected_law rhs7_alternate @table4_row7_alternate⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena7_alternate.Law actual rejected (rejected_law rhs7_alternate @table4_row7_alternate)
  dependence := dependence

private def rhs8 : Statistic := fun {n} p =>
  -fix p (Fin.last n) - oneCycle p -
    (-fix (foatic complement rotation p) (Fin.last n) - oneCycle (foatic complement rotation p))

private abbrev arena8 : Arena := arena rhs8

def family8 : Registration arena8 (type_of% @table4_row8) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row8, rejected, rejected_law rhs8 @table4_row8⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena8.Law actual rejected (rejected_law rhs8 @table4_row8)
  dependence := dependence

private def rhs9 : Statistic := fun {n} p =>
  fix p 0 + oneCycle p -
    (fix (foatic reversal rotation p) 0 + oneCycle (foatic reversal rotation p))

private abbrev arena9 : Arena := arena rhs9

def family9 : Registration arena9 (type_of% @table4_row9) where
  actual := realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@table4_row9, rejected, rejected_law rhs9 @table4_row9⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena9.Law actual rejected (rejected_law rhs9 @table4_row9)
  dependence := dependence

def registration3 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row3) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit3
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family3
  realizationSource := none
  generated := false
  arena := .source ⟨arena3⟩
  objectArena := .source ⟨arena3⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena3 ⟨family3⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

def registration4 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row4) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit4
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family4
  realizationSource := none
  generated := false
  arena := .source ⟨arena4⟩
  objectArena := .source ⟨arena4⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena4 ⟨family4⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

def registration7 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row7) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit7
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family7
  realizationSource := none
  generated := false
  arena := .source ⟨arena7⟩
  objectArena := .source ⟨arena7⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena7 ⟨family7⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

def registration7_alternate : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row7_alternate) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit7_alternate
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family7_alternate
  realizationSource := none
  generated := false
  arena := .source ⟨arena7_alternate⟩
  objectArena := .source ⟨arena7_alternate⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena7_alternate ⟨family7_alternate⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

def registration8 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row8) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit8
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family8
  realizationSource := none
  generated := false
  arena := .source ⟨arena8⟩
  objectArena := .source ⟨arena8⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena8 ⟨family8⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

def registration9 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row9) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit9
  realizationName :=
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family9
  realizationSource := none
  generated := false
  arena := .source ⟨arena9⟩
  objectArena := .source ⟨arena9⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena9 ⟨family9⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n p => fix p 0 - fix p (Fin.last n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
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

end Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
