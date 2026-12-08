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

private def family (rhs : Statistic) (good : (arena rhs).Law actual) :
    Registration (arena rhs) (∀ {n : ℕ} (p : Perm (Fin (n + 1))),
      fix p 0 - fix p (Fin.last n) = rhs p) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨good, rejected, rejected_law rhs good⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (arena rhs).Law actual rejected (rejected_law rhs good)
  dependence := dependence

private def rhs3 : Statistic := fun {n} p =>
  -fix p (Fin.last n) - lastToFirst p -
    (-fix (foatic rotation complement p) (Fin.last n) - lastToFirst (foatic rotation complement p))

def family3 : Registration (arena rhs3) (type_of% @table4_row3) :=
  family rhs3 @table4_row3

private def rhs4 : Statistic := fun {n} p =>
  fix p 0 + lastToFirst p -
    (fix (foatic rotation reversal p) 0 + lastToFirst (foatic rotation reversal p))

def family4 : Registration (arena rhs4) (type_of% @table4_row4) :=
  family rhs4 @table4_row4

private def rhs7 : Statistic := fun {n} p =>
  fix p 0 - fix (foatic antidiagonal Equiv.symm p) 0

def family7 : Registration (arena rhs7) (type_of% @table4_row7) :=
  family rhs7 @table4_row7

private def rhs7_alternate : Statistic := fun {n} p =>
  -fix p (Fin.last n) - (-fix (foatic antidiagonal Equiv.symm p) (Fin.last n))

def family7_alternate : Registration (arena rhs7_alternate) (type_of% @table4_row7_alternate) :=
  family rhs7_alternate @table4_row7_alternate

private def rhs8 : Statistic := fun {n} p =>
  -fix p (Fin.last n) - oneCycle p -
    (-fix (foatic complement rotation p) (Fin.last n) - oneCycle (foatic complement rotation p))

def family8 : Registration (arena rhs8) (type_of% @table4_row8) :=
  family rhs8 @table4_row8

private def rhs9 : Statistic := fun {n} p =>
  fix p 0 + oneCycle p -
    (fix (foatic reversal rotation p) 0 + oneCycle (foatic reversal rotation p))

def family9 : Registration (arena rhs9) (type_of% @table4_row9) :=
  family rhs9 @table4_row9

private def attach (rhs : Statistic)
    {claim : Prop} (proof : claim) (realized : Registration (arena rhs) claim)
    (unitName realizationName : Lean.Name) :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      proof (Realization signature) Unit Unit where
  unitName := unitName
  realizationName := realizationName
  realizationSource := none
  generated := false
  arena := .source ⟨arena rhs⟩
  objectArena := .source ⟨arena rhs⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena rhs) ⟨realized⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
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

def registration3 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row3) (Realization signature) Unit Unit :=
  attach rhs3 (@table4_row3) family3
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit3
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family3

def registration4 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row4) (Realization signature) Unit Unit :=
  attach rhs4 (@table4_row4) family4
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit4
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family4

def registration7 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row7) (Realization signature) Unit Unit :=
  attach rhs7 (@table4_row7) family7
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit7
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family7

def registration7_alternate : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row7_alternate) (Realization signature) Unit Unit :=
  attach rhs7_alternate (@table4_row7_alternate) family7_alternate
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit7_alternate
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family7_alternate

def registration8 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row8) (Realization signature) Unit Unit :=
  attach rhs8 (@table4_row8) family8
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit8
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family8

def registration9 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row9) (Realization signature) Unit Unit :=
  attach rhs9 (@table4_row9) family9
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.unit9
    `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour.family9

end Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
