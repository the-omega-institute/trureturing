import D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic

open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℤ) (fun _ => ℤ → ℤ)
private def actual : Realization signature :=
  realize signature (fun _ _ N j => P N j) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q : ℤ) (_hq : q=6 ∨ q= -8) (sign : Bool) (bound : ℕ),
    ∃ N j : ℤ, (bound:ℤ)≤N ∧ 0<j ∧ j<N ∧ R.readout () () N j=q
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨N,j,_,_,_,hzero⟩ := h 6 (Or.inl rfl) false 0
  change (0:ℤ) = 6 at hzero
  norm_num at hzero
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),30,31,?_⟩
  intro h
  have he := congrFun h 11
  change P 30 11 = P 31 11 at he
  norm_num [P] at he
def family : Registration arena (type_of% @unbounded_extremal_residuals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbounded_extremal_residuals, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@unbounded_extremal_residuals) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N j => P N j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Repair

private abbrev polynomialSig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ → ℤ)

private def polynomialActual : Realization polynomialSig :=
  realize polynomialSig (fun _ _ N j => P N j) (fun e => nomatch e)

private def polynomialBad : Realization polynomialSig :=
  realize polynomialSig (fun _ _ _ _ => 1) (fun e => nomatch e)

private theorem polynomialDependence : ObservationalDependence polynomialSig polynomialActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [polynomialActual, realize, P] at h0

private abbrev normArena : Arena where
  signature := polynomialSig
  Law R := ∀ N j : ℤ, (X N j)^2 - 91*(Y N j)^2 = 165-26*R.readout () () N j

private theorem normBad : ¬ normArena.Law polynomialBad := by
  intro h
  have h := h 0 0
  norm_num [polynomialBad, realize, X, Y] at h

def normFamily : Registration normArena (type_of% @norm_residual) where
  actual := polynomialActual
  bridge := Iff.rfl
  variation := ⟨norm_residual, polynomialBad, normBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    normArena.Law polynomialActual polynomialBad normBad
  dependence := polynomialDependence

private abbrev gapArena : Arena where
  signature := polynomialSig
  Law R := ∀ N j : ℤ, R.readout () () N j = 0 ∨ 6 ≤ P N j ∨ P N j ≤ -8

private theorem gapBad : ¬ gapArena.Law polynomialBad := by
  intro h
  have h := h 1 1
  norm_num [polynomialBad, realize, P] at h

def gapFamily : Registration gapArena (type_of% @residual_gap) where
  actual := polynomialActual
  bridge := Iff.rfl
  variation := ⟨residual_gap, polynomialBad, gapBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gapArena.Law polynomialActual polynomialBad gapBad
  dependence := polynomialDependence

private abbrev raySig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℤ × ℤ) (fun _ => ℕ → ℤ × ℤ)

private def rayActual : Realization raySig :=
  realize raySig (fun _ _ z n => ray z n) (fun e => nomatch e)

private def rayBad : Realization raySig :=
  realize raySig (fun _ _ _ _ => (0,0)) (fun e => nomatch e)

private theorem rayDependence : ObservationalDependence raySig rayActual := by
  intro i
  refine ⟨(), (0,0), (1,0), ?_⟩
  intro h
  have h0 := congrArg Prod.fst (congrFun h 0)
  norm_num [rayActual, realize, ray, step] at h0

private abbrev fiberArena : Arena where
  signature := raySig
  Law R := ∀ (q : ℤ) (_hq : q=6 ∨ q= -8) (sign : Bool) (n : ℕ),
    let z := R.readout () () (seed q sign) n
    z.1^2-91*z.2^2=165-26*q ∧ z.1%39=23 ∧
      (z.1+z.2)%2=1 ∧ 23≤z.1 ∧ 1≤z.2

private theorem fiberBad : ¬ fiberArena.Law rayBad := by
  intro h
  have h := h 6 (Or.inl rfl) false 0
  norm_num [rayBad, realize] at h

def fiberFamily : Registration fiberArena (type_of% @four_ray_fibers) where
  actual := rayActual
  bridge := Iff.rfl
  variation := ⟨four_ray_fibers, rayBad, fiberBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    fiberArena.Law rayActual rayBad fiberBad
  dependence := rayDependence

private abbrev recoverArena : Arena where
  signature := raySig
  Law R := ∀ (q : ℤ) (_hq : q=6 ∨ q= -8) (sign : Bool) (n : ℕ),
    let z := R.readout () () (seed q sign) n
    let d := (z.1-23)/39
    let s := (z.2-3*d-2)/2
    P (d+s+2) (s+1)=q

private theorem recoverBad : ¬ recoverArena.Law rayBad := by
  intro h
  have h := h 6 (Or.inl rfl) false 0
  norm_num [rayBad, realize, P] at h

def recoverFamily : Registration recoverArena (type_of% @recover_residual) where
  actual := rayActual
  bridge := Iff.rfl
  variation := ⟨recover_residual, rayBad, recoverBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    recoverArena.Law rayActual rayBad recoverBad
  dependence := rayDependence

end Repair
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
def normRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@norm_residual) (Realization polynomialSig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.normUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.normFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨normFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polynomialSig (fun _ _ x y => P x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def gapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@residual_gap) (Realization polynomialSig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.gapUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polynomialSig (fun _ _ x y => P x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def fiberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@four_ray_fibers) (Realization raySig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.fiberUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.fiberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize raySig (fun _ _ x y => ray x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def recoverRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@recover_residual) (Realization raySig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.recoverUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair.recoverFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recoverArena⟩
  objectArena := .source ⟨recoverArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recoverArena ⟨recoverFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize raySig (fun _ _ x y => ray x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic.Repair

