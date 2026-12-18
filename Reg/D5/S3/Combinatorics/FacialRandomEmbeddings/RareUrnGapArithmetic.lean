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
