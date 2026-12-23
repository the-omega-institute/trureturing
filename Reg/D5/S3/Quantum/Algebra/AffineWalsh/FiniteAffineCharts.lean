import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (BitVec 6)
    (fun _ => Affine) (fun _ => Cell)

private def actual : Realization signature :=
  realize signature (fun _ w f => eval f (cellWord.symm w)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ w _ => cellWord.symm w) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (s w : BitVec 6),
    let code : Fin 4096 := ⟨1344 + (s ^^^ 42).toNat, by
      have h := (s ^^^ 42).isLt
      omega⟩
    cellWord (R.readout () w (affineCode.symm code)) = w ^^^ (s ^^^ 42)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 0 0
  change cellWord (cellWord.symm 0) = 0 ^^^ (0 ^^^ 42) at bad
  rw [show cellWord (cellWord.symm 0) = 0 from cellWord.apply_symm_apply _] at bad
  exact (by decide : (0 : BitVec 6) ≠ 0 ^^^ (0 ^^^ 42)) bad

def family : Registration arena (type_of% xor_chart_as_affine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨xor_chart_as_affine, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨0, affineCode.symm 1344, affineCode.symm 1386, ?_⟩
    intro equality
    have hw := congrArg cellWord equality
    change cellWord (eval (affineCode.symm 1344) (cellWord.symm 0)) =
      cellWord (eval (affineCode.symm 1386) (cellWord.symm 0)) at hw
    have identityChart : cellWord (eval (affineCode.symm 1344) (cellWord.symm 0)) = 0 :=
      xor_chart_as_affine 42 0
    have translatedChart : cellWord (eval (affineCode.symm 1386) (cellWord.symm 0)) = 42 :=
      xor_chart_as_affine 0 0
    rw [identityChart, translatedChart] at hw
    exact (by decide : (0 : BitVec 6) ≠ 42) hw

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      xor_chart_as_affine (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts.xor_chart_as_affine.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w f => eval f (cellWord.symm w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
