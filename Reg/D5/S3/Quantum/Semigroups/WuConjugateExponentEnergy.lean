import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy

/-! Source-bound observation of equality of the physical generator traces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy

open Matrix LeanInformationAudit
open scoped ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {n : Type u} {ι : Type v} [Fintype n] [DecidableEq n] [Fintype ι]
      {D ρ : Matrix n n ℂ} (_hD : D.PosDef) (_hρ : ρ.PosSemidef)
      (a b : ι → ℝ) (J : ι → Matrix n n ℂ) {s : ℝ}
      (_hs : 1 < s) (_ha : ∀ k, 0 < a k) (_hb : ∀ k, 0 < b k)
      (_hJ : ∀ k, D * J k * D⁻¹ = (a k / b k) • J k),
    W.readout () () (generatorTrace s D ρ a b J)
      (generatorTrace (s / (s - 1)) D ρ a b J)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a : PUnit.{v + 1} → ℝ := fun _ => 1
  let J : PUnit.{v + 1} → Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := fun _ => 0
  have hD : (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ).PosDef := Matrix.PosDef.one
  have hρ : (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ).PosSemidef :=
    Matrix.PosSemidef.zero
  have hs : (1 : ℝ) < 2 := by norm_num
  have ha : ∀ k, 0 < a k := fun _ => zero_lt_one
  have hJ : ∀ k, (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) * J k *
      (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ)⁻¹ = (a k / a k) • J k := by
    intro k
    simp [J]
  exact (h hD hρ a a J hs ha ha hJ)
    (generatorTrace_eq_conjugate hD hρ a a J hs ha ha hJ)

def traceReadout : Registration arena.{u,v}
    (type_of% @generatorTrace_eq_conjugate.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@generatorTrace_eq_conjugate.{u,v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro hreadout
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (Eq.mp (congrFun hreadout 0) rfl)

def traceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@generatorTrace_eq_conjugate.{u,v}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy.generatorTrace_eq_conjugate.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy.traceReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨traceReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy
