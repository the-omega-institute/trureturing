import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex

/-! Register the short interval's imaginary coordinate as a dependent readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex

open _root_.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ : Unit) (n m : ℕ) : ℤ :=
  (intervalProduct n m).im

private def actual :=
  DependentFamily.realize signature observe (fun e => nomatch e)

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ (p n m : ℕ), p.Prime → 1 ≤ n → n < m → m ≤ 2 * n →
    let x := (intervalProduct 0 n).re
    let y := (intervalProduct 0 n).im
    let w := (intervalProduct 0 m).im
    let v := r.readout () n m
    let g := Int.gcd x y
    v ≠ 0 ∧ v.natAbs ≤ (2 * n + 1) ^ (m - n) ∧
      Int.gcd y w = g * Int.gcd (y / (g : ℤ)) v ∧
      p ^ padicValNat p (Int.gcd y w) ≤ p ^ padicValNat p g * (2 * n + 1) ^ (m - n)

private theorem bridge : (type_of% (@twoIndexBound)) ↔ arena.Law actual := Iff.rfl

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (h 2 1 2 (by decide) (by decide) (by decide) (by decide)).1 rfl

def family : DependentFamily.Registration arena (type_of% (@twoIndexBound)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp twoIndexBound, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨1, 1, 2, ?_⟩
    change (intervalProduct 1 1).im ≠ (intervalProduct 1 2).im
    have hzero : (intervalProduct 1 1).im = 0 := by simp [intervalProduct]
    rw [hzero]
    exact (twoIndexBound 2 1 2 (by decide) (by decide) (by decide) (by decide)).1.symm

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@twoIndexBound) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex.twoIndexBound.__information_unit
  realizationName := `Reg.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev prefixSignature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := GaussianInt
  Anchor := Empty
  finiteAnchor := inferInstance

private def prefixReadout (_ _ : Unit) (n : ℕ) : GaussianInt := intervalProduct 0 n

private def prefixActual :=
  DependentFamily.realize prefixSignature prefixReadout (fun e => nomatch e)

private abbrev prefixArena : DependentFamily.Arena where
  signature := prefixSignature
  Law r := ∀ n, r.readout () () n ≠ 0

private def prefixErased :=
  DependentFamily.realize prefixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem prefix_erased_fails : ¬ prefixArena.Law prefixErased := by
  intro h
  exact h 0 rfl

def prefixFamily : DependentFamily.Registration prefixArena (type_of% prefix_ne_zero) where
  actual := prefixActual
  bridge := Iff.rfl
  variation := ⟨prefix_ne_zero, prefixErased, prefix_erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨prefixErased, ?_, rfl, prefix_erased_fails⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), 0, 1, ?_⟩
    change intervalProduct 0 0 ≠ intervalProduct 0 1
    have hzero : intervalProduct 0 0 = 1 := by simp [intervalProduct]
    have hone : intervalProduct 0 1 = ⟨1, 1⟩ := by
      simp [intervalProduct, show Finset.Ioc (0 : ℕ) 1 = {1} from by decide]
    rw [hzero, hone]
    intro h
    have him := congrArg (fun z : GaussianInt => z.im) h
    change (0 : ℤ) = 1 at him
    exact zero_ne_one him

noncomputable def prefixRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      prefix_ne_zero (DependentFamily.Realization prefixSignature) Type Unit where
  unitName := `D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex.prefix_ne_zero.__information_unit
  realizationName := `Reg.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex.prefixFamily
  realizationSource := none
  generated := false
  arena := .source ⟨prefixArena⟩
  objectArena := .source ⟨prefixArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source prefixArena ⟨prefixFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize prefixSignature prefixReadout (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
