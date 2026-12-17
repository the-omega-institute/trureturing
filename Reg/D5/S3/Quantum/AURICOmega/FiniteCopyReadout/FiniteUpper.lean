import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper

open _root_.FiniteCopyUpperBound (discard_tail_of_copies)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped CStarAlgebra
open FiniteCopyUpperBound (tailAndFirst copies)

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private structure Coordinate where
  index : Type u
  finite : Fintype index
  discrete : DecidableEq index
  extraCopies : ℕ

private abbrev signature : Signature.{u+1,u,0,u,0} where
  Params := Coordinate.{u}
  State c := Matrix c.index c.index ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ c := Matrix c.index c.index ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def readFirst (c : Coordinate.{u}) (X : Matrix c.index c.index ℂ) :
    Matrix c.index c.index ℂ := by
  letI : Fintype c.index := c.finite
  letI : DecidableEq c.index := c.discrete
  exact CStarMatrix.ofMatrix.symm ((UnitaryReconstruction.discard
    (tailAndFirst (I := c.index) c.extraCopies)).toCompletelyPositiveMap
      (CStarMatrix.ofMatrix (copies (c.extraCopies+1) X)))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ c X => readFirst c X) (fun e => nomatch e)

private def zeroReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature
  Law r := ∀ {I : Type u} [f : Fintype I] [d : DecidableEq I] (N : ℕ) (X : Matrix I I ℂ),
    X.trace = 1 → r.readout () ⟨I,f,d,N⟩ X = X

private theorem rejects_zero : ¬ arena.{u}.Law zeroReadout := by
  intro h
  let i : ULift.{u} Bool := ⟨true⟩
  let X : Matrix (ULift.{u} Bool) (ULift.{u} Bool) ℂ := Matrix.single i i 1
  have impossible := congrArg (fun X : Matrix (ULift.{u} Bool) (ULift.{u} Bool) ℂ => X i i)
    (h 0 X (by simp [X]))
  have impossible' : (0 : Matrix (ULift.{u} Bool) (ULift.{u} Bool) ℂ) i i = 1 := by
    simpa only [zeroReadout, realize, X, Matrix.single_apply_same] using impossible
  exact zero_ne_one (show (0 : ℂ) = 1 from impossible')

private theorem changes (i j : ULift.{u} Bool) (different : i ≠ j) :
    readFirst ⟨ULift.{u} Bool,inferInstance,inferInstance,0⟩ (Matrix.single i i (1 : ℂ)) ≠
      readFirst ⟨ULift.{u} Bool,inferInstance,inferInstance,0⟩ (Matrix.single j j (1 : ℂ)) := by
  unfold readFirst
  rw [discard_tail_of_copies _ _ (by simp), discard_tail_of_copies _ _ (by simp)]
  intro equal
  have entry := congrArg (fun X : Matrix (ULift.{u} Bool) (ULift.{u} Bool) ℂ => X i i) equal
  norm_num [different, Ne.symm different] at entry

noncomputable def source : Registration arena.{u} (type_of% @discard_tail_of_copies.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@discard_tail_of_copies, zeroReadout, rejects_zero⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, ?_, rejects_zero⟩
      · intro j ne
        exact (ne (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    let i : ULift.{u} Bool := ⟨true⟩
    let j : ULift.{u} Bool := ⟨false⟩
    exact ⟨⟨ULift.{u} Bool,inferInstance,inferInstance,0⟩, Matrix.single i i 1,
      Matrix.single j j 1, changes i j (by simp [i,j])⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@discard_tail_of_copies.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `FiniteCopyUpperBound.discard_tail_of_copies.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c X => readFirst c X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper
