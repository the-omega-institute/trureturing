import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi
import Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import Reg.Support.UniverseSingleReadout

/-! The dependent readout of the projected coupling compares two states in Q. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.D5.S3.VertexAlgebra.StateField.BorcherdsPermutations (modesOfStateField)
open _root_.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
open _root_.Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction (zeroVertexAlgebra)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
noncomputable section

universe u v w z

private abbrev ZeroSpace := ULift.{u} (Fin 0) → ℂ

private def zeroOPE :
    LocalOPE (Q := ZeroSpace.{w}) (R := ZeroSpace.{z}) zeroVertexAlgebra.{u}
      (0 : LinearMap.BilinForm ℂ (ZeroSpace.{v})) 0 0 where
  iP := 0
  iQ := 0
  iR := 0
  π := 0
  conformal := 0
  C := 0
  project_primary _ := Subsingleton.elim _ _
  project_vacuum := Subsingleton.elim _ _
  ope_two _ _ := Subsingleton.elim _ _
  ope_one _ _ := Subsingleton.elim _ _
  ope_zero _ _ := Subsingleton.elim _ _
  primary_commutator_vacuum _ := Subsingleton.elim _ _
  translation_mode _ _ _ := Subsingleton.elim _ _
  conformal_translation _ := Subsingleton.elim _ _
  conformal_weight _ := Subsingleton.elim _ _
  project_translation _ := Subsingleton.elim _ _
  normal_left_zero _ _ _ := Subsingleton.elim _ _
  normal_right_tail _ _ _ _ := Subsingleton.elim _ _

private abbrev stateSignature := signature (Type w) id (fun Q => Q → Prop)

private def stateEquality : Realization stateSignature.{w} :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

private def stateDisequality : Realization stateSignature.{w} :=
  realize _ (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private abbrev stateArena : Arena where
  signature := stateSignature.{w}
  Law r := ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (H : LocalOPE (Q := Q) F s B D) (π₄ : V →ₗ[ℂ] Q)
    (_translate : F.translation = modesOfStateField F.stateField 0 H.conformal)
    (_highest : ∀ (a : P) (m : ℤ), 0 < m →
      modesOfStateField F.stateField (m + 1) H.conformal (H.iP a) = 0)
    (_projectPrimary : ∀ q, π₄ (H.iQ q) = q)
    (_projectNegative : ∀ (n : ℤ), n ≤ 0 →
      ∀ v, π₄ (modesOfStateField F.stateField n H.conformal v) = 0)
    (_hs : s.IsSymm) (_hC : ∀ a b, H.C a b = H.C b a) (a b c : P),
    r.readout () Q (π₄ (modesOfStateField F.stateField 3 (H.iR (D (wedge a b))) (H.iP c)))
      ((1 / 2 : ℂ) • (H.shiftedAction π₄ a (H.C b c) - H.shiftedAction π₄ b (H.C a c)) +
        H.C a (B (wedge b c)) - H.C b (B (wedge a c)) -
        (19 / 75 : ℂ) • H.C (B (wedge a b)) c)

private theorem stateRejected : ¬ stateArena.{u,v,w,z}.Law stateDisequality := by
  intro law
  refine law zeroOPE.{u,v,w,z} 0 (Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) ⟨fun _ _ => rfl⟩
    (fun _ _ => Subsingleton.elim _ _) 0 0 0 ?_
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton ZeroSpace.{w})) _ _

def shiftedSource : Registration stateArena.{u,v,w,z}
    (type_of% @LocalOPE.shifted_jacobi.{u,v,w,z}) where
  actual := stateEquality
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.shifted_jacobi, stateDisequality, stateRejected⟩
  sensitivity := sensitivity _ _ _ stateRejected
  dependence := by
    intro i
    refine ⟨ULift.{w} ℂ, ULift.up 0, ULift.up 1, ?_⟩
    intro h
    have he : (ULift.up (1 : ℂ) : ULift.{w} ℂ) = ULift.up 0 :=
      Eq.mp (congrFun h (ULift.up 0)) rfl
    exact one_ne_zero (congrArg ULift.down he)

def shiftedRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@LocalOPE.shifted_jacobi.{u,v,w,z}) (Realization stateSignature.{w}) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE.shifted_jacobi.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi.shiftedSource
  realizationSource := none
  arena := .source ⟨stateArena⟩
  objectArena := .source ⟨stateArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source stateArena ⟨shiftedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stateSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi
