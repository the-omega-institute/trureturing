import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi
import Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import Reg.Support.UniverseSingleReadout

/-! Equality readouts on the weight-four primary space. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.D5.S3.VertexAlgebra.StateField.BorcherdsPermutations (modesOfStateField)
open _root_.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
open _root_.Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction (zeroVertexAlgebra)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators TensorProduct

set_option autoImplicit false
noncomputable section

universe u v w z i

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

private theorem stateDependence :
    ∀ j : stateSignature.{w}.Role, ∃ (Q : Type w) (x y : Q),
      stateEquality.readout j Q x ≠ stateEquality.readout j Q y := by
  intro j
  refine ⟨ULift.{w} ℂ, ULift.up 0, ULift.up 1, ?_⟩
  intro h
  have he : (ULift.up (1 : ℂ) : ULift.{w} ℂ) = ULift.up 0 :=
    Eq.mp (congrFun h (ULift.up 0)) rfl
  exact one_ne_zero (congrArg ULift.down he)

private def cyclicLaw (r : Realization stateSignature.{w}) : Prop :=
  ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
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
    r.readout () Q
      ((131 / 75 : ℂ) • (H.C (B (wedge a b)) c + H.C (B (wedge b c)) a +
        H.C (B (wedge c a)) b))
      (H.shiftedWeightFiveAction π₄ (D (wedge a b)) c +
        H.shiftedWeightFiveAction π₄ (D (wedge b c)) a +
        H.shiftedWeightFiveAction π₄ (D (wedge c a)) b)

private abbrev cyclicArena : Arena where
  signature := stateSignature.{w}
  Law := cyclicLaw.{u,v,w,z}

private theorem cyclicRejected : ¬ cyclicArena.{u,v,w,z}.Law stateDisequality := by
  intro law
  refine law zeroOPE.{u,v,w,z} 0 (Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) ⟨fun _ _ => rfl⟩
    (fun _ _ => Subsingleton.elim _ _) 0 0 0 ?_
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton ZeroSpace.{w})) _ _

private abbrev cyclicStatement := type_of% @LocalOPE.cyclic_jacobi.{u,v,w,z}

def cyclicSource : Registration cyclicArena.{u,v,w,z} cyclicStatement.{u,v,w,z} where
  actual := stateEquality
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.cyclic_jacobi, stateDisequality, cyclicRejected⟩
  sensitivity := sensitivity _ _ _ cyclicRejected
  dependence := stateDependence

def cyclicRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@LocalOPE.cyclic_jacobi.{u,v,w,z}) (Realization stateSignature.{w}) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE.cyclic_jacobi.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi.cyclicSource
  realizationSource := none
  arena := .source ⟨cyclicArena⟩
  objectArena := .source ⟨cyclicArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source cyclicArena ⟨cyclicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stateSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi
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

private def kernelLaw (r : Realization stateSignature.{w}) : Prop :=
  ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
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
    (_hs : s.IsSymm) (_hC : ∀ a b, H.C a b = H.C b a)
    {ι : Type i} (t : Finset ι) (k : ι → ℂ) (a b c : ι → P)
    (_h : (∑ j ∈ t, k j • ((D (wedge (a j) (b j)) ⊗ₜ[ℂ] c j) +
      (D (wedge (b j) (c j)) ⊗ₜ[ℂ] a j) + (D (wedge (c j) (a j)) ⊗ₜ[ℂ] b j))) = 0),
    r.readout () Q
      ((∑ j ∈ t, k j • (H.C (B (wedge (a j) (b j))) (c j) +
        H.C (B (wedge (b j) (c j))) (a j) + H.C (B (wedge (c j) (a j))) (b j))) : Q) (0 : Q)

private abbrev kernelArena : Arena where
  signature := stateSignature.{w}
  Law := kernelLaw.{u,v,w,z,i}

private theorem kernelRejected : ¬ kernelArena.{u,v,w,z,i}.Law stateDisequality := by
  intro law
  refine law zeroOPE.{u,v,w,z} 0 (Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) ⟨fun _ _ => rfl⟩
    (fun _ _ => Subsingleton.elim _ _) (ι := ULift.{i} (Fin 0)) ∅ 0 0 0 0
    Finset.sum_empty ?_
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton ZeroSpace.{w})) _ _

private abbrev kernelStatement := type_of% @LocalOPE.cyclic_bracket_sum_eq_zero.{u,v,w,z,i}

def kernelSource : Registration kernelArena.{u,v,w,z,i} kernelStatement.{u,v,w,z,i} where
  actual := stateEquality
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.cyclic_bracket_sum_eq_zero, stateDisequality, kernelRejected⟩
  sensitivity := sensitivity _ _ _ kernelRejected
  dependence := stateDependence

set_option linter.style.longLine false in
def kernelRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@LocalOPE.cyclic_bracket_sum_eq_zero.{u,v,w,z,i})
    (Realization stateSignature.{w}) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE.cyclic_bracket_sum_eq_zero.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi.kernelSource
  realizationSource := none
  arena := .source ⟨kernelArena⟩
  objectArena := .source ⟨kernelArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source kernelArena ⟨kernelSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stateSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCyclicJacobi
