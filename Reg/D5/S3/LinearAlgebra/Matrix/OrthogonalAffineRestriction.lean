import D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Field.Rat

/-! Source audits for the normal-support and affine-span identification laws. -/

open Matrix
open LeanInformationAudit
open D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction

universe u v

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Type v

private abbrev Scalar := ULift.{v} ℚ
private abbrev Index := ULift.{u} Unit
private abbrev Three := ULift.{u} (Fin 3)

local instance : IsStrictOrderedRing Scalar.{v} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

set_option linter.checkUnivs false in
private abbrev normalSignature := signature Params.{u,v} (fun p => p.1 → p.2) (fun p => p.1 → p.2)

set_option linter.checkUnivs false in
private abbrev pointsSignature :=
  signature Params.{u,v} (fun p => Set (p.1 → p.2)) (fun p => Set (p.1 → p.2))

private def normalActual : Realization normalSignature.{u,v} :=
  realize normalSignature (fun _ _ n => n) (fun e => nomatch e)

private def normalRejected : Realization normalSignature.{u,v} :=
  realize normalSignature
    (fun _ ⟨I,_⟩ n i => n (Classical.choice (show Nonempty I from ⟨i⟩))) (fun e => nomatch e)

private def pointsActual : Realization pointsSignature.{u,v} :=
  realize pointsSignature (fun _ _ S => S) (fun e => nomatch e)

private def pointsRejected : Realization pointsSignature.{u,v} :=
  realize pointsSignature (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev normalArena : Arena where
  signature := normalSignature.{u,v}
  Law Q := ∀ {I : Type u} {K : Type v} [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : I → K) (_ : n ≠ 0) (c : K),
    Identifies (hyperplane n c) ↔ 3 ≤ supportCount (Q.readout () ⟨I,K⟩ n)

set_option linter.checkUnivs false in
private abbrev pointsArena : Arena where
  signature := pointsSignature.{u,v}
  Law Q := ∀ {I : Type u} {K : Type v} [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (S : Set (I → K)) (_ : S.Nonempty),
    Identifies (Q.readout () ⟨I,K⟩ S) ↔
      affineSpan K S = ⊤ ∨ ∃ (n : I → K) (c : K), 3 ≤ supportCount n ∧
        (affineSpan K S : Set (I → K)) = hyperplane n c

private theorem normal_bad : ¬ normalArena.{u,v}.Law normalRejected.{u,v} := by
  intro h
  classical
  let j : Three.{u} := Classical.choice inferInstance
  let n : Three.{u} → Scalar.{v} := Pi.single j 1
  have hn : n ≠ 0 := by
    intro hh
    have he := congrFun hh j
    simp [n] at he
  have hsmall : ¬ 3 ≤ supportCount n := by
    have hs : (Finset.univ.filter (fun i => n i ≠ 0)) = {j} := by
      ext i
      by_cases hi : i = j
      · simp [n, hi]
      · simp [n, hi, Pi.single_eq_of_ne]
    simp [supportCount, hs]
  have hrejected : normalRejected.readout () ⟨Three.{u}, Scalar.{v}⟩ n =
      fun _ => 1 := by
    funext i
    change n j = 1
    simp [n]
  have hbig : 3 ≤ supportCount (normalRejected.readout () ⟨Three.{u}, Scalar.{v}⟩ n) := by
    simp [hrejected, supportCount, Fintype.card_ulift]
  have hclaim := (h n hn 0).mpr hbig
  exact hsmall ((hyperplane_identifies_iff n hn 0).mp hclaim)

private theorem points_bad : ¬ pointsArena.{u,v}.Law pointsRejected.{u,v} := by
  intro h
  let S : Set (Index.{u} → Scalar.{v}) := Set.univ
  have bad := (h S Set.univ_nonempty).mpr (Or.inl (by simp [S]))
  change Identifies (∅ : Set (Index.{u} → Scalar.{v})) at bad
  let P : Coefficients Index.{u} Scalar.{v} := (1, 0)
  let Q : Coefficients Index.{u} Scalar.{v} := (1, fun _ => 1)
  have hP : Admissible P := by simp [P, Admissible, isDiag_one]
  have hQ : Admissible Q := by simp [Q, Admissible, isDiag_one]
  have hPQ := bad P Q hP hQ (by simp)
  exact zero_ne_one (congrFun (congrArg Prod.snd hPQ) ⟨()⟩)

private theorem normal_depends :
    ObservationalDependence normalSignature.{u,v} normalActual.{u,v} := by
  intro _
  refine ⟨⟨Index.{u}, Scalar.{v}⟩, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  exact zero_ne_one (congrFun h ⟨()⟩)

private theorem points_depends :
    ObservationalDependence pointsSignature.{u,v} pointsActual.{u,v} := by
  intro _
  exact ⟨⟨Index.{u}, Scalar.{v}⟩, ∅, Set.univ, Set.empty_ne_univ⟩

def normalSource.{U,V} : Registration normalArena.{U,V} (type_of% @hyperplane_identifies_iff.{U,V}) where
  actual := normalActual
  bridge := Iff.rfl
  variation := ⟨@hyperplane_identifies_iff.{U,V}, normalRejected, normal_bad⟩
  sensitivity := sensitivity normalArena.Law normalActual normalRejected normal_bad
  dependence := normal_depends

def pointsSource.{U,V} : Registration pointsArena.{U,V} (type_of% @affineSpan_identifies_iff.{U,V}) where
  actual := pointsActual
  bridge := Iff.rfl
  variation := ⟨@affineSpan_identifies_iff.{U,V}, pointsRejected, points_bad⟩
  sensitivity := sensitivity pointsArena.Law pointsActual pointsRejected points_bad
  dependence := points_depends

def normalAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@hyperplane_identifies_iff.{U,V}) (Realization normalSignature.{U,V}) Unit Unit where
  unitName := .str ``hyperplane_identifies_iff "audit"
  realizationName := ``normalSource
  realizationSource := none
  generated := false
  arena := .source ⟨normalArena.{U,V}⟩
  objectArena := .source ⟨normalArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source normalArena.{U,V} ⟨normalSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalSignature.{U,V} (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pointsAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@affineSpan_identifies_iff.{U,V}) (Realization pointsSignature.{U,V}) Unit Unit where
  unitName := .str ``affineSpan_identifies_iff "audit"
  realizationName := ``pointsSource
  realizationSource := none
  generated := false
  arena := .source ⟨pointsArena.{U,V}⟩
  objectArena := .source ⟨pointsArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source pointsArena.{U,V} ⟨pointsSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pointsSignature.{U,V} (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms normalAudit
#print axioms pointsAudit

end

end Reg.D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
