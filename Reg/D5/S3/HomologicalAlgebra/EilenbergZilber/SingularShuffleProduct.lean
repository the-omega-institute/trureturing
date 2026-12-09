import D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial MonoidalCategory

namespace Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
open _root_.Reg.Support

noncomputable section

private abbrev Coeff := ModuleCat.of (ZMod 2) (ZMod 2)

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, X _⦋0⦌

private abbrev State (p : Parameters) := p.2.1 _⦋0⦌
private abbrev Output (p : Parameters) := SimpChain p.2.2.1 0

private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

private def actual : Realization signature :=
  realize signature (fun _ p y =>
    p.2.2.1.ιChainComplex (p.2.2.2.1.app (Opposite.op ⦋0⦌) (p.2.2.2.2, y)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (x : X _⦋0⦌) (y : Y _⦋0⦌),
    shuffleProduct F 0 0 (X.ιChainComplex x) (Y.ιChainComplex y) =
      R.readout () ⟨X, Y, Z, F, x⟩ y

private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool

private def pickRight : twoPoints ⊗ twoPoints ⟶ twoPoints where
  app _ := ↾fun x => x.2

private abbrev twoPointParameters : Parameters :=
  ⟨twoPoints, twoPoints, twoPoints, pickRight, false⟩

private def detectsTrue : (twoPoints.chainComplex Coeff).X 0 ⟶ Coeff :=
  Sigma.desc (fun x : twoPoints _⦋0⦌ =>
    cond (show Bool from x) (𝟙 Coeff) 0)

private theorem detectsTrue_on_vertex (x : Bool) :
    twoPoints.ιChainComplex (n := 0) x ≫ detectsTrue =
      cond (show Bool from x) (𝟙 Coeff) 0 :=
  Sigma.ι_comp_desc _ _

private theorem id_ne_zero : (𝟙 Coeff) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Coeff ⟶ Coeff => f.hom 1) h
  exact one_ne_zero h1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hx := h pickRight false true
  rw [shuffle_product_vertex] at hx
  change twoPoints.ιChainComplex (n := 0) true = 0 at hx
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) hx
  apply id_ne_zero
  rw [zero_comp, detectsTrue_on_vertex] at hcomp
  exact hcomp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨twoPointParameters, true, false, ?_⟩
  change twoPoints.ιChainComplex (n := 0) true ≠ twoPoints.ιChainComplex (n := 0) false
  intro h
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) h
  apply id_ne_zero
  rw [detectsTrue_on_vertex, detectsTrue_on_vertex] at hcomp
  exact hcomp

def vertexSource : Registration arena (type_of% @shuffle_product_vertex) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_vertex, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def vertexAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_vertex) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_vertex.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.vertexSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨vertexSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y =>
    p.2.2.1.ιChainComplex (p.2.2.2.1.app (Opposite.op ⦋0⦌) (p.2.2.2.2, y)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
