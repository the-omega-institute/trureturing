import D5.S3.Arith.CyclotomicFields.RationalNormGenus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Ring.ULift

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicDifferenceProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u
private abbrev Params := Σ F : Type u, AddCommGroup F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := letI := F.2; F.1 →+ F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := letI := F.2; F.1 →+ F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F rot => letI := F.2; rot - AddMonoidHom.id F.1) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ F _ => letI := F.2; 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] (rot : M →+ M) (_hr : ∀ x, rot (rot (rot x))=x)
    (x : M),
    let d := V.readout () ⟨M,inferInstance⟩ rot
    d (d (d x)) = (3:ℤ) • (rot x - rot (rot x))
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} (ZMod 7)
  let rot : F →+ F := {
    toFun := fun x => x+x
    map_zero' := by simp
    map_add' := by intro x y; abel }
  have hr : ∀ x : F, rot (rot (rot x))=x := by
    intro x
    apply ULift.down_injective
    change ((x.down+x.down)+(x.down+x.down))+((x.down+x.down)+(x.down+x.down))=x.down
    exact (by decide : ∀ x : ZMod 7, ((x+x)+(x+x))+((x+x)+(x+x))=x) x.down
  have he := h (M := F) rot hr 1
  change (0:F) = (3:ℤ) • (rot 1 - rot (rot 1)) at he
  have hh := congrArg ULift.down he
  change (0:ZMod 7) = (3:ℤ) • ((1+1)-((1+1)+(1+1))) at hh
  exact (by decide : (0:ZMod 7) ≠ (3:ℤ) • ((1+1)-((1+1)+(1+1)))) hh
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℤ
  refine ⟨⟨F,inferInstance⟩, 0, AddMonoidHom.id F, ?_⟩
  intro h
  have he := congrArg (fun f : F →+ F => f 1) h
  change (0:F) - 1 = 1 - 1 at he
  have hd := congrArg ULift.down he
  change (0:ℤ)-1=1-1 at hd
  norm_num at hd
def family : Registration arena.{u} (type_of% @cubic_difference.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_difference, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_difference.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.cubic_difference.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicDifferenceProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F rot => letI := F.2; rot - AddMonoidHom.id F.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicDifferenceProbe

namespace Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicCoinvariantProbe
open _root_.D5.S3.Arith.CyclotomicFields.RationalNormGenus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u
private abbrev Params := Σ F : Type u, AddCommGroup F
private abbrev sig : Signature where
  Params := Params.{u}
  State F := letI := F.2; F.1 →+ F.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ F := F.1 → F.1
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig.{u} :=
  realize sig (fun _ F rot x => letI := F.2; rot x-x) (fun e => nomatch e)
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ x => x) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig.{u}
  Law V := ∀ {M : Type u} [AddCommGroup M] (rot : M →+ M) (_hr : ∀ x, rot (rot (rot x))=x)
    (k : ℕ) (_hexp : ∀ x : M, ((3:ℤ)^k) • x=0)
    (_hs : Function.Surjective (V.readout () ⟨M,inferInstance⟩ rot)), ∀ x : M, x=0
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := ULift.{u} (ZMod 3)
  have hr : ∀ x : F, (AddMonoidHom.id F) ((AddMonoidHom.id F) ((AddMonoidHom.id F) x))=x := by intro x; rfl
  have hexp : ∀ x : F, ((3:ℤ)^1) • x=0 := by
    intro x
    apply ULift.down_injective
    change ((3:ℤ)^1) • x.down = (0:ZMod 3)
    exact (by decide : ∀ x : ZMod 3, ((3:ℤ)^1) • x=0) x.down
  have hs : Function.Surjective (rejected.readout () ⟨F,inferInstance⟩ (AddMonoidHom.id F)) := by
    intro x
    exact ⟨x,rfl⟩
  have he := h (M := F) (AddMonoidHom.id F) hr 1 hexp hs 1
  exact (by decide : (1:ZMod 3) ≠ 0) (congrArg ULift.down he)
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let F := ULift.{u} ℤ
  refine ⟨⟨F,inferInstance⟩, 0, AddMonoidHom.id F, ?_⟩
  intro h
  have he := congrFun h (1:F)
  change (0:F) - 1 = 1 - 1 at he
  have hd := congrArg ULift.down he
  change (0:ℤ)-1=1-1 at hd
  norm_num at hd
def family : Registration arena.{u} (type_of% @cubic_coinvariant_zero.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_coinvariant_zero, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_coinvariant_zero.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.RationalNormGenus.cubic_coinvariant_zero.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicCoinvariantProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ F rot x => letI := F.2; rot x-x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.RationalNormGenus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","domain","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Arith.CyclotomicFields.RationalNormGenus.CubicCoinvariantProbe

