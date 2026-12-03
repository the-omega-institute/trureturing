import D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative
import Mathlib.Order.ULift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Audit the effect of changing the observed Cayley product in the naturality square. -/

namespace Reg.D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative

open CayPrim.Cut CayPrim.Exact
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

noncomputable section

set_option linter.checkUnivs false in
abbrev Relabeling :=
  Σ U : Type u, Σ V : Type v, Σ oU : LinearOrder U, Σ oV : LinearOrder V, @OrderIso U V
    oU.toLE oV.toLE

abbrev signature : Signature where
  Params := Relabeling.{u,v}
  State q := CayProduct q.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ q := CayProduct q.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ q x =>
    @transportProduct q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e)

private def exchangeFactors {U : Type u} (x : CayProduct U) : CayProduct U :=
  let p := (!x.2.1 ·)
  ⟨(x.1.2, x.1.1), p,
    ⟨fun i => x.2.2.2.1 ⟨i.1, Bool.eq_false_of_not_eq_true' i.2⟩, by
      intro j
      obtain ⟨i, hi⟩ := x.2.2.2.2 j
      exact ⟨⟨i.1, by simp [p, i.2]⟩, hi⟩⟩,
    ⟨fun i => x.2.2.1.1 ⟨i.1, Bool.eq_true_of_not_eq_false' i.2⟩, by
      intro j
      obtain ⟨i, hi⟩ := x.2.2.1.2 j
      exact ⟨⟨i.1, by simp [p, i.2]⟩, hi⟩⟩⟩

def rejected : Realization signature.{u,v} :=
  realize signature (fun _ q x => exchangeFactors
    (@transportProduct q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {U : Type u} {V : Type v} [oU : LinearOrder U] [oV : LinearOrder V]
    [Finite U] [Finite V] (e : U ≃o V) (w : Prim U),
    primEquivCayProduct V (transportPrim e w) =
      R.readout () ⟨U, V, oU, oV, e⟩ (primEquivCayProduct U w)

private abbrev Point := ULift.{u, 0} (Fin 1)

private def singletonLeft : CayProduct Point.{u} :=
  ⟨(1, 0), fun _ => true,
    ⟨fun _ => 0, fun j => ⟨⟨⟨0⟩, rfl⟩, Subsingleton.elim (0 : Fin 1) j⟩⟩,
    ⟨fun i => Bool.noConfusion i.2, fun j => Fin.elim0 j⟩⟩

private def relabelPoint : Point.{u} ≃o Point.{v} where
  toEquiv := (Equiv.ulift : Point.{u} ≃ Fin 1).trans Equiv.ulift.symm
  map_rel_iff' := Iff.rfl

private theorem rejectedLaw : ¬ arena.{u,v}.Law rejected := by
  intro h
  let x := singletonLeft.{u}
  let e := relabelPoint.{u,v}
  let w := (primEquivCayProduct Point.{u}).symm x
  have hp := (primEquivCayProduct_natural e w).symm.trans (h e w)
  have hs : (primEquivCayProduct Point.{u}) w = x :=
    (primEquivCayProduct Point.{u}).apply_symm_apply x
  have hn : (primEquivCayProduct Point.{u} w).1.1 =
      (primEquivCayProduct Point.{u} w).1.2 :=
    congrArg (fun y : CayProduct Point.{v} => y.1.1) hp
  rw [hs] at hn
  exact Nat.one_ne_zero hn

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro role
  cases role
  let x := singletonLeft.{u}
  refine ⟨⟨Point.{u}, Point.{v}, inferInstance, inferInstance, relabelPoint.{u,v}⟩,
    x, exchangeFactors x, ?_⟩
  exact fun h => Nat.one_ne_zero (congrArg (fun y : CayProduct Point.{v} => y.1.1) h)

def source : Registration arena.{u,v} (type_of% (@primEquivCayProduct_natural.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@primEquivCayProduct_natural, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejectedLaw⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@primEquivCayProduct_natural.{u,v}) (Realization signature.{u,v}) Unit Unit := {
  unitName := `CayPrim.Exact.primEquivCayProduct_natural.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q x =>
    @transportProduct q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


abbrev familyArena : Arena where
  signature := signature.{u,u}
  Law R := ∃ family : (T : Type u) → [LinearOrder T] → [Finite T] → Prim T ≃ CayProduct T,
    ∀ (S T : Type u) [oS : LinearOrder S] [Finite S] [oT : LinearOrder T] [Finite T]
      (e : S ≃o T) (w : Prim S),
      family T (transportPrim e w) = R.readout () ⟨S, T, oS, oT, e⟩ (family S w)

private theorem rejectedFamilyLaw : ¬ familyArena.{u}.Law rejected := by
  rintro ⟨family, h⟩
  let x := singletonLeft.{u}
  let w := (family Point.{u}).symm x
  have hid : transportPrim (OrderIso.refl Point.{u}) w = w := by
    obtain ⟨k, z⟩ := w
    apply congrArg (Sigma.mk k)
    apply Subtype.ext
    funext i
    cases i <;> rfl
  have hx : family Point.{u} w = x := (family Point.{u}).apply_symm_apply x
  have hp := h Point.{u} Point.{u} (OrderIso.refl _) w
  rw [hid, hx] at hp
  exact Nat.one_ne_zero (congrArg (fun y : CayProduct Point.{u} => y.1.1) hp)

def familySource : Registration familyArena.{u} (type_of% (@exists_natural_primitive_bijection.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_natural_primitive_bijection, rejected, rejectedFamilyLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejectedFamilyLaw⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def existsRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_natural_primitive_bijection.{u}) (Realization signature.{u,u}) Unit Unit := {
  unitName := `CayPrim.Exact.exists_natural_primitive_bijection.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative.familySource
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena.{u}⟩
  objectArena := .source ⟨familyArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source familyArena ⟨familySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q x =>
    @transportProduct q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative
    definition := none
    coordinates := #[1, 2, 7]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative
