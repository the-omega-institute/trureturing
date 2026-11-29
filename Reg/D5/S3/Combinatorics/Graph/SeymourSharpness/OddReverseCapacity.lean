import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity

/-! # The whole odd reverse capacity obstruction and its second-degree readout -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.Graph.SeymourSharpness
open Omega.Combinatorics.Graph.SeymourSharpness

universe u

structure Inputs where
  V : Type u
  R : V → V → Prop
  h : ℕ

def signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State := fun P => P.V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ P x => secondDegree P.R x) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law := fun r => ∀ P : Inputs.{u}, ∀ [Finite P.V],
    (∀ ⦃x y⦄, P.R x y → ¬ P.R y x) → 1 ≤ P.h →
    (∀ x, outDegree P.R x = 2 * P.h + 1) →
    (∀ x, outDegree (Function.swap P.R) x = 2 * P.h + 1) →
    ∀ v, secondDegree (Function.swap P.R) v = P.h + 1 →
      ∃ s, P.R s v ∧ 2 * P.h + 1 < r.readout () P s

abbrev sourceScope := type_of% (@odd_reverse_capacity.{u})

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h P hfinite ha hh hout hin v hv
    exact @h P.V hfinite P.R ha P.h hh hout hin v hv
  · intro h V hfinite R ha k hk hout hin v hv
    exact h ⟨V,R,k⟩ ha hk hout hin v hv

theorem actual_positive : arena.{u}.Law actual.{u} :=
  source_bridge.mp (@odd_reverse_capacity.{u})

def rejected : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def block (x : Fin 10) : ℕ :=
  if x.val < 3 then 0 else if x.val < 5 then 1 else if x.val < 8 then 2 else 3

private def modelR (x y : Fin 10) : Prop :=
  block y = (block x + 1) % 4 ∨
  (block x = block y ∧ (block x = 0 ∨ block x = 2) ∧
    y.val % 5 = (x.val % 5 + 1) % 3)

private instance : DecidableRel modelR := fun x y => by unfold modelR; infer_instance
private instance : DecidableRel (Function.swap modelR) :=
  fun x y => inferInstanceAs (Decidable (modelR y x))
private instance : DecidableRel (ExactSecond modelR) :=
  fun x z => by unfold ExactSecond; infer_instance
private instance : DecidableRel (ExactSecond (Function.swap modelR)) :=
  fun x z => by unfold ExactSecond; infer_instance

private theorem model_asymm : ∀ x y, modelR x y → ¬ modelR y x := by decide
private theorem model_out : ∀ x, outDegree modelR x = 3 := by
  simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
private theorem model_in : ∀ x, outDegree (Function.swap modelR) x = 3 := by
  simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
private theorem model_endpoint : secondDegree (Function.swap modelR) 3 = 2 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
private theorem model_values : secondDegree modelR 0 = 4 ∧ secondDegree modelR 3 = 2 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private theorem lift_out {W : Type*} (R : W → W → Prop) (x : ULift.{u} W) :
    outDegree (fun a b : ULift.{u} W => R a.down b.down) x = outDegree R x.down := by
  unfold outDegree
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨y.1.down,y.2⟩
    invFun := fun y => ⟨ULift.up y.1,y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem lift_second {W : Type*} (R : W → W → Prop) (x : ULift.{u} W) :
    secondDegree (fun a b : ULift.{u} W => R a.down b.down) x =
      secondDegree R x.down := by
  have he (z : ULift.{u} W) :
      ExactSecond (fun a b : ULift.{u} W => R a.down b.down) x z ↔
      ExactSecond R x.down z.down := by
    constructor
    · rintro ⟨hne,hna,y,hxy,hyz⟩
      exact ⟨fun h => hne (ULift.ext h),hna,y.down,hxy,hyz⟩
    · rintro ⟨hne,hna,y,hxy,hyz⟩
      exact ⟨fun h => hne (congrArg ULift.down h),hna,ULift.up y,hxy,hyz⟩
  unfold secondDegree
  apply Nat.card_congr
  exact {
    toFun := fun z => ⟨z.1.down,(he z.1).mp z.2⟩
    invFun := fun z => ⟨ULift.up z.1,(he (ULift.up z.1)).mpr z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def model : Inputs.{u} :=
  ⟨ULift.{u} (Fin 10),fun a b => modelR a.down b.down,1⟩

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  letI : Finite model.{u}.V := inferInstanceAs (Finite (ULift.{u} (Fin 10)))
  have ha : ∀ ⦃x y⦄, model.{u}.R x y → ¬ model.R y x :=
    fun _ _ hxy => model_asymm _ _ hxy
  have hout : ∀ x, outDegree model.{u}.R x = 2 * model.h + 1 := by
    intro x
    exact (lift_out modelR x).trans (model_out x.down)
  have hin : ∀ x, outDegree (Function.swap model.{u}.R) x = 2 * model.h + 1 := by
    intro x
    exact (lift_out (Function.swap modelR) x).trans (model_in x.down)
  have hv : secondDegree (Function.swap model.{u}.R) (ULift.up 3) = model.h + 1 :=
    (lift_second (Function.swap modelR) (ULift.up 3)).trans model_endpoint
  obtain ⟨s,hs,hlt⟩ := h model ha (by decide) hout hin (ULift.up 3) hv
  exact (Nat.not_lt_zero 3 hlt)

noncomputable def familyRegistration : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive,rejected,rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected,?_,rfl,rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨model,ULift.up 0,ULift.up 3,?_⟩
    change secondDegree model.R (ULift.up 0) ≠ secondDegree model.R (ULift.up 3)
    rw [lift_second, lift_second, model_values.1, model_values.2]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@odd_reverse_capacity.{u}) (DependentFamily.Realization signature.{u})
      (type_of% (@secondDegree.{u})) Unit where
  unitName := `D5.S3.Combinatorics.Graph.SeymourSharpness.odd_reverse_capacity.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature.{u}
    (fun _ P x => secondDegree P.R x) (fun a => nomatch a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some (@secondDegree.{u})
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity
    definition := none
    coordinates := #[0,2,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "arg","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity
