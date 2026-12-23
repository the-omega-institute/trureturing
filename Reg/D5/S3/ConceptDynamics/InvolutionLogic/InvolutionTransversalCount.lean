import D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source audit for the realizing laws of the finite and infinite orbit-transversal counts. -/

namespace Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount

open _root_.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversal
open _root_.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

/-- The Boolean swap, lifted to an arbitrary universe. -/
private def liftedNot : ULift.{u} Bool → ULift.{u} Bool := fun b => ⟨!b.down⟩

private theorem liftedNot_involutive : Function.Involutive liftedNot.{u} := by
  intro b
  cases b
  simp [liftedNot]

private theorem liftedNot_fixedPointFree : ¬∃ b, liftedNot.{u} b = b := by
  rintro ⟨⟨b⟩, fixed⟩
  cases b <;> simp [liftedNot] at fixed

private theorem id_involutive : Function.Involutive (id : ULift.{u} Bool → ULift.{u} Bool) :=
  fun _ => rfl

private theorem card_liftedBool : Nat.card (ULift.{u} Bool) = 2 := by
  simp

private theorem liftedNot_count :
    Nat.card {set : Set (ULift.{u} Bool) // OrbitTransversal liftedNot set} = 2 := by
  rw [nat_card_orbitTransversal_eq liftedNot_involutive, ite_eq_right liftedNot_fixedPointFree,
    card_liftedBool]
  norm_num

private theorem id_count :
    Nat.card {set : Set (ULift.{u} Bool) // OrbitTransversal id set} = 0 := by
  rw [nat_card_orbitTransversal_eq id_involutive, ite_eq_left ⟨⟨true⟩, rfl⟩]

/-! ### Finite carriers -/

abbrev finiteSignature : Signature where
  Params := Type u
  State X := X → X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def finiteActual : Realization finiteSignature.{u} :=
  realize finiteSignature
    (fun _ X involution => Nat.card {set : Set X // OrbitTransversal involution set})
    (fun a => nomatch a)

def finiteZero : Realization finiteSignature.{u} :=
  realize finiteSignature (fun _ _ _ => 0) (fun a => nomatch a)

open scoped Classical in
abbrev finiteArena : Arena where
  signature := finiteSignature.{u}
  Law R := ∀ {X : Type u} [Finite X] {involution : X → X},
    Function.Involutive involution →
      R.readout () X involution =
        if ∃ x, involution x = x then 0 else 2 ^ (Nat.card X / 2)

private theorem finiteZero_fails : ¬finiteArena.{u}.Law finiteZero := by
  intro law
  have atSwap := @law (ULift.{u} Bool) _ liftedNot liftedNot_involutive
  rw [ite_eq_right liftedNot_fixedPointFree, card_liftedBool] at atSwap
  change (0 : ℕ) = 2 ^ (2 / 2) at atSwap
  norm_num at atSwap

private theorem finiteActual_depends :
    ObservationalDependence finiteSignature.{u} finiteActual := by
  intro role
  refine ⟨ULift.{u} Bool, liftedNot, id, ?_⟩
  change Nat.card {set : Set (ULift.{u} Bool) // OrbitTransversal liftedNot set} ≠
    Nat.card {set : Set (ULift.{u} Bool) // OrbitTransversal id set}
  rw [liftedNot_count, id_count]
  norm_num

def finiteFamily :
    Registration finiteArena.{u} (type_of% @nat_card_orbitTransversal_eq.{u}) where
  actual := finiteActual
  bridge := Iff.rfl
  variation := ⟨@nat_card_orbitTransversal_eq, finiteZero, finiteZero_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨finiteZero, ?_, rfl, finiteZero_fails⟩
      intro other unequal
      exact (unequal (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := finiteActual_depends

def finiteRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nat_card_orbitTransversal_eq.{u}) (Realization finiteSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount.finiteUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount.finiteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteArena⟩
  objectArena := .source ⟨finiteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteArena ⟨finiteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize finiteSignature finiteActual.readout finiteActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Infinite carriers -/

abbrev infiniteSignature : Signature where
  Params := Type u
  State X := X → X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Cardinal.{u}
  Anchor := Empty
  finiteAnchor := inferInstance

def infiniteActual : Realization infiniteSignature.{u} :=
  realize infiniteSignature
    (fun _ X involution => Cardinal.mk {set : Set X // OrbitTransversal involution set})
    (fun a => nomatch a)

def infiniteZero : Realization infiniteSignature.{u} :=
  realize infiniteSignature (fun _ _ _ => 0) (fun a => nomatch a)

open scoped Classical in
abbrev infiniteArena : Arena where
  signature := infiniteSignature.{u}
  Law R := ∀ {X : Type u} [Infinite X] {involution : X → X},
    Function.Involutive involution →
      R.readout () X involution =
        if ∃ x, involution x = x then 0 else 2 ^ Cardinal.mk X

/-- Flipping the Boolean (second) coordinate of `ℕ × Bool`, `(n, b) ↦ (n, !b)`, lifted to an
arbitrary universe. -/
private def liftedPairSwap : ULift.{u} (ℕ × Bool) → ULift.{u} (ℕ × Bool) :=
  fun p => ⟨(p.down.1, !p.down.2)⟩

private theorem liftedPairSwap_involutive : Function.Involutive liftedPairSwap.{u} := by
  intro p
  rcases p with ⟨n, b⟩
  simp [liftedPairSwap]

private theorem liftedPairSwap_fixedPointFree : ¬∃ p, liftedPairSwap.{u} p = p := by
  rintro ⟨⟨n, b⟩, fixed⟩
  cases b <;> simp [liftedPairSwap] at fixed

private theorem id_pair_involutive :
    Function.Involutive (id : ULift.{u} (ℕ × Bool) → ULift.{u} (ℕ × Bool)) :=
  fun _ => rfl

private theorem infiniteZero_fails : ¬infiniteArena.{u}.Law infiniteZero := by
  intro law
  have atSwap := @law (ULift.{u} (ℕ × Bool)) _ liftedPairSwap liftedPairSwap_involutive
  rw [ite_eq_right liftedPairSwap_fixedPointFree] at atSwap
  change (0 : Cardinal.{u}) = 2 ^ Cardinal.mk (ULift.{u} (ℕ × Bool)) at atSwap
  exact (Cardinal.power_ne_zero _ two_ne_zero) atSwap.symm

private theorem infiniteActual_depends :
    ObservationalDependence infiniteSignature.{u} infiniteActual := by
  intro role
  refine ⟨ULift.{u} (ℕ × Bool), liftedPairSwap, id, ?_⟩
  change Cardinal.mk {set : Set (ULift.{u} (ℕ × Bool)) // OrbitTransversal liftedPairSwap set} ≠
    Cardinal.mk {set : Set (ULift.{u} (ℕ × Bool)) // OrbitTransversal id set}
  rw [mk_orbitTransversal_eq_of_infinite liftedPairSwap_involutive,
    mk_orbitTransversal_eq_of_infinite id_pair_involutive,
    ite_eq_right liftedPairSwap_fixedPointFree, ite_eq_left ⟨⟨(0, true)⟩, rfl⟩]
  exact Cardinal.power_ne_zero _ two_ne_zero

def infiniteFamily :
    Registration infiniteArena.{u} (type_of% @mk_orbitTransversal_eq_of_infinite.{u}) where
  actual := infiniteActual
  bridge := Iff.rfl
  variation := ⟨@mk_orbitTransversal_eq_of_infinite, infiniteZero, infiniteZero_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨infiniteZero, ?_, rfl, infiniteZero_fails⟩
      intro other unequal
      exact (unequal (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := infiniteActual_depends

def infiniteRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mk_orbitTransversal_eq_of_infinite.{u}) (Realization infiniteSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount.infiniteUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount.infiniteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨infiniteArena⟩
  objectArena := .source ⟨infiniteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source infiniteArena ⟨infiniteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize infiniteSignature infiniteActual.readout infiniteActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
