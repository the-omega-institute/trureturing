import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift

/-! Both observations return the full ordered pair count as the selection varies. -/

namespace Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.ConceptDynamics.CIRPT
open Reg.Support.UniverseSingleReadout Finset
set_option autoImplicit false
noncomputable section
universe u w v t a

private abbrev Bit := ULift.{u} (Multiplicative (ZMod 2))

namespace Cosets

abbrev Inputs :=
  Σ G : Type u, Σ gg : Group G, Σ I : Type w, Σ _ : Fintype G, I → @Subgroup G gg

abbrev sig := signature Inputs.{u,w} (fun p => Finset p.2.2.1) (fun _ => ℕ)

def actual : Realization sig.{u,w} :=
  realize sig (fun _ p S => by
    classical
    letI := p.2.1
    letI := p.2.2.2.1
    exact Fintype.card p.1 * (Fintype.card (jointSubgroup p.2.2.2.2 S) - 1))
    (fun e => nomatch e)

def rejected : Realization sig.{u,w} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

open scoped Classical in
abbrev lawArena : DependentFamily.Arena where
  signature := sig.{u,w}
  Law R := ∀ {G : Type u} [gg : Group G] {I : Type w} [fg : Fintype G] [Fintype I]
    (K : I → Subgroup G) (S : Finset I),
    let C := cosetCatalog K
    C.escapeNumerator S = R.readout () ⟨G, gg, I, fg, K⟩ S ∧
    C.escapeRate S = ((Fintype.card (jointSubgroup K S) - 1 : ℕ) : ℚ) /
      ((Fintype.card G - 1 : ℕ) : ℚ) ∧
    (C.escapeNumerator S = 0 ↔ jointSubgroup K S = ⊥) ∧
    (∀ i : I, C.uniqueCaptureCount i = Fintype.card G *
      (Fintype.card (jointSubgroup K (C.without i)) -
        Fintype.card (jointSubgroup K C.fullIndexSet))) ∧
    (CatalogIrredundant C ↔ ∀ i : I, ¬ jointSubgroup K (C.without i) ≤ K i) ∧
    (∀ B : PrimitiveBundle.{u, v} G,
      ((C.escapePairs S).filter fun z => B.agrees z.1 z.2).card = 0 ↔
        ∀ g k : G, k ∈ jointSubgroup K S → B.agrees g (g * k) → k = 1) ∧
    ∀ L : Subgroup G, (∀ i ∈ S, L ≤ K i) →
      Fintype.card G * (Fintype.card L - 1) ≤ C.escapeNumerator S ∧
      (C.escapeNumerator S = Fintype.card G * (Fintype.card L - 1) ↔
        jointSubgroup K S = L)

private theorem counts :
    let K := fun _ : ULift.{w} Unit => (⊥ : Subgroup Bit.{u})
    let p : Inputs := ⟨_, inferInstance, _, inferInstance, K⟩
    actual.readout () p ∅ = 2 ∧ actual.readout () p univ = 0 := by
  classical
  let K := fun _ : ULift.{w} Unit => (⊥ : Subgroup Bit.{u})
  have lo : jointSubgroup K univ = ⊥ := by
    ext x
    simp [jointSubgroup, K]
  have hi : jointSubgroup K ∅ = ⊤ := by simp [jointSubgroup]
  have n : Fintype.card Bit.{u} = 2 := by simp [Bit, ZMod.card]
  change Fintype.card Bit.{u} * (Fintype.card (jointSubgroup K ∅) - 1) = 2 ∧
    Fintype.card Bit.{u} * (Fintype.card (jointSubgroup K univ) - 1) = 0
  rw [← Nat.card_eq_fintype_card (α := ↥(jointSubgroup K ∅)),
    ← Nat.card_eq_fintype_card (α := ↥(jointSubgroup K univ)), hi, lo, Subgroup.card_top,
    Subgroup.card_bot, Nat.card_eq_fintype_card, n]
  decide

private theorem rejected_law : ¬ lawArena.{u,w,v}.Law rejected := by
  intro h
  let K := fun _ : ULift.{w} Unit => (⊥ : Subgroup Bit.{u})
  have e := (group_hom_kernel_escape.{u,w,v} K ∅).1.symm.trans (h K ∅).1
  exact absurd (counts.{u,w}.1.symm.trans e) (by decide)

private theorem dependence : ObservationalDependence sig.{u,w} actual := by
  intro i
  cases i
  let K := fun _ : ULift.{w} Unit => (⊥ : Subgroup Bit.{u})
  refine ⟨⟨_, inferInstance, _, inferInstance, K⟩, ∅, univ, fun h => ?_⟩
  exact absurd (counts.{u,w}.1.symm.trans (h.trans counts.{u,w}.2)) (by decide)

def family : Registration lawArena.{u,w,v}
    (type_of% @group_hom_kernel_escape.{u,w,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@group_hom_kernel_escape.{u,w,v}, rejected, rejected_law⟩
  sensitivity := sensitivity lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@group_hom_kernel_escape.{u,w,v}) (Realization sig.{u,w}) Unit Unit where
  unitName := `Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape.Cosets.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape.Cosets.family
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena.{u,w,v}⟩
  objectArena := .source ⟨lawArena.{u,w,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena.{u,w,v} ⟨family.{u,w,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Cosets

namespace Logical

abbrev Inputs :=
  Σ G : Type u, Σ _ : Fintype G, Σ J : Type t, Σ _ : Type a, Fintype J

abbrev sig := signature Inputs.{u,t,a} (fun p => Finset p.2.2.1) (fun _ => ℕ)

def actual : Realization sig.{u,t,a} :=
  realize sig (fun _ p T =>
    @Fintype.card p.1 p.2.1 *
      (Nat.card p.2.2.2.1 ^ (@Fintype.card p.2.2.1 p.2.2.2.2 - T.card) - 1))
    (fun e => nomatch e)

def rejected : Realization sig.{u,t,a} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

abbrev lawArena : DependentFamily.Arena where
  signature := sig.{u,t,a}
  Law R := ∀ {G : Type u} [Group G] {I : Type w} [fg : Fintype G] [Fintype I]
    {J : Type t} {A : Type a} [MulOneClass A] [fj : Fintype J]
    (K : I → Subgroup G) (f : J → G →* A)
    (_ : Function.Bijective (fun x : jointSubgroup K univ => fun j => f j x))
    (T : Finset J),
    let C := cosetCatalog (combined K f)
    let S := (univ : Finset I).disjSum T
    let d := Nat.card A
    let r := Fintype.card J
    C.escapeNumerator S = R.readout () ⟨G, fg, J, A, fj⟩ T ∧
    C.escapeRate S = ((d ^ (r - T.card) - 1 : ℕ) : ℚ) / ((Fintype.card G - 1 : ℕ) : ℚ) ∧
    (C.escapeNumerator S = 0 ↔ T = univ ∨ d = 1) ∧
    (0 < C.escapeNumerator S ↔ T ≠ univ ∧ 1 < d) ∧
    C.escapeNumerator C.fullIndexSet = 0 ∧
    (∀ j : J, C.uniqueCaptureCount (.inr j) = Fintype.card G * (d - 1)) ∧
    (CatalogIrredundant C ↔ CatalogIrredundant (cosetCatalog K) ∧ (r = 0 ∨ 1 < d))

private theorem rejected_law : ¬ lawArena.{u,w,t,a}.Law rejected := by
  intro h
  let K := fun _ : ULift.{w} Unit => (⊥ : Subgroup Bit.{u})
  let f := fun _ : ULift.{t} Empty => (1 : Bit.{u} →* Bit.{a})
  have hf : Function.Bijective (fun x : jointSubgroup K univ => fun j => f j x) := by
    have unique (x : jointSubgroup K univ) : x.val = 1 := by
      apply Subgroup.mem_bot.mp
      have hx := x.property
      simp only [jointSubgroup, Subgroup.mem_iInf] at hx
      exact hx ⟨()⟩ (mem_univ _)
    exact ⟨fun x y _ => Subtype.ext ((unique x).trans (unique y).symm),
      fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  have e := (logical_subspace_completion K f hf univ).1.symm.trans (h K f hf univ).1
  change Fintype.card Bit.{u} * (Nat.card Bit.{a} ^
    (Fintype.card (ULift.{t} Empty) - (univ : Finset (ULift.{t} Empty)).card) - 1) = 1 at e
  simp at e

private theorem dependence : ObservationalDependence sig.{u,t,a} actual := by
  intro i
  cases i
  refine ⟨⟨Bit.{u}, inferInstance, ULift.{t} Unit, Bit.{a}, inferInstance⟩, ∅, univ, ?_⟩
  change Fintype.card Bit.{u} * (Nat.card Bit.{a} ^
    (Fintype.card (ULift.{t} Unit) - (∅ : Finset (ULift.{t} Unit)).card) - 1) ≠
    Fintype.card Bit.{u} * (Nat.card Bit.{a} ^
    (Fintype.card (ULift.{t} Unit) - (univ : Finset (ULift.{t} Unit)).card) - 1)
  simp [Bit, Nat.card_eq_fintype_card, ZMod.card]

def family : Registration lawArena.{u,w,t,a}
    (type_of% @logical_subspace_completion.{u,w,t,a}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@logical_subspace_completion.{u,w,t,a}, rejected, rejected_law⟩
  sensitivity := sensitivity lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@logical_subspace_completion.{u,w,t,a}) (Realization sig.{u,t,a}) Unit Unit where
  unitName := `Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape.Logical.unit
  realizationName := `Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape.Logical.family
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena.{u,w,t,a}⟩
  objectArena := .source ⟨lawArena.{u,w,t,a}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena.{u,w,t,a} ⟨family.{u,w,t,a}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Logical

end
end Reg.D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
