import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of permutations of type B, group orders and the inversion of the abelian group. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions

universe u v

namespace TypeBRegularDihedral

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type u, Σ s : ℕ, A × (Fin (s + 1) → ZMod 2))
    (fun p => Equiv.Perm (p.1 × (Fin (p.2.1 + 1) → ZMod 2)))
    (fun p => p.1 × (Fin (p.2.1 + 1) → ZMod 2))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, q⟩ σ => σ q) (fun e => nomatch e)

/-- Every permutation is replaced by the identity. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (A : Type u) [AddCommGroup A] (s : ℕ),
    (∀ p q : A × (Fin (s + 1) → ZMod 2),
      ∃! σ : Equiv.Perm (A × (Fin (s + 1) → ZMod 2)),
        σ ∈ typeB A s ∧ R.readout () ⟨A, s, p⟩ σ = q) ∧
    ∃ e : A × (Fin (s + 1) → ZMod 2) ≃ Dih A × Multiplicative (Fin s → ZMod 2),
      ∀ σ, σ ∈ typeB A s ↔ ∃ g, ∀ p, e (σ p) = g * e p

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨σ, ⟨-, h⟩, -⟩ := (law PUnit.{u + 1} 0).1 (PUnit.unit, 0) (PUnit.unit, 1)
  have h1 : ((PUnit.unit, 0) : PUnit.{u + 1} × (Fin 1 → ZMod 2)) = (PUnit.unit, 1) := h
  exact absurd (congrFun (congrArg Prod.snd h1) 0) (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, 0, (PUnit.unit, 0)⟩,
    (1 : Equiv.Perm (PUnit.{u + 1} × (Fin 1 → ZMod 2))),
    (Equiv.swap (PUnit.unit, 0) (PUnit.unit, 1) : Equiv.Perm (PUnit.{u + 1} × (Fin 1 → ZMod 2))),
    fun h => ?_⟩
  have h1 : ((PUnit.unit, 0) : PUnit.{u + 1} × (Fin 1 → ZMod 2)) = (PUnit.unit, 1) :=
    h.trans (Equiv.swap_apply_left _ _)
  exact absurd (congrFun (congrArg Prod.snd h1) 0) (by decide)

noncomputable def source : Registration arena.{u} (type_of% @typeB_regular_dihedral.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeB_regular_dihedral.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeB_regular_dihedral.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``typeB_regular_dihedral "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, q⟩ σ => σ q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "body", "arg", "fn",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeBRegularDihedral

namespace CardTypeATypeB

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type u, AddCommGroup A)
    (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨A, _⟩ s => Nat.card (typeB A s)) (fun e => nomatch e)

/-- Every group order is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (A : Type u) [cA : AddCommGroup A],
    (∀ s, R.readout () ⟨A, cA⟩ s = 2 ^ (s + 1) * Nat.card A) ∧
    (∀ r, (∀ a : A, -a = a) → Nat.card (typeA A r) = 2 ^ r * Nat.card A) ∧
    ∀ r, (∃ a : A, -a ≠ a) → Nat.card (typeA A r) = 2 * (2 ^ r * Nat.card A)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h : 0 = 2 ^ (0 + 1) * Nat.card PUnit.{u + 1} := (law PUnit.{u + 1}).1 0
  rw [Nat.card_unique] at h
  exact absurd h (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance⟩, (0 : ℕ), (1 : ℕ), ?_⟩
  change Nat.card (typeB PUnit.{u + 1} 0) ≠ Nat.card (typeB PUnit.{u + 1} 1)
  rw [(card_typeA_typeB PUnit.{u + 1}).1, (card_typeA_typeB PUnit.{u + 1}).1, Nat.card_unique]
  decide

noncomputable def source : Registration arena.{u} (type_of% @card_typeA_typeB.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_typeA_typeB.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_typeA_typeB.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``card_typeA_typeB "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨A, _⟩ s => Nat.card (typeB A s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CardTypeATypeB

namespace PermIsoTypeATypeBIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type u, AddCommGroup A)
    (fun p => p.1) (fun p => p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _⟩ a => -a) (fun e => nomatch e)

/-- The inversion of the abelian group is replaced by the identity. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ a => a) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [cA : AddCommGroup A] {A' : Type v} [AddCommGroup A'] (r s : ℕ),
    PermIso (typeA A r) (typeB A' s) ↔
      (∀ a : A, R.readout () ⟨A, cA⟩ a = a) ∧
        Nonempty (A × (Fin r → ZMod 2) ≃+ A' × (Fin (s + 1) → ZMod 2))

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (permIso_typeA_typeB_iff (A := ULift.{u} (ZMod 3)) (A' := ULift.{v} (ZMod 3)) 1 0).1
    ((law 1 0).2 ⟨fun _ => rfl, ⟨AddEquiv.prodCongr
      (AddEquiv.ulift.trans AddEquiv.ulift.symm) (AddEquiv.refl _)⟩⟩)
  exact absurd (congrArg ULift.down (h.1 ⟨1⟩)) (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} (ZMod 3), inferInstance⟩, (⟨0⟩ : ULift.{u} (ZMod 3)),
    (⟨1⟩ : ULift.{u} (ZMod 3)), fun h => ?_⟩
  exact absurd (congrArg ULift.down h) (by decide : -(0 : ZMod 3) ≠ -1)

noncomputable def source :
    Registration arena.{u, v} (type_of% @permIso_typeA_typeB_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@permIso_typeA_typeB_iff.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@permIso_typeA_typeB_iff.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``permIso_typeA_typeB_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _⟩ a => -a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "fn",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PermIsoTypeATypeBIff

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
