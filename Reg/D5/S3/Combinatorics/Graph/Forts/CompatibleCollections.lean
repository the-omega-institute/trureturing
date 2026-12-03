import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
import Reg.Support.DependentFamily

/-! # Source-bound readouts for the fort counts and graph-family order bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
open _root_.D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

noncomputable section

universe u w

abbrev GraphParameters := Σ V : Type u, Fintype V

abbrev fortSignature : Signature where
  Params := GraphParameters.{u}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Finset p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def fortActual : Realization fortSignature.{u} :=
  realize fortSignature (fun _ p G => @emptyOrForts _ p.2 G) (fun e => nomatch e)

def fortRejected : Realization fortSignature.{u} :=
  realize fortSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem fort_dependence : ObservationalDependence fortSignature.{u} fortActual := by
  classical
  intro _
  let V := ULift.{u} (Fin 2)
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg ULift.down h
    change (0 : Fin 2) = 1 at h'
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  refine ⟨⟨V, inferInstance⟩, ⊥, ⊤, ?_⟩
  change emptyOrForts (⊥ : SimpleGraph V) ≠ emptyOrForts (⊤ : SimpleGraph V)
  have hleft : {a} ∈ emptyOrForts (⊥ : SimpleGraph V) := by
    simp [emptyOrForts, forts, IsFort, finiteNeighbors]
  have hright : {a} ∉ emptyOrForts (⊤ : SimpleGraph V) := by
    simp only [emptyOrForts, Finset.mem_insert, forts, Finset.mem_filter, Finset.mem_univ,
      true_and, IsFort]
    rintro (he | ⟨_, h⟩)
    · exact Finset.singleton_ne_empty _ he
    · have hb : b ∉ ({a} : Finset V) := by simpa using hab.symm
      apply h b hb
      apply Finset.card_eq_one.mpr
      refine ⟨a, ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro rfl
        exact ⟨by simp [finiteNeighbors, SimpleGraph.top_adj, hab.symm], rfl⟩
  exact fun he => hright (he ▸ hleft)

private theorem fort_sensitivity
    (L : Realization fortSignature.{u} → Prop) (hbad : ¬ L fortRejected) :
    Sensitivity ⟨fortSignature.{u}, L⟩ fortActual :=
  ⟨fun i => ⟨fortRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, hbad⟩,
    fun e => nomatch e⟩

abbrev exponentialArena : Arena where
  signature := fortSignature.{u}
  Law R := ∀ {V : Type u} [fv : Fintype V] (G : SimpleGraph V),
    2 ^ Fintype.card V ≤ (R.readout () ⟨V, fv⟩ G).card ^ 7

private theorem exponential_rejected : ¬ exponentialArena.{u}.Law fortRejected := by
  intro h
  have h' := h (⊥ : SimpleGraph (ULift.{u} (Fin 0)))
  change 2 ^ Fintype.card (ULift.{u} (Fin 0)) ≤ (0 : ℕ) ^ 7 at h'
  simp at h'

def exponentialEvidence : Registration exponentialArena.{u} (type_of% (@two_pow_card_le.{u})) where
  actual := fortActual
  bridge := Iff.rfl
  variation := ⟨@two_pow_card_le.{u}, fortRejected, exponential_rejected⟩
  sensitivity := fort_sensitivity exponentialArena.Law exponential_rejected
  dependence := fort_dependence

abbrev componentArena : Arena where
  signature := fortSignature.{u}
  Law R := ∀ {V : Type u} [fv : Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c],
    (R.readout () ⟨V, fv⟩ G).card = ∏ c : G.ConnectedComponent, (emptyOrForts c.toSimpleGraph).card

private theorem component_rejected : ¬ componentArena.{u}.Law fortRejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 0)
  let G : SimpleGraph V := ⊥
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite c
  have h' := h G
  have : IsEmpty G.ConnectedComponent := ⟨fun c =>
    c.ind (fun v => Fin.elim0 v.down)⟩
  change 0 = ∏ c : G.ConnectedComponent, (emptyOrForts c.toSimpleGraph).card at h'
  simp at h'

def componentEvidence : Registration componentArena.{u} (type_of% (@card_emptyOrForts_eq_prod.{u})) where
  actual := fortActual
  bridge := Iff.rfl
  variation := ⟨@card_emptyOrForts_eq_prod.{u}, fortRejected, component_rejected⟩
  sensitivity := fort_sensitivity componentArena.Law component_rejected
  dependence := fort_dependence

set_option linter.checkUnivs false in
abbrev FamilyParameters := Σ ι : Type w, Σ W : ι → Type u, ∀ i, Fintype (W i)

abbrev familySignature : Signature where
  Params := FamilyParameters.{u,w}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def orderActual : Realization familySignature.{u,w} :=
  realize familySignature (fun _ p i => @Fintype.card (p.2.1 i) (p.2.2 i)) (fun e => nomatch e)

def orderRejected : Realization familySignature.{u,w} :=
  realize familySignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev orderArena : Arena where
  signature := familySignature.{u,w}
  Law R := ∀ {ι : Type w} (W : ι → Type u) [fV : ∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)),
    (∃ C d : ℕ, ∀ i, compatibleCount (G i) ≤ C * (Fintype.card (W i) + 1) ^ d) ↔
      ∃ N : ℕ, ∀ i, R.readout () ⟨ι, W, fV⟩ i ≤ N

private theorem order_rejected : ¬ orderArena.{u,w}.Law orderRejected := by
  intro h
  let W (i : ULift.{w} ℕ) := ULift.{u} (Fin i.down)
  let _ (i : ULift.{w} ℕ) : Fintype (W i) := inferInstanceAs (Fintype (ULift (Fin i.down)))
  let G (i : ULift.{w} ℕ) : SimpleGraph (W i) := ⊥
  have hp := (h W G).2 ⟨0, fun _ => Nat.le_refl _⟩
  obtain ⟨N, hN⟩ := (result W G).mp hp
  have hbound := hN ⟨N + 1⟩
  have hcard : Fintype.card (W ⟨N + 1⟩) = N + 1 := by simp [W]
  omega

private theorem order_dependence : ObservationalDependence familySignature.{u,w} orderActual := by
  intro _
  let W (i : ULift.{w} Bool) := ULift.{u} (Fin (if i.down then 1 else 0))
  let ft (i : ULift.{w} Bool) : Fintype (W i) := inferInstanceAs (Fintype (ULift (Fin _)))
  refine ⟨⟨ULift.{w} Bool, W, ft⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change @Fintype.card _ (ft ⟨false⟩) ≠ @Fintype.card _ (ft ⟨true⟩)
  simp [W]

def orderEvidence : Registration orderArena.{u,w} (type_of% (@result.{u,w})) where
  actual := orderActual
  bridge := Iff.rfl
  variation := ⟨@result.{u,w}, orderRejected, order_rejected⟩
  sensitivity := ⟨fun i => ⟨orderRejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, order_rejected⟩, fun e => nomatch e⟩
  dependence := order_dependence

def exponentialRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_pow_card_le.{u}) (Realization fortSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.two_pow_card_le.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.exponentialEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exponentialArena.{u}⟩
  objectArena := .source ⟨exponentialArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exponentialArena.{u} ⟨exponentialEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fortSignature
    (fun _ p G => @emptyOrForts _ p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def componentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_emptyOrForts_eq_prod.{u}) (Realization fortSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.card_emptyOrForts_eq_prod.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.componentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨componentArena.{u}⟩
  objectArena := .source ⟨componentArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source componentArena.{u} ⟨componentEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fortSignature
    (fun _ p G => @emptyOrForts _ p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def orderRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u,w}) (Realization familySignature.{u,w}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections.orderEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena.{u,w}⟩
  objectArena := .source ⟨orderArena.{u,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena.{u,w} ⟨orderEvidence.{u,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize familySignature
    (fun _ p i => @Fintype.card (p.2.1 i) (p.2.2 i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
