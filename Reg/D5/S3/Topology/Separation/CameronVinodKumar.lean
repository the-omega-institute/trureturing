import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Separation.CameronVinodKumar

/-! The readout extracts adjacency in the finite extension property of the inseparability graph. -/

set_option autoImplicit false

namespace Reg.D5.S3.Topology.Separation.CameronVinodKumar

open _root_.D5.S3.Topology.Separation.CameronVinodKumar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped SimpleGraph

abbrev signature : Signature where
  Params := Unit
  State _ := TopologicalSpace ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ → ℕ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ t => (inseparabilityGraph t).Adj) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ t : TopologicalSpace ℕ, @T1Space ℕ t ∧ @SecondCountableTopology ℕ t ∧
    inseparabilityGraph t = binaryRado ∧ Nonempty (inseparabilityGraph t ≃g binaryRado) ∧
    (∀ P Q : Finset ℕ, Disjoint P Q → ∃ z : ℕ, z ∉ P ∪ Q ∧
      (∀ a ∈ P, R.readout () () t a z) ∧
      (∀ b ∈ Q, ¬ (inseparabilityGraph t).Adj b z))

abbrev sourceScope := type_of% remark_10_9

private theorem rado_edge : binaryRado.Adj 0 1 :=
  Or.inl ⟨by decide, by decide⟩

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨_, _, _, _, _, extension⟩
  obtain ⟨z, _, positive, _⟩ := extension {0} ∅ (by simp)
  exact positive 0 (by simp)

private theorem discrete_nonedge : ¬ (inseparabilityGraph (⊥ : TopologicalSpace ℕ)).Adj 0 1 := by
  intro hedge
  let : TopologicalSpace ℕ := ⊥
  have h₀ : ({0} : Set ℕ) ∈ nhds 0 := (show IsOpen ({0} : Set ℕ) from trivial).mem_nhds (by simp)
  have h₁ : ({1} : Set ℕ) ∈ nhds 1 := (show IsOpen ({1} : Set ℕ) from trivial).mem_nhds (by simp)
  obtain ⟨x, hx₀, hx₁⟩ := hedge.2 _ h₀ _ h₁
  have e₀ : x = 0 := Set.mem_singleton_iff.mp hx₀
  have e₁ : x = 1 := Set.mem_singleton_iff.mp hx₁
  exact Nat.zero_ne_one (e₀.symm.trans e₁)

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨remark_10_9, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact False.elim (hji (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨t, _, _, ht, _, _⟩ := remark_10_9
    refine ⟨(), t, ⊥, ?_⟩
    change (inseparabilityGraph t).Adj ≠ (inseparabilityGraph (⊥ : TopologicalSpace ℕ)).Adj
    intro h
    exact discrete_nonedge ((congrFun (congrFun h 0) 1).mp (ht.symm ▸ rado_edge))

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      remark_10_9 (Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Separation.CameronVinodKumar.remark_10_9.__information_unit
  realizationName := `Reg.D5.S3.Topology.Separation.CameronVinodKumar.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => (inseparabilityGraph t).Adj) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Separation.CameronVinodKumar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "arg", "arg", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Separation.CameronVinodKumar
