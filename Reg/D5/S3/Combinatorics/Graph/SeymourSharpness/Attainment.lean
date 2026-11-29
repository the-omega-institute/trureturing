import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment

/-! # Endpoint-goodness observation for the complete attainment theorem -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
open Omega.Combinatorics.Graph.SeymourSharpness

abbrev Inputs := (N : ℕ) × (Fin N → Fin N → Prop)

abbrev signature : DependentFamily.Signature where
  Params := Inputs
  State := fun P => Fin P.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def goodReadout (P : Inputs) (x : Fin P.1) : Bool := by
  classical
  exact decide (Good P.2 x)

noncomputable def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ P x => goodReadout P x) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law := fun r => ∀ c n : ℕ, 0 < c →
    ∃ N : ℕ, 0 < N ∧ ∃ (R : Fin N → Fin N → Prop) (v : Fin N),
      (∀ ⦃x y⦄, R x y → ¬ R y x) ∧
      (∀ S : Set (Fin N), S.Nonempty →
        ∃ x : S, Good (fun a b : S => R a.1 b.1) x) ∧
      (∀ x, ¬ Good R x → secondDegree R x + c = outDegree R x) ∧
      outDegree R v = c * n ∧
      (∃ w, r.readout () ⟨N, R⟩ w = true ∧ Walk R n v w) ∧
      (∀ w, Good R w → ∀ k, Walk R k v w → n ≤ k)

abbrev sourceScope := type_of% (@exists_attainment)

theorem source_bridge : sourceScope ↔ arena.Law actual := by
  classical
  constructor
  · intro h c n hc
    obtain ⟨N, hN, R, v, ha, hh, hd, hv, ⟨w, hg, hw⟩, hl⟩ := h c n hc
    refine ⟨N, hN, R, v, ha, hh, hd, hv, ⟨w, ?_, hw⟩, hl⟩
    change decide (Good R w) = true
    exact decide_eq_true hg
  · intro h c n hc
    obtain ⟨N, hN, R, v, ha, hh, hd, hv, ⟨w, hg, hw⟩, hl⟩ := h c n hc
    refine ⟨N, hN, R, v, ha, hh, hd, hv, ⟨w, ?_, hw⟩, hl⟩
    change decide (Good R w) = true at hg
    exact of_decide_eq_true hg

theorem actual_positive : arena.Law actual := source_bridge.mp exists_attainment

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => false) (fun a => nomatch a)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨N, hN, R, v, ha, hh, hd, hv, ⟨w, hg, hw⟩, hl⟩ := h 1 0 (by omega)
  cases hg

abbrev edgeGraph : Inputs := ⟨2, fun x y => x = 0 ∧ y = 1⟩

private theorem sink_good : Good edgeGraph.2 1 := by
  haveI : IsEmpty {y : Fin 2 // edgeGraph.2 1 y} :=
    ⟨fun y => by have := y.2.1; simp at this⟩
  change Nat.card {y : Fin 2 // edgeGraph.2 1 y} ≤ _
  rw [Nat.card_of_isEmpty]
  exact Nat.zero_le _

private theorem source_bad : ¬ Good edgeGraph.2 0 := by
  haveI : IsEmpty {z : Fin 2 // ExactSecond edgeGraph.2 0 z} := by
    refine ⟨fun z => ?_⟩
    obtain ⟨_, _, y, hxy, hyz⟩ := z.2
    have he := hxy.2.symm.trans hyz.1
    simp at he
  have hs : secondDegree edgeGraph.2 0 = 0 := Nat.card_of_isEmpty
  have hp : 1 ≤ outDegree edgeGraph.2 0 := by
    have h := Nat.card_le_card_of_injective
      (fun _ : Unit => (⟨1, rfl, rfl⟩ : {y : Fin 2 // edgeGraph.2 0 y}))
      (by intro a b _; exact Subsingleton.elim a b)
    simpa only [Nat.card_unique, outDegree] using h
  unfold Good
  rw [hs]
  omega

noncomputable def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    classical
    intro i
    cases i
    refine ⟨edgeGraph, 1, 0, ?_⟩
    have hg : actual.readout () edgeGraph 1 = true := by
      change decide (Good edgeGraph.2 1) = true
      exact decide_eq_true sink_good
    have hb : actual.readout () edgeGraph 0 = false := by
      change decide (Good edgeGraph.2 0) = false
      exact decide_eq_false source_bad
    rw [hg, hb]
    exact Bool.noConfusion

noncomputable def registration :
    Contract.Registration (@exists_attainment) (DependentFamily.Realization signature)
      (type_of% (@Good.{0})) Unit where
  unitName := `D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment.exists_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ P x => goodReadout P x) (fun a => nomatch a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some (@Good.{0})
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
