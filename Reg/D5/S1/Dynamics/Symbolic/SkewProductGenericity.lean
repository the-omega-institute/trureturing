import D5.S1.Dynamics.Symbolic.SkewProductGenericity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits

/-! Observations of the number of orbits over a letter sequence, inside the residual set and
inside the almost-sure event. -/

namespace Reg.D5.S1.Dynamics.Symbolic.SkewProductGenericity

open _root_.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.D5.S1.Dynamics.Symbolic.SkewProductGenericity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open LeanInformationAudit
open Set MeasureTheory

noncomputable section

universe u v

/-- The trivial skew product over one state and one letter. -/
private def trivialMap : PUnit.{v + 1} → PUnit.{u + 1} → PUnit.{u + 1} := fun _ a => a

private theorem one_le_minRank_trivial : 1 ≤ minRank trivialMap.{u, v} :=
  ((ncard_orbits trivialMap.{u, v} fun _ => PUnit.unit).2.2.2.1).2 ⟨PUnit.unit⟩

/-! ### Density of the minimal orbit count -/

private abbrev denseArena : Arena where
  signature := orbitCountSignature.{u, v}
  Law R := ∀ {A : Type u} {B : Type v} [Finite A] [TopologicalSpace B] [DiscreteTopology B]
    (g : B → A → A),
    IsGδ {b : ℤ → B | (orbits g b).ncard = minRank g} ∧
      Dense {b : ℤ → B | R.readout () ⟨A, B, g⟩ b = minRank g} ∧
      (Nonempty B → (Dense {b : ℤ → B | (orbits g b).ncard = Nat.card A} ↔
        ∃ c, Function.Bijective (g c)))

private theorem denseErased_rejected : ¬ denseArena.{u, v}.Law orbitCountErased := by
  intro h
  have hd := (h trivialMap.{u, v}).2.1
  have he : {b : ℤ → PUnit.{v + 1} |
      orbitCountErased.readout () ⟨PUnit, PUnit, trivialMap⟩ b = minRank trivialMap.{u, v}} =
      ∅ := eq_empty_iff_forall_notMem.2 fun b hb => by
    have h0 : 0 = minRank trivialMap.{u, v} := hb
    have := one_le_minRank_trivial.{u, v}
    omega
  rw [he] at hd
  exact not_nonempty_empty hd.nonempty

def denseSource : Registration denseArena.{u, v}
    (type_of% @isGδ_and_dense_minimal_orbits.{u, v}) where
  actual := orbitCountActual
  bridge := Iff.rfl
  variation := ⟨@isGδ_and_dense_minimal_orbits, orbitCountErased, denseErased_rejected⟩
  sensitivity := sensitivity denseArena.Law orbitCountActual orbitCountErased
    denseErased_rejected
  dependence := orbitCountDependence

def denseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGδ_and_dense_minimal_orbits.{u, v}) (Realization orbitCountSignature.{u, v}) Unit Unit where
  unitName := .str ``isGδ_and_dense_minimal_orbits "audit"
  realizationName := ``denseSource
  realizationSource := none
  generated := false
  arena := .source ⟨denseArena⟩
  objectArena := .source ⟨denseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source denseArena ⟨denseSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitCountSignature (fun _ p b => (orbits p.2.2 b).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SkewProductGenericity
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg",
        "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The almost-sure orbit count -/

private abbrev aeArena : Arena where
  signature := orbitCountSignature.{u, v}
  Law R := ∀ {A : Type u} {B : Type v} [Finite A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (g : B → A → A) (ν : Measure B) [IsProbabilityMeasure ν],
    (∃ u : List B, (range (wordMap g u)).ncard = minRank g ∧ ∀ c ∈ u, ν {c} ≠ 0) →
    ∀ᵐ b ∂Measure.infinitePi (fun _ : ℤ => ν), R.readout () ⟨A, B, g⟩ b = minRank g

private theorem aeErased_rejected : ¬ aeArena.{u, v}.Law orbitCountErased := by
  intro h
  obtain ⟨u, hu⟩ : ∃ u, (range (wordMap trivialMap.{u, v} u)).ncard = minRank trivialMap.{u, v} :=
    Nat.sInf_mem (range_nonempty _)
  have h0 := h trivialMap.{u, v} (Measure.dirac PUnit.unit) ⟨u, hu, fun c _ => by simp⟩
  have h2 : ∀ᵐ _b ∂Measure.infinitePi
      (fun _ : ℤ => Measure.dirac (PUnit.unit : PUnit.{v + 1})), False :=
    h0.mono fun b hb => by
      have h1 : 0 = minRank trivialMap.{u, v} := hb
      have := one_le_minRank_trivial.{u, v}
      omega
  rw [ae_iff] at h2
  simp at h2

def aeSource : Registration aeArena.{u, v} (type_of% @ae_ncard_orbits_eq_minRank.{u, v}) where
  actual := orbitCountActual
  bridge := Iff.rfl
  variation := ⟨@ae_ncard_orbits_eq_minRank, orbitCountErased, aeErased_rejected⟩
  sensitivity := sensitivity aeArena.Law orbitCountActual orbitCountErased aeErased_rejected
  dependence := orbitCountDependence

def aeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ae_ncard_orbits_eq_minRank.{u, v}) (Realization orbitCountSignature.{u, v}) Unit Unit where
  unitName := .str ``ae_ncard_orbits_eq_minRank "audit"
  realizationName := ``aeSource
  realizationSource := none
  generated := false
  arena := .source ⟨aeArena⟩
  objectArena := .source ⟨aeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source aeArena ⟨aeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitCountSignature (fun _ p b => (orbits p.2.2 b).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.SkewProductGenericity
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Dynamics.Symbolic.SkewProductGenericity
