import D5.S3.Combinatorics.SetFamily.UniformPartition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamily.UniformPartition

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.SetFamily.UniformPartition

universe u

abbrev sourceScope := type_of% (@all_uniform_partitions_of_two_three.{u})

structure SourceParams where
  carrier : Type u
  dec : DecidableEq carrier
  ground : Finset carrier
  count : ℕ

abbrev signature : DependentFamily.Signature where
  Params := SourceParams.{u}
  State p := Finset p.carrier → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ p H =>
      @HasUniformPartition p.carrier p.dec H p.ground p.count (p.ground.card / p.count))
    (fun e => nomatch e)

def rejected : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => False) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law R := ∀ (p : SourceParams.{u}) (H : Finset p.carrier → Prop),
    letI := p.dec
    (∀ ⦃a b⦄, a ⊆ b → H b → H a) →
    0 < p.ground.card →
    HasUniformPartition H p.ground 2 (p.ground.card / 2) →
    HasUniformPartition H p.ground 3 (p.ground.card / 3) →
    2 ≤ p.count → p.count ∣ p.ground.card → R.readout () p H

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p H
    exact @h p.carrier p.dec H p.ground p.count
  · intro h α dec H s k
    exact h ⟨α, dec, s, k⟩ H

private theorem all_admissible {α : Type u} [DecidableEq α] (s : Finset α)
    {k t : ℕ} (ht : 0 < t) (hc : s.card = k * t) :
    HasUniformPartition (fun _ => True) s k t := by
  classical
  have h : k * t + 0 * (t + 1) = s.card := by simpa using hc.symm
  let P : Finpartition s := ⊥
  refine ⟨P.equitabilise h, by simpa using P.card_parts_equitabilise h ht.ne', ?_⟩
  intro p hp
  refine ⟨trivial, ?_⟩
  rcases Finpartition.card_eq_of_mem_parts_equitabilise hp with hs | hs
  · exact hs
  have hz := Finset.card_eq_zero.mp (P.card_filter_equitabilise_big h)
  exact False.elim (Finset.notMem_empty p (hz ▸ Finset.mem_filter.mpr ⟨hp, hs⟩))

private def exampleParams : SourceParams.{u} :=
  ⟨ULift.{u} (Fin 6), inferInstance, Finset.univ, 2⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  classical
  intro h
  let p := exampleParams.{u}
  have hsize : p.ground.card = 6 := by simp [p, exampleParams]
  have h₂ : @HasUniformPartition _ p.dec (fun _ => True) p.ground 2 (p.ground.card / 2) := by
    rw [hsize]
    exact @all_admissible _ p.dec p.ground 2 3 (by decide) hsize
  have h₃ : @HasUniformPartition _ p.dec (fun _ => True) p.ground 3 (p.ground.card / 3) := by
    rw [hsize]
    exact @all_admissible _ p.dec p.ground 3 2 (by decide) hsize
  exact h p (fun _ => True) (fun _ _ _ _ => trivial) (by omega) h₂ h₃
    (by decide) (by show 2 ∣ p.ground.card; rw [hsize]; decide)

def familyEvidence : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@all_uniform_partitions_of_two_three.{u}), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      change (j : Unit) ≠ (i : Unit) at hji
      exact False.elim (hji (Subsingleton.elim (α := Unit) _ _))
    · intro i
      exact nomatch i
  dependence := by
    intro i
    let p := exampleParams.{u}
    let _ : DecidableEq p.carrier := p.dec
    refine ⟨p, fun _ => True, fun _ => False, ?_⟩
    intro he
    have hsize : p.ground.card = 6 := by simp [p, exampleParams]
    have htrue : actual.{u}.readout i p (fun _ => True) := by
      change @HasUniformPartition _ p.dec (fun _ => True) p.ground 2 (p.ground.card / 2)
      rw [hsize]
      exact @all_admissible _ p.dec p.ground 2 3 (by decide) hsize
    have hfalse := Eq.mp he htrue
    change @HasUniformPartition _ p.dec (fun _ => False) p.ground 2 (p.ground.card / 2) at hfalse
    obtain ⟨P, hPcard, hP⟩ := hfalse
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < P.parts.card by omega)
    exact (hP a ha).1

/-- The observed state is the hereditary family, with carrier, decision, ground and count fixed. -/
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@all_uniform_partitions_of_two_three.{u})
      (DependentFamily.Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.UniformPartition.all_uniform_partitions_of_two_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.UniformPartition.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature.{u}
    (fun _ p H =>
      @HasUniformPartition p.carrier p.dec H p.ground p.count (p.ground.card / p.count))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.UniformPartition
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Combinatorics.SetFamily.UniformPartition
