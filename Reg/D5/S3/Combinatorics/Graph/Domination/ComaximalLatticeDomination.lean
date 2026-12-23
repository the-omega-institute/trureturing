import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination
import Reg.Support.DependentFamily

open D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Classical

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination

universe u
noncomputable section

private abbrev Parameters : Type (u + 1) :=
  Σ L : Type u, Σ lat : Lattice L, letI := lat; BoundedOrder L

private abbrev pack (L : Type u) [Lattice L] [BoundedOrder L] : Parameters.{u} :=
  ⟨L, inferInstance, inferInstance⟩

private abbrev GraphAt (p : Parameters.{u}) : Type u :=
  letI := p.2.1
  letI := p.2.2
  SimpleGraph (Vertex p.1)

private abbrev signature : Signature where
  Params := Parameters.{u}
  State := GraphAt
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {L : Type u} [Lattice L] [BoundedOrder L] [Finite L],
    let gamma := R.readout () (pack L) (graph L)
    radical L = Set.Iic (coatomMeet L) ∧
    (∀ c : L, IsCoatom c → Nonempty (Vertex L) → c ≠ ⊤ ∧ c ∉ radical L) ∧
    (IsEmpty (Vertex L) → gamma = 0) ∧
    (∀ S : Finset (Vertex L), IsSeed L S →
      (graph L).IsNDominatingSet (cost L S) (S ∪ downset L (S.inf Subtype.val))) ∧
    (Nonempty (Vertex L) →
      gamma = sInf {n | ∃ S, IsSeed L S ∧ n = cost L S} ∧
      ∃ S, IsSeed L S ∧
        (graph L).IsNDominatingSet gamma (S ∪ downset L (S.inf Subtype.val)))

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => G.dominationNumber) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hempty : IsEmpty (Vertex PUnit.{u + 1}) :=
    ⟨fun v => v.property.1 (Subsingleton.elim _ _)⟩
  have hf := (h (L := PUnit.{u + 1})).2.2.1 hempty
  change (1 : ℕ) = 0 at hf
  omega

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      have heq : (j : Unit) = (i : Unit) := @Subsingleton.elim Unit inferInstance j i
      exact (h heq).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

/-- The input graph can vary at fixed lattice even though the law uses its join graph. -/
private theorem dependence_at {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {x y : Vertex L} (hxy : x ≠ y) :
    (⊤ : SimpleGraph (Vertex L)).dominationNumber ≠
      (⊥ : SimpleGraph (Vertex L)).dominationNumber := by
  let _ : Fintype (Vertex L) := Fintype.ofFinite {x : L // x ≠ ⊤ ∧ x ∉ radical L}
  have ht : (⊤ : SimpleGraph (Vertex L)).IsDominating (↑({x} : Finset (Vertex L))) := by
    intro z
    by_cases hz : z = x
    · exact Or.inl (Finset.mem_singleton.mpr hz)
    · exact Or.inr ⟨x, Finset.mem_singleton_self _, hz⟩
  have ht' := (⊤ : SimpleGraph (Vertex L)).dominationNumber_le_of_isDominating _ ht
  have ht'' : (⊤ : SimpleGraph (Vertex L)).dominationNumber ≤ 1 := by simpa using ht'
  obtain ⟨D, ⟨hD, hcard⟩⟩ :=
    (⊥ : SimpleGraph (Vertex L)).exists_isNDominatingSet_dominationNumber
  have hxyD : ({x, y} : Finset (Vertex L)) ⊆ D := by
    intro w hw
    rcases hD w with h | ⟨v, _, h⟩
    · exact h
    · exact False.elim h
  have hb' := Finset.card_le_card hxyD
  have hb : 2 ≤ (⊥ : SimpleGraph (Vertex L)).dominationNumber := by
    rw [← hcard]
    simpa [hxy] using hb'
  omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let L := ULift.{u} (Bool × Bool)
  let _ : DecidableRel ((· ≤ ·) : L → L → Prop) := fun x y => by
    change Decidable (x.down.1 ≤ y.down.1 ∧ x.down.2 ≤ y.down.2)
    infer_instance
  let _ : DecidableRel ((· < ·) : L → L → Prop) := fun x y =>
    decidable_of_iff _ lt_iff_le_not_ge.symm
  let a : L := ⟨(true, false)⟩
  let b : L := ⟨(false, true)⟩
  have ha : IsCoatom a := by
    unfold IsCoatom
    decide
  have hb : IsCoatom b := by
    unfold IsCoatom
    decide
  have hv (c d : L) (hc : IsCoatom c) (hd : IsCoatom d) (h : ¬c ≤ d) :
      c ≠ ⊤ ∧ c ∉ radical L := by
    refine ⟨hc.1, ?_⟩
    rw [(result (L := L)).1, Set.mem_Iic, coatomMeet]
    intro hc'
    exact h ((Finset.le_inf_iff.mp hc') d
      (Finset.mem_filter.mpr ⟨@Finset.mem_univ L (Fintype.ofFinite L) _, hd⟩))
  let x : Vertex L := ⟨a, hv a b ha hb (by decide)⟩
  let y : Vertex L := ⟨b, hv b a hb ha (by decide)⟩
  exact ⟨pack L, ⊤, ⊥, dependence_at (x := x) (y := y) (fun h => by
    have hab : a ≠ b := by decide
    exact hab (congrArg Subtype.val h))⟩

private def source : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination.result.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.dominationNumber) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end
end Reg.D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination
