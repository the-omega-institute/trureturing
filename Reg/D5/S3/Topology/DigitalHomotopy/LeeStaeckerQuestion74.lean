import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74
import Reg.Support.DependentFamily

/-! Observe the lattice point removed from the digital image. -/

set_option autoImplicit false

namespace Reg.D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74

open _root_.D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Set (Lattice 2)
  State X := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Lattice 2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => p.val) (fun a => nomatch a)

private def point (k : ℤ) : Lattice 2 :=
  fun j => if j = 0 then k else 0

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => point 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law out := ∀ {u : ℕ} {X : Set (Lattice 2)} [Finite X] (_ : OneReducible u X),
    ∃ p : X,
      let Y := X \ {out.readout () X p}
      ∃ r : adjacent u X →r adjacent u Y,
        let i : adjacent u Y →r adjacent u X :=
          ⟨fun y => ⟨y.val, y.property.1⟩, fun h => h⟩
        HomotopyIn 1 (RelHom.id (adjacent u X)) (i.comp r) ∧
          HomotopyIn 1 (RelHom.id (adjacent u Y)) (r.comp i)

private def segment : Set (Lattice 2) :=
  Set.range (fun k : Fin 3 => point k.val)

private instance : Finite segment :=
  Finite.of_surjective (fun k : Fin 3 => (⟨point k.val, ⟨k, rfl⟩⟩ : segment))
    (by rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩)

private def vertex (k : Fin 3) : segment := ⟨point k.val, ⟨k, rfl⟩⟩

private theorem point_injective : Function.Injective point := by
  intro a b hab
  simpa [point] using congrFun hab 0

private theorem point_adjacent {a b : ℤ} (h : Int.natAbs (a - b) ≤ 1) :
    coordinateAdjacent 1 (point a) (point b) := by
  constructor
  · intro j
    fin_cases j
    · simpa [point] using h
    · simp [point]
  · have hsub : (Finset.univ.filter fun j : Fin 2 => point a j ≠ point b j) ⊆ {0} := by
      intro j hj
      fin_cases j
      · simp
      · exact ((Finset.mem_filter.mp hj).2 rfl).elim
    simpa using Finset.card_le_card hsub

private theorem not_adjacent_ends : ¬ coordinateAdjacent 1 (point 0) (point 2) :=
  fun h => (by decide : ¬ Int.natAbs (0 - 2) ≤ 1) (h.1 0)

private theorem homotopy_one {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {f g : R →r S} (h : OneStep f g) : HomotopyIn 1 f g := by
  let slices : Fin 2 → R →r S := Fin.cases f (fun _ => g)
  refine ⟨slices, rfl, rfl, ?_⟩
  intro i
  rw [Fin.fin_one_eq_zero i]
  exact h

private def middle : Set (Lattice 2) := {point 1}

private def middleVertex : middle := ⟨point 1, rfl⟩

private theorem segment_reducible : OneReducible 1 segment := by
  let toMiddle : adjacent 1 segment →r adjacent 1 middle :=
    ⟨fun _ => middleVertex, fun _ => point_adjacent (by decide)⟩
  let fromMiddle : adjacent 1 middle →r adjacent 1 segment :=
    ⟨fun _ => vertex 1, fun _ => point_adjacent (by decide)⟩
  let : Unique middle := {
    default := middleVertex
    uniq := fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property) }
  have middleCard : Nat.card middle = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have segmentCard : Nat.card segment = 3 := by
    let e : Fin 3 ≃ segment := Equiv.ofBijective vertex ⟨by
      intro a b h
      exact Fin.ext (Int.ofNat_inj.mp (point_injective (congrArg Subtype.val h))),
      by rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_fin]
  refine ⟨2, 1, middle, Finite.of_subsingleton, ?_, toMiddle, fromMiddle, ?_, ?_⟩
  · rw [middleCard, segmentCard]
    decide
  · refine ⟨1, homotopy_one ?_⟩
    rintro ⟨_, k, rfl⟩
    exact point_adjacent (by fin_cases k <;> decide)
  · refine ⟨1, homotopy_one ?_⟩
    intro x
    have hx : x.val = point 1 := x.property
    change coordinateAdjacent 1 x.val (point 1)
    rw [hx]
    exact point_adjacent (by decide)

private theorem endpoint_cases (x : (segment \ {point 1} : Set (Lattice 2))) :
    x.val = point 0 ∨ x.val = point 2 := by
  obtain ⟨k, hk⟩ := x.property.1
  fin_cases k
  · exact Or.inl hk.symm
  · exact (x.property.2 hk.symm).elim
  · exact Or.inr hk.symm

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, r, h, _⟩ := law segment_reducible
  change ∃ slices : Fin 2 → (adjacent 1 segment →r adjacent 1 segment), _ at h
  obtain ⟨slices, hzero, hone, hstep⟩ := h
  have hs := hstep 0
  change OneStep (slices 0) (slices (Fin.last 1)) at hs
  rw [hzero, hone] at hs
  have left : (r (vertex 0)).val = point 0 := by
    rcases endpoint_cases (r (vertex 0)) with h | h
    · exact h
    · have hAdj : coordinateAdjacent 1 (point 0) (r (vertex 0)).val := hs (vertex 0)
      exact (not_adjacent_ends (h ▸ hAdj)).elim
  have right : (r (vertex 2)).val = point 2 := by
    rcases endpoint_cases (r (vertex 2)) with h | h
    · have hAdj : coordinateAdjacent 1 (point 2) (r (vertex 2)).val := hs (vertex 2)
      exact ((by decide : ¬ Int.natAbs (2 - 0) ≤ 1) ((h ▸ hAdj).1 0)).elim
    · exact h
  have hleft : coordinateAdjacent 1 (r (vertex 0)).val (r (vertex 1)).val :=
    r.map_rel (point_adjacent (by decide))
  have hright : coordinateAdjacent 1 (r (vertex 1)).val (r (vertex 2)).val :=
    r.map_rel (point_adjacent (by decide))
  rcases endpoint_cases (r (vertex 1)) with h | h
  · exact not_adjacent_ends (by rwa [h, right] at hright)
  · exact not_adjacent_ends (by rwa [left, h] at hleft)

def evidence : Registration arena (type_of% @question74) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@question74, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim, rfl, rejected_law⟩
    · intro a
      exact nomatch a
  dependence := by
    intro _
    exact ⟨segment, vertex 0, vertex 2, fun h => (by decide : (0 : ℤ) ≠ 2) (point_injective h)⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@question74) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74.question74
  realizationName := `Reg.D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p.val) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "value", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.DigitalHomotopy.LeeStaeckerQuestion74
