/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Minimizes the four-vertex path homomorphism count among trees of fixed order. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFour
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph

universe u

private abbrev IndependentSets {V : Type u} (G : SimpleGraph V) :=
  {s : Set V // G.IsIndepSet s}

private noncomputable def independentCount {V : Type u} (G : SimpleGraph V) : ℕ :=
  Nat.card (IndependentSets G)

private def restrictIndependent {V : Type u} (G : SimpleGraph V) (A : Set V) :
    {s : IndependentSets G // s.val ⊆ A} ≃ IndependentSets (G.induce A) where
  toFun s := ⟨Subtype.val ⁻¹' s.val.val, fun _ hx _ hy hxy =>
    s.val.property hx hy (fun h => hxy (Subtype.ext h))⟩
  invFun s := ⟨⟨Subtype.val '' s.val, by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact s.property hx hy (fun h => hxy (congrArg Subtype.val h))⟩, by
    rintro _ ⟨x, _, rfl⟩
    exact x.property⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, s.property hx⟩, hx, rfl⟩⟩
  right_inv s := by
    apply Subtype.ext
    exact Set.preimage_image_eq _ Subtype.val_injective

private abbrev deleteOne {V : Type u} (v : V) : Set V := {x | x ≠ v}

private abbrev deleteTwo {V : Type u} (v w : V) : Set V := {x | x ≠ v ∧ x ≠ w}

private abbrev outsideClosedNeighborhood {V : Type u} (G : SimpleGraph V) (v : V) :
    Set V := {x | x ≠ v ∧ ¬ G.Adj v x}

private def independentWithout {V : Type u} (G : SimpleGraph V) (v : V) :
    {s : IndependentSets G // v ∉ s.val} ≃ IndependentSets (G.induce (deleteOne v)) :=
  (Equiv.subtypeEquivRight fun s => by
    change v ∉ s.val ↔ ∀ ⦃x⦄, x ∈ s.val → x ≠ v
    exact ⟨fun h x hx he => h (he ▸ hx), fun h hv => h hv rfl⟩).trans
    (restrictIndependent G (deleteOne v))

private def independentWith {V : Type u} (G : SimpleGraph V) (v : V) :
    {s : IndependentSets G // v ∈ s.val} ≃
      IndependentSets (G.induce (outsideClosedNeighborhood G v)) :=
  (show {s : IndependentSets G // v ∈ s.val} ≃
      {s : IndependentSets G // s.val ⊆ outsideClosedNeighborhood G v} from
    { toFun := fun s => ⟨⟨s.val.val \ {v}, fun _ hx _ hy hxy =>
          s.val.property hx.1 hy.1 hxy⟩,
        fun _ hx => ⟨hx.2, s.val.property s.property hx.1 (Ne.symm hx.2)⟩⟩
      invFun := fun s => ⟨⟨insert v s.val.val, by
        intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (s.property hy).2
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact fun ha => (s.property hx).2 ha.symm
          · exact s.val.property hx hy hxy⟩, Set.mem_insert _ _⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        change insert v (s.val.val \ {v}) = s.val.val
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem s.property]
      right_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hv : v ∉ s.val.val := fun hv => (s.property hv).1 rfl
        by_cases h : x = v <;> simp_all
    }).trans (restrictIndependent G (outsideClosedNeighborhood G v))

private theorem independentCount_recurrence {V : Type u} [Finite V]
    (G : SimpleGraph V) (v : V) :
    independentCount G = independentCount (G.induce (deleteOne v)) +
      independentCount (G.induce (outsideClosedNeighborhood G v)) := by
  classical
  let e := (Equiv.sumCompl (fun s : IndependentSets G => v ∈ s.val)).symm.trans
    (Equiv.sumCongr (independentWith G v) (independentWithout G v))
  rw [independentCount, Nat.card_congr e, Nat.card_sum]
  exact Nat.add_comm _ _

private theorem independentCount_isolate {V : Type u} [Finite V] {G : SimpleGraph V}
    {v : V} (hv : ∀ x, ¬G.Adj v x) :
    independentCount G = 2 * independentCount (G.induce (deleteOne v)) := by
  have h : outsideClosedNeighborhood G v = deleteOne v := by ext x; simp [hv]
  rw [independentCount_recurrence G v, h, two_mul]

private theorem independentCount_leaf {V : Type u} [Finite V] {G : SimpleGraph V}
    {v w : V} (hw : G.Adj v w) (hv : ∀ x, G.Adj v x → x = w) :
    independentCount G = independentCount (G.induce (deleteOne v)) +
      independentCount (G.induce (deleteTwo v w)) := by
  have h : outsideClosedNeighborhood G v = deleteTwo v w := by
    ext x
    have hx : G.Adj v x ↔ x = w := ⟨hv x, fun he => he.symm ▸ hw⟩
    change (x ≠ v ∧ ¬G.Adj v x) ↔ (x ≠ v ∧ x ≠ w)
    rw [hx]
  rw [independentCount_recurrence G v, h]

end D5.S3.Combinatorics.Graph.HoffmanLondon
