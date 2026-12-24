/- GID: D5/S3/Combinatorics/Graph/Graphon/DeletionConnectivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/DeletionConnectivity
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A bounded vertex deletion yields a connected side of a cut with small boundary. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A bounded vertex deletion yields a connected side of a cut with small boundary. -/

section

/-! Deterministic connectivity in an increasing finite graph process. -/

namespace SimpleGraph

variable {V : Type*}

/-- Vertices outside `A` with a neighbor in `A`. -/
def externalNeighborSet (H : SimpleGraph V) (A : Set V) : Set V :=
  {v | v ∉ A ∧ ∃ u ∈ A, H.Adj u v}

/-- Vertices of degree at most `r`. The counting arguments use a finite vertex type. -/
def lowDegreeVertices (H : SimpleGraph V) (r : ℕ) : Set V :=
  {v | (H.neighborSet v).ncard ≤ r}

variable {H J : SimpleGraph V} {r : ℕ}

/-- If every vertex off an earlier component is isolated, each such vertex attaches to
that component as soon as it has a neighbor and no new edge joins two earlier isolates. -/
theorem connected_of_le_of_component_and_isolates
    (hLE : H ≤ J) (C : H.ConnectedComponent)
    (hIsolated : ∀ u ∉ C.supp, H.IsIsolated u)
    (hNew : ∀ ⦃u v⦄, H.IsIsolated u → H.IsIsolated v → J.Adj u v → H.Adj u v)
    (hNeighbor : ∀ u ∉ C.supp, ∃ v, J.Adj u v) :
    J.Connected := by
  obtain ⟨root, hroot⟩ := C.nonempty_supp
  refine (connected_iff_exists_forall_reachable J).mpr ⟨root, fun u => ?_⟩
  by_cases hu : u ∈ C.supp
  · exact Reachable.mono hLE (C.reachable_of_mem_supp hroot hu)
  · obtain ⟨v, huv⟩ := hNeighbor u hu
    have hv : v ∈ C.supp := by
      by_contra hv
      exact hIsolated u hu v (hNew (hIsolated u hu) (hIsolated v hv) huv)
    exact (Reachable.mono hLE (C.reachable_of_mem_supp hroot hv)).trans huv.symm.reachable

private theorem neighborSet_subset_of_isolated_after_deletion {T : Set V} {u : (Tᶜ : Set V)}
    (hu : (H.induce Tᶜ).IsIsolated u) : H.neighborSet u ⊆ T := by
  intro v hv
  by_contra hvT
  exact hu ⟨v, hvT⟩ hv

section Finite

variable [Finite V]

private theorem component_card_gt_half_of_adj {T : Set V} (hT : T.ncard ≤ r)
    (hSmall : ∀ A : Set V, 2 ≤ A.ncard → A.ncard ≤ Nat.card V / 2 →
      (H.induce A).Connected → ¬ (H.externalNeighborSet A).ncard ≤ r)
    {C : (H.induce Tᶜ).ConnectedComponent} {u v : (Tᶜ : Set V)}
    (hu : u ∈ C.supp) (huv : (H.induce Tᶜ).Adj u v) :
    Nat.card V / 2 < C.supp.ncard := by
  let A : Set V := Subtype.val '' C.supp
  have hCard : A.ncard = C.supp.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hTwo : 1 < C.supp.ncard :=
    (Set.one_lt_ncard (s := C.supp)).mpr
      ⟨u, hu, v, C.mem_supp_of_adj_mem_supp hu huv, huv.ne⟩
  let f : C.toSimpleGraph →g H.induce A :=
    { toFun := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
      map_rel' := fun h => h }
  have hConnected : (H.induce A).Connected := C.connected_toSimpleGraph.map f (by
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩)
  have hBoundary : H.externalNeighborSet A ⊆ T := by
    rintro y ⟨hy, _, ⟨x, hx, rfl⟩, hxy⟩
    by_contra hyT
    let z : (Tᶜ : Set V) := ⟨y, hyT⟩
    exact hy ⟨z, C.mem_supp_of_adj_mem_supp hx (show (H.induce Tᶜ).Adj x z from hxy), rfl⟩
  by_contra! hHalf
  exact hSmall A (by omega) (by omega) hConnected ((Set.ncard_le_ncard hBoundary).trans hT)

/-- Every permitted deletion from the earlier graph leaves a component with more than half
of the original vertices. Every surviving vertex outside that component is isolated. -/
theorem exists_large_component_and_isolates_after_deletion {T : Set V} (hT : T.ncard ≤ r)
    (hSmall : ∀ A : Set V, 2 ≤ A.ncard → A.ncard ≤ Nat.card V / 2 →
      (H.induce A).Connected → ¬ (H.externalNeighborSet A).ncard ≤ r)
    (hLow : (H.lowDegreeVertices r).ncard < Nat.card V - r) :
    ∃ C : (H.induce Tᶜ).ConnectedComponent,
      Nat.card V / 2 < C.supp.ncard ∧ ∀ u ∉ C.supp, (H.induce Tᶜ).IsIsolated u := by
  have hSurvivors : Nat.card V - r ≤ Tᶜ.ncard := by
    rw [Set.ncard_compl]
    omega
  have hExists : ∃ u : (Tᶜ : Set V), u.val ∉ H.lowDegreeVertices r := by
    by_contra! hAll
    have hSubset : Tᶜ ⊆ H.lowDegreeVertices r := fun u hu => hAll ⟨u, hu⟩
    have hBound := Set.ncard_le_ncard hSubset
    omega
  obtain ⟨u, hu⟩ := hExists
  have hNotIsolated : ¬ (H.induce Tᶜ).IsIsolated u := by
    intro hIso
    exact hu ((Set.ncard_le_ncard (neighborSet_subset_of_isolated_after_deletion hIso)).trans hT)
  obtain ⟨v, huv⟩ := exists_adj_iff_not_isIsolated.mpr hNotIsolated
  let C := (H.induce Tᶜ).connectedComponentMk u
  have hLarge : Nat.card V / 2 < C.supp.ncard :=
    component_card_gt_half_of_adj hT hSmall rfl huv
  refine ⟨C, hLarge, fun x hx y hxy => ?_⟩
  let D := (H.induce Tᶜ).connectedComponentMk x
  have hDistinct : C ≠ D := fun h => hx h.symm
  have hOtherLarge : Nat.card V / 2 < D.supp.ncard :=
    component_card_gt_half_of_adj hT hSmall rfl hxy
  have hDisjoint : Disjoint C.supp D.supp :=
    pairwise_disjoint_supp_connectedComponent _ hDistinct
  have hSum := Set.ncard_le_card (C.supp ∪ D.supp)
  rw [Set.ncard_union_eq hDisjoint] at hSum
  have hBound : Nat.card (Tᶜ : Set V) ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

/-- The deterministic deletion bridge for two graphs in an increasing edge process. -/
theorem connected_after_deleting_of_le
    (hLE : H ≤ J)
    (hSmall : ∀ A : Set V, 2 ≤ A.ncard → A.ncard ≤ Nat.card V / 2 →
      (H.induce A).Connected → ¬ (H.externalNeighborSet A).ncard ≤ r)
    (hLow : (H.lowDegreeVertices r).ncard < Nat.card V - r)
    (hNew : ∀ ⦃u v⦄, u ∈ H.lowDegreeVertices r → v ∈ H.lowDegreeVertices r →
      J.Adj u v → H.Adj u v)
    (hMin : ∀ v, r + 1 ≤ (J.neighborSet v).ncard) :
    ∀ T : Set V, T.ncard ≤ r → (J.induce Tᶜ).Connected := by
  intro T hT
  obtain ⟨C, _, hIsolated⟩ := exists_large_component_and_isolates_after_deletion hT hSmall hLow
  refine connected_of_le_of_component_and_isolates (fun _ _ h => hLE h) C hIsolated ?_ ?_
  · intro u v hu hv huv
    have hLowOfIsolated (w : (Tᶜ : Set V)) (hw : (H.induce Tᶜ).IsIsolated w) :
        w.val ∈ H.lowDegreeVertices r :=
      (Set.ncard_le_ncard (neighborSet_subset_of_isolated_after_deletion hw)).trans hT
    exact hNew (hLowOfIsolated u hu) (hLowOfIsolated v hv) huv
  · intro u _
    apply exists_adj_iff_not_isIsolated.mpr
    intro hu
    have hDegree :=
      (Set.ncard_le_ncard (neighborSet_subset_of_isolated_after_deletion hu)).trans hT
    have hMinDegree := hMin u.val
    omega

/-- Deletion-connectivity forces the degree bound when every permitted deletion
leaves at least two vertices. -/
theorem degree_ge_succ_of_connected_after_deleting
    (hOrder : r + 1 < Nat.card V)
    (hConnected : ∀ T : Set V, T.ncard ≤ r → (J.induce Tᶜ).Connected) (v : V) :
    r + 1 ≤ (J.neighborSet v).ncard := by
  by_contra! hDegree
  let T := J.neighborSet v
  have hT : T.ncard ≤ r := by change (J.neighborSet v).ncard ≤ r; omega
  let u : (Tᶜ : Set V) := ⟨v, fun h => h.ne rfl⟩
  have hSurvivors : 1 < Tᶜ.ncard := by
    rw [Set.ncard_compl]
    omega
  have : Nontrivial (Tᶜ : Set V) :=
    (Set.one_lt_ncard_iff_nontrivial.mp hSurvivors).coe_sort
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨z, huz⟩ := ((hConnected T hT).preconnected u w).nonempty_neighborSet_left hw.symm
  exact z.property huz

end Finite

-- At order r + 1, all allowed deletions of a complete graph leave a connected graph.
example (r : ℕ) :
    (∀ T : Set (Fin (r + 1)), T.ncard ≤ r →
      ((⊤ : SimpleGraph (Fin (r + 1))).induce Tᶜ).Connected) ∧
    (⊤ : SimpleGraph (Fin (r + 1))).minDegree = r := by
  constructor
  · intro T hT
    have hCard : 0 < Tᶜ.ncard := by
      rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    rw [induce_top, connected_top_iff]
    exact ((Set.ncard_pos (s := Tᶜ)).mp hCard).coe_sort
  · rw [minDegree_top, Fintype.card_fin]
    omega

end SimpleGraph

end
