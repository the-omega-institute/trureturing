/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/MultiPathCount
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Sums the path-bundle contributions over the connected supports of the cycle. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PathBundle
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

universe u

/-- A construction over a fixed core, with its embedding and the weights on
new vertices set to one. -/
structure AttachmentStage (V : Type u) where
  Vertex : Type u
  fintype : Fintype Vertex
  decEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  core : V ↪ Vertex
  weights : (V → ℕ) → Vertex → ℕ

namespace AttachmentStage

variable {V : Type u} [Fintype V] [DecidableEq V]

instance (s : AttachmentStage V) : Fintype s.Vertex := s.fintype
instance (s : AttachmentStage V) : DecidableEq s.Vertex := s.decEq
instance (s : AttachmentStage V) [Nontrivial V] : Nontrivial s.Vertex :=
  s.core.injective.nontrivial

def base (G : SimpleGraph V) : AttachmentStage V :=
  ⟨V, inferInstance, inferInstance, G, Function.Embedding.refl V, id⟩

noncomputable def attach (s : AttachmentStage V) (r : V) (x p q : ℕ) : AttachmentStage V :=
  ⟨BundleVertex (s.core r) x p q, inferInstance, inferInstance,
    bundle s.graph (s.core r) x p q, s.core.trans (bundleOld (s.core r) x p q),
    fun w => bundleWeights (s.core r) x p q (s.weights w)⟩

/-- Attach once at each listed root. A nodup list represents the family in
which each active root has one cut path. -/
noncomputable def grow (G : SimpleGraph V) (x p q : V → ℕ) :
    List V → AttachmentStage V
  | [] => base G
  | r :: rs => (grow G x p q rs).attach r (x r) (p r) (q r)

variable {G : SimpleGraph V} (x p q : V → ℕ)

theorem grow_weights_one (rs : List V) : (grow G x p q rs).weights 1 = 1 := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    change bundleWeights _ _ _ _ ((grow G x p q rs).weights 1) = _
    rw [ih, bundleWeights_one]
    rfl

private theorem grow_weights_mulAt (rs : List V) (w : V → ℕ) (r : V) (h : ℕ) :
    (grow G x p q rs).weights (mulAt w r h) =
      mulAt ((grow G x p q rs).weights w) ((grow G x p q rs).core r) h := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    change bundleWeights _ _ _ _ ((grow G x p q rs).weights (mulAt w r h)) = _
    rw [ih, bundleWeights_mulAt]
    rfl

def coreWeight (roots : Finset V) (v : V) : ℕ :=
  if v ∈ roots then rootFactor (x v) (p v) (q v) else 1

private theorem grow_weighted (rs : List V) (hnd : rs.Nodup) (w : V → ℕ) :
    weighted (grow G x p q rs).graph ((grow G x p q rs).weights w) =
      (∑ r ∈ rs.toFinset, offCycle (x r) (p r) (q r)) +
        weighted G (fun v => w v * coreWeight x p q rs.toFinset v) := by
  induction rs generalizing w with
  | nil =>
    simp [grow, base, coreWeight]
    rfl
  | cons r rs ih =>
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp hnd
    have hr' : r ∉ rs.toFinset := by simpa using hr
    let s := grow G x p q rs
    change weighted (bundle s.graph (s.core r) (x r) (p r) (q r))
      (bundleWeights (s.core r) (x r) (p r) (q r) (s.weights w)) = _
    rw [bundle_weighted, ← grow_weights_mulAt x p q rs, ih hnd,
      List.toFinset_cons, sum_insert hr', add_assoc]
    congr 3
    funext v
    by_cases hv : v = r
    · subst v
      simp [mulAt, coreWeight, hr']
    · simp [mulAt, coreWeight, hv]

theorem grow_connected (hG : G.Connected) (rs : List V) :
    (grow G x p q rs).graph.Connected := by
  induction rs with
  | nil => exact hG
  | cons r rs ih => exact bundle_connected ih _ _ _ _

theorem grow_order (rs : List V) (hnd : rs.Nodup) :
    Nat.card (grow G x p q rs).Vertex =
      Nat.card V + ∑ r ∈ rs.toFinset, (x r + p r + q r) := by
  induction rs with
  | nil => simp [grow, base]
  | cons r rs ih =>
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp hnd
    change Nat.card (BundleVertex ((grow G x p q rs).core r) (x r) (p r) (q r)) = _
    rw [bundle_order, ih hnd, List.toFinset_cons, sum_insert (by simpa using hr)]
    ac_rfl

theorem grow_edges (rs : List V) (hnd : rs.Nodup) :
    Nat.card (grow G x p q rs).graph.edgeSet =
      Nat.card G.edgeSet + ∑ r ∈ rs.toFinset, (x r + p r + q r) := by
  induction rs with
  | nil => simp [grow, base]
  | cons r rs ih =>
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp hnd
    change Nat.card (bundle _ ((grow G x p q rs).core r) (x r) (p r) (q r)).edgeSet = _
    rw [bundle_edges, ih hnd, List.toFinset_cons, sum_insert (by simpa using hr)]
    ac_rfl

theorem grow_cut_core [Nontrivial V] (hG : G.Connected) (rs : List V)
    (hq : ∀ r ∈ rs, 0 < q r) (v : V) :
    IsCut (grow G x p q rs).graph ((grow G x p q rs).core v) ↔ IsCut G v ∨ v ∈ rs := by
  induction rs with
  | nil =>
    change IsCut G v ↔ IsCut G v ∨ v ∈ ([] : List V)
    simp
  | cons r rs ih =>
    let s := grow G x p q rs
    have hq' : ∀ v ∈ rs, 0 < q v := fun v hv => hq v (List.mem_cons_of_mem _ hv)
    change IsCut (bundle s.graph (s.core r) (x r) (p r) (q r))
      (bundleOld (s.core r) (x r) (p r) (q r) (s.core v)) ↔ _
    rw [bundle_cut_old (grow_connected _ _ _ hG rs) _ _ _ _ (hq r (by simp)),
      s.core.injective.eq_iff, ih hq']
    simp only [List.mem_cons]
    tauto

theorem grow_cutCount [Nontrivial V] (hG : G.Connected) (hn : ∀ v, ¬ IsCut G v)
    (rs : List V) (hnd : rs.Nodup) (hq : ∀ r ∈ rs, 0 < q r) :
    cutCount (grow G x p q rs).graph = cutCount G + ∑ r ∈ rs.toFinset, (x r + 1) := by
  induction rs with
  | nil => simp [grow, base]
  | cons r rs ih =>
    obtain ⟨hr, hnd⟩ := List.nodup_cons.mp hnd
    let s := grow G x p q rs
    have hq' : ∀ v ∈ rs, 0 < q v := fun v hv => hq v (List.mem_cons_of_mem _ hv)
    have hn' : ¬ IsCut s.graph (s.core r) := by
      rw [grow_cut_core x p q hG rs hq']
      exact not_or.mpr ⟨hn r, hr⟩
    change cutCount (bundle s.graph (s.core r) (x r) (p r) (q r)) = _
    rw [bundle_cutCount (grow_connected _ _ _ hG rs) _ _ _ _ (hq r (by simp)) hn',
      ih hnd hq', List.toFinset_cons, sum_insert (by simpa using hr)]
    ac_rfl

end AttachmentStage

open AttachmentStage

section Cycle

variable {m : ℕ}

noncomputable def cycleAttachments (rs : List (Fin (m + 3))) (x p q : Fin (m + 3) → ℕ) :
    AttachmentStage (Fin (m + 3)) :=
  grow (cycleGraph (m + 3)) x p q rs

noncomputable def multiScore (roots : Finset (Fin (m + 3))) (x p q : Fin (m + 3) → ℕ) : ℕ :=
  (∑ r ∈ roots, offCycle (x r) (p r) (q r)) +
    ∑ I ∈ connectedSupports m, ∏ v ∈ I, coreWeight x p q roots v

/-- The connected cycle supports are taken as vertex sets. Every support
contributes the product of its local rooted counts. -/
theorem cycleAttachments_count (rs : List (Fin (m + 3))) (hnd : rs.Nodup)
    (x p q : Fin (m + 3) → ℕ) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetsCard (cycleAttachments rs x p q).graph (fun _ => True) =
      multiScore rs.toFinset x p q := by
  have hs : supports (cycleGraph (m + 3)) = connectedSupports m := by ext; simp
  rw [← D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount_eq]
  change connectedSetCount (grow (cycleGraph (m + 3)) x p q rs).graph = _
  rw [← weighted_one, ← grow_weights_one x p q rs, grow_weighted x p q rs hnd]
  simp [multiScore, weighted, hs]

theorem cycleAttachments_unicyclic (rs : List (Fin (m + 3))) (hnd : rs.Nodup)
    (x p q : Fin (m + 3) → ℕ) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.IsUnicyclic (cycleAttachments rs x p q).graph := by
  refine ⟨grow_connected x p q connected_cycleGraph_add_one rs, ?_⟩
  change Nat.card (grow _ x p q rs).graph.edgeSet = Nat.card (grow _ x p q rs).Vertex
  rw [grow_edges _ _ _ _ hnd, grow_order _ _ _ _ hnd, edgeCount_cycle, Nat.card_fin]

theorem cycleAttachments_order (rs : List (Fin (m + 3))) (hnd : rs.Nodup)
    (x p q : Fin (m + 3) → ℕ) :
    Nat.card (cycleAttachments rs x p q).Vertex =
      m + 3 + ∑ r ∈ rs.toFinset, (x r + p r + q r) := by
  unfold cycleAttachments
  rw [grow_order _ _ _ _ hnd, Nat.card_fin]

theorem cycleAttachments_cutCount (rs : List (Fin (m + 3))) (hnd : rs.Nodup)
    (x p q : Fin (m + 3) → ℕ) (hq : ∀ r ∈ rs, 0 < q r) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount (cycleAttachments rs x p q).graph =
      rs.length + ∑ r ∈ rs.toFinset, x r := by
  have hzero : cutCount (cycleGraph (m + 3)) = 0 := by
    classical
    change Nat.card {v // IsCut (cycleGraph (m + 3)) v} = 0
    rw [Nat.card_eq_fintype_card]
    have : IsEmpty {v // IsCut (cycleGraph (m + 3)) v} := ⟨fun v => cycle_not_cut m v v.property⟩
    exact Fintype.card_eq_zero
  change cutCount (grow _ x p q rs).graph = _
  rw [grow_cutCount _ _ _ connected_cycleGraph_add_one (cycle_not_cut m) _ hnd hq,
    hzero, zero_add, sum_add_distrib]
  simpa only [sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd] using
    (Nat.add_comm (∑ r ∈ rs.toFinset, x r) rs.length)

end Cycle
end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
