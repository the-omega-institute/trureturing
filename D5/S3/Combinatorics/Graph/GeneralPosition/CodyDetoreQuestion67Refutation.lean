/- GID: D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.claim; result=D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result; claim=D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.claim
   digest: A tree with four arms of length four refutes Cody–Detore Question 6.7. -/

import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
/-! A four-armed tree fails the bounded-geodesic perfection equality at `(4, 8)`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion67Refutation

open SimpleGraph

/-- The bounded shortest paths of Definition 1.1. A shortest walk is a path. -/
def Geodesic {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (d : ℕ) : Prop :=
  p.length = G.dist a b ∧ p.length ≤ d

/-- Every k-element subset is contained in one bounded geodesic. -/
def MetricClique {V : Type*} (G : SimpleGraph V) (k d : ℕ) (S : Finset V) : Prop :=
  ∀ U : Finset V, U ⊆ S → U.card = k →
    ∃ (a b : V) (p : G.Walk a b), Geodesic p d ∧ ∀ x ∈ U, x ∈ p.support

/-- Each color occurs fewer than k times on any bounded geodesic. -/
def Proper {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k d : ℕ)
    {c : ℕ} (f : V → Fin c) : Prop :=
  ∀ (a b : V) (p : G.Walk a b), Geodesic p d → ∀ j : Fin c,
    (p.support.toFinset.filter fun x => f x = j).card < k

/-- A positive color count admitting a proper coloring. -/
def HasColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k d c : ℕ) : Prop :=
  0 < c ∧ ∃ f : V → Fin c, Proper G k d f

/-- The cardinalities attained by bounded-geodesic cliques. -/
def CliqueSize {V : Type*} (G : SimpleGraph V) (k d : ℕ) : Set ℕ :=
  {n | ∃ S : Finset V, MetricClique G k d S ∧ S.card = n}

/-- The equality from Question 6.7 for every nonempty induced subgraph of a finite tree,
in the parameter range of Definition 3.1. The embedding presents the induced subgraph
up to relabeling by preserving and reflecting adjacency. -/
def claim : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] [Nonempty W] [DecidableEq W]
    (T : SimpleGraph V) (H : SimpleGraph W) (e : W ↪ V),
    T.IsTree → (∀ a b, H.Adj a b ↔ T.Adj (e a) (e b)) →
    ∀ k d : ℕ, 1 ≤ d → 2 ≤ k → k ≤ d + 1 →
    ∃ ω χ : ℕ, IsGreatest (CliqueSize H k d) ω ∧
      IsLeast {c | HasColoring H k d c} χ ∧ χ = (ω + (k - 2)) / (k - 1)

private abbrev Vertex := Fin 17

private def arm (v : Vertex) : Fin 4 := ⟨(v.val - 1) / 4, by omega⟩

private def depth (v : Vertex) : ℕ :=
  if v = 0 then 0 else (v.val - 1) % 4 + 1

/-- Vertices 1..4, 5..8, 9..12 and 13..16 form the four arms, with hub 0. -/
private def parent (v : Vertex) : Vertex :=
  if (v.val - 1) % 4 = 0 then 0 else ⟨v.val - 1, by omega⟩

private def Adj (u v : Vertex) : Prop :=
  (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)

private instance : DecidableRel Adj := fun u v => by unfold Adj; infer_instance

set_option maxRecDepth 4096

private def spider : SimpleGraph Vertex where
  Adj := Adj
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    constructor
    change ∀ v : Vertex, ¬ Adj v v
    decide

private instance : DecidableRel spider.Adj := inferInstanceAs (DecidableRel Adj)

/-- Candidate metric, verified from the parent-defined adjacency below. -/
private def metric (u v : Vertex) : ℕ :=
  if u = 0 ∨ v = 0 ∨ arm u ≠ arm v then depth u + depth v
  else (depth u - depth v) + (depth v - depth u)

private theorem metric_zero (a : Vertex) : ∀ b : Vertex, metric a b = 0 ↔ a = b := by
  fin_cases a <;> decide +kernel

private theorem metric_step (a : Vertex) : ∀ b t : Vertex, spider.Adj a b →
    metric a t ≤ metric b t + 1 := by
  fin_cases a <;> decide +kernel

private theorem metric_decrease (a : Vertex) : ∀ b : Vertex, metric a b ≠ 0 →
    ∃ x : Vertex, spider.Adj a x ∧ metric x b + 1 = metric a b := by
  fin_cases a <;> decide +kernel

private theorem metric_certificate :
    spider.Connected ∧ ∀ a b, spider.dist a b = metric a b :=
  OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate spider metric
    metric_zero metric_step metric_decrease

private theorem tree : spider.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨metric_certificate.1, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

private theorem mem_iff_metric {a b x : Vertex} {p : spider.Walk a b}
    (hp : p.length = spider.dist a b) :
    x ∈ p.support ↔ metric a x + metric x b = metric a b := by
  have dist_eq_metric := metric_certificate.2
  constructor
  · intro hx
    have h₁ := spider.dist_le (p.takeUntil x hx)
    have h₂ := spider.dist_le (p.dropUntil x hx)
    have h₃ : spider.dist a b ≤ spider.dist a x + spider.dist x b :=
      metric_certificate.1.dist_triangle
    have split := congrArg Walk.length (Walk.take_spec p hx)
    rw [Walk.length_append, hp] at split
    rw [dist_eq_metric] at h₁ h₂ split
    simp only [dist_eq_metric] at h₃
    omega
  · intro hx
    obtain ⟨q, hq⟩ := metric_certificate.1.exists_walk_length_eq_dist a x
    obtain ⟨r, hr⟩ := metric_certificate.1.exists_walk_length_eq_dist x b
    have hqr : (q.append r).length = spider.dist a b := by
      rw [Walk.length_append, hq, hr]
      simpa only [dist_eq_metric] using hx
    have heq := (tree.existsUnique_path a b).unique
      (p.isPath_of_length_eq_dist hp) ((q.append r).isPath_of_length_eq_dist hqr)
    rw [heq, Walk.mem_support_append_iff]
    exact Or.inl q.end_mem_support

private def twoArms (i j : Fin 4) : Finset Vertex :=
  Finset.univ.filter fun x => x = 0 ∨ arm x = i ∨ arm x = j

private theorem twoArms_cap : ∀ i j : Fin 4, (twoArms i j).card ≤ 9 := by decide

private theorem supported_arms (a : Vertex) : ∀ b x : Vertex,
    metric a x + metric x b = metric a b → x ∈ twoArms (arm a) (arm b) := by
  fin_cases a <;> decide +kernel

private def leaf (i : Fin 4) : Vertex := ⟨4 * i.val + 4, by omega⟩

private theorem leaf_metric : ∀ i j : Fin 4, i ≠ j → metric (leaf i) (leaf j) = 8 := by decide

private theorem leaf_support : ∀ (i j : Fin 4) (x : Vertex), i ≠ j → x ∈ twoArms i j →
    metric (leaf i) x + metric x (leaf j) = metric (leaf i) (leaf j) := by decide

private theorem leaves_geodesic {i j : Fin 4} (hij : i ≠ j) :
    ∃ p : spider.Walk (leaf i) (leaf j), Geodesic p 8 ∧
      ∀ x ∈ twoArms i j, x ∈ p.support := by
  obtain ⟨p, hp⟩ := metric_certificate.1.exists_walk_length_eq_dist (leaf i) (leaf j)
  exact ⟨p, ⟨hp, by rw [hp, metric_certificate.2, leaf_metric i j hij]⟩,
    fun x hx => (mem_iff_metric hp).mpr (leaf_support i j x hij hx)⟩

private theorem mem_twoArms {i j : Fin 4} {x : Vertex} :
    x ∈ twoArms i j ↔ x = 0 ∨ arm x = i ∨ arm x = j := by simp [twoArms]

private theorem three_arms_excluded {i j : Fin 4} {x y z : Vertex}
    (hx : x ∈ twoArms i j) (hy : y ∈ twoArms i j) (hz : z ∈ twoArms i j)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : arm x ≠ arm y) (hxz : arm x ≠ arm z) (hyz : arm y ≠ arm z) :
    False := by
  have hx' := (mem_twoArms.mp hx).resolve_left hx0
  have hy' := (mem_twoArms.mp hy).resolve_left hy0
  have hz' := (mem_twoArms.mp hz).resolve_left hz0
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;>
    rcases hz' with hz' | hz' <;> grind

private theorem clique_cap {S : Finset Vertex} (hS : MetricClique spider 4 8 S) : S.card ≤ 9 := by
  by_contra! hlarge
  have outside (i j : Fin 4) : ∃ x ∈ S, x ∉ twoArms i j :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (twoArms_cap i j) hlarge)
  obtain ⟨x, hx, hxout⟩ := outside 0 0
  obtain ⟨y, hy, hyout⟩ := outside (arm x) (arm x)
  obtain ⟨z, hz, hzout⟩ := outside (arm x) (arm y)
  rw [mem_twoArms, not_or, not_or] at hxout hyout hzout
  have hxy : arm x ≠ arm y := Ne.symm hyout.2.1
  have hxz : arm x ≠ arm z := Ne.symm hzout.2.1
  have hyz : arm y ≠ arm z := Ne.symm hzout.2.2
  have hxy' : x ≠ y := fun heq => hxy (congrArg arm heq)
  have hxz' : x ≠ z := fun heq => hxz (congrArg arm heq)
  have hyz' : y ≠ z := fun heq => hyz (congrArg arm heq)
  let U : Finset Vertex := {x, y, z}
  have hU : U.card = 3 := by simp [U, Finset.card_insert_of_notMem, hxy', hxz', hyz']
  obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U) (t := S)
    (by omega)
  have hsub : insert w U ⊆ S := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals assumption
  have hcard : (insert w U).card = 4 := by rw [Finset.card_insert_of_notMem hwn, hU]
  obtain ⟨a, b, p, hp, hmem⟩ := hS _ hsub hcard
  have gets (v : Vertex) (hv : v ∈ U) : v ∈ twoArms (arm a) (arm b) :=
    supported_arms _ _ _ ((mem_iff_metric hp.1).mp (hmem _ (Finset.mem_insert_of_mem hv)))
  exact three_arms_excluded (gets x (by simp [U])) (gets y (by simp [U]))
    (gets z (by simp [U])) hxout.1 hyout.1 hzout.1 hxy hxz hyz

private theorem clique_size : IsGreatest (CliqueSize spider 4 8) 9 := by
  refine ⟨⟨twoArms 0 1, ?_, by decide⟩, ?_⟩
  · intro U hU _
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    obtain ⟨p, hp, hs⟩ := leaves_geodesic h01
    exact ⟨leaf 0, leaf 1, p, hp, fun x hx => hs _ (hU hx)⟩
  · rintro n ⟨S, hS, rfl⟩
    exact clique_cap hS

private def armVertices (i : Fin 4) : Finset Vertex :=
  Finset.univ.filter fun x => x ≠ 0 ∧ arm x = i

private theorem arm_size : ∀ i : Fin 4, (armVertices i).card = 4 := by decide

private theorem mem_arm {i : Fin 4} {x : Vertex} :
    x ∈ armVertices i ↔ x ≠ 0 ∧ arm x = i := by simp [armVertices]

private theorem no_three_coloring (f : Vertex → Fin 3) : ¬ Proper spider 4 8 f := by
  intro proper
  have duplicate (i : Fin 4) : ∃ x ∈ armVertices i, ∃ y ∈ armVertices i,
      x ≠ y ∧ f x = f y := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := (Finset.univ : Finset (Fin 3))) (f := f)
    · rw [arm_size]
      decide
    · intro x _
      exact Finset.mem_univ _
  choose x hx y hy hxy heq using duplicate
  have hnot : ¬ Function.Injective (fun i => f (x i)) := by
    intro hinj
    have bound := Fintype.card_le_of_injective (fun i => f (x i)) hinj
    simp at bound
  obtain ⟨i, j, hc, hij⟩ := Function.not_injective_iff.mp hnot
  have hc' : f (x i) = f (x j) := hc
  have across {u v : Vertex} (hu : u ∈ armVertices i) (hv : v ∈ armVertices j) : u ≠ v := by
    rintro rfl
    exact hij ((mem_arm.mp hu).2.symm.trans (mem_arm.mp hv).2)
  have hxx := across (hx i) (hx j)
  have hxy' := across (hx i) (hy j)
  have hyx := across (hy i) (hx j)
  have hyy := across (hy i) (hy j)
  let U : Finset Vertex := {x i, y i, x j, y j}
  have hU : U.card = 4 := by
    simp [U, Finset.card_insert_of_notMem, hxy i, hxy j, hxx, hxy', hyx, hyy]
  obtain ⟨p, hp, hs⟩ := leaves_geodesic hij
  have insideLeft {v : Vertex} (hv : v ∈ armVertices i) : v ∈ p.support :=
    hs _ (mem_twoArms.mpr (Or.inr (Or.inl (mem_arm.mp hv).2)))
  have insideRight {v : Vertex} (hv : v ∈ armVertices j) : v ∈ p.support :=
    hs _ (mem_twoArms.mpr (Or.inr (Or.inr (mem_arm.mp hv).2)))
  have hsub : U ⊆ p.support.toFinset.filter (fun v => f v = f (x i)) := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [Finset.mem_filter, List.mem_toFinset]
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨insideLeft (hx i), rfl⟩
    · exact ⟨insideLeft (hy i), (heq i).symm⟩
    · exact ⟨insideRight (hx j), hc'.symm⟩
    · exact ⟨insideRight (hy j), (heq j).symm.trans hc'.symm⟩
  have hbound := proper _ _ p hp (f (x i))
  have hmono := Finset.card_le_card hsub
  omega

private def fourColors (v : Vertex) : Fin 4 := ⟨depth v % 4, Nat.mod_lt _ (by decide)⟩

private theorem twoArms_fourColors : ∀ i j (c : Fin 4),
    ((twoArms i j).filter (fun x => fourColors x = c)).card < 4 := by decide

private theorem four_coloring : Proper spider 4 8 fourColors := by
  intro a b p hp c
  apply lt_of_le_of_lt _ (twoArms_fourColors (arm a) (arm b) c)
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter, List.mem_toFinset] at hx
  exact Finset.mem_filter.mpr ⟨supported_arms _ _ _ ((mem_iff_metric hp.1).mp hx.1), hx.2⟩

private theorem chromatic_size : IsLeast {c | HasColoring spider 4 8 c} 4 := by
  refine ⟨⟨by decide, fourColors, four_coloring⟩, ?_⟩
  rintro c ⟨_, f, hf⟩
  by_contra! hc
  have hc' : c ≤ 3 := by omega
  let g : Vertex → Fin 3 := fun x => Fin.castLE hc' (f x)
  apply no_three_coloring g
  intro a b p hp j
  by_cases h : ∃ x, g x = j
  · obtain ⟨x, rfl⟩ := h
    have heq : (p.support.toFinset.filter fun v => g v = g x) =
        (p.support.toFinset.filter fun v => f v = f x) := by
      apply Finset.filter_congr
      intro v _
      exact ⟨fun h => Fin.castLE_injective hc' h, congrArg (Fin.castLE hc')⟩
    rw [heq]
    exact hf a b p hp (f x)
  · have hempty : (p.support.toFinset.filter fun v => g v = j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun v _ hv => h ⟨v, hv⟩
    simp [hempty]

/-- The whole 17-vertex tree violates the perfection equality at k = 4 and d = 8. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨ω, χ, hω, hχ, heq⟩ :=
    @h Vertex Vertex inferInstance inferInstance ⟨0⟩ inferInstance
      spider spider (Function.Embedding.refl Vertex) tree (fun _ _ => Iff.rfl)
      4 8 (by decide) (by decide) (by decide)
  have hω' : ω = 9 := hω.unique clique_size
  have hχ' : χ = 4 := hχ.unique chromatic_size
  rw [hω', hχ'] at heq
  contradiction

end D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion67Refutation
