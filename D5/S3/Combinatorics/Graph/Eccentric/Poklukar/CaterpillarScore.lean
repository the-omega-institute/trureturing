/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact parameters and inverse index of the canonical caterpillar. -/

import D5.S3.Combinatorics.Graph.PrincipalSpecialization.BinghamCaterpillarPs3Family
import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import D5.S3.Combinatorics.Graph.Distances.TreeContact
import D5.S3.Combinatorics.Graph.Distances.TreeGraft
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.LeafTransfer
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.ScoreSums
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Rat.Floor

/-! The rational inverse connective eccentricity index of Poklukar's caterpillars
(arXiv:2612.16448v1, §§4.1 and 5.1). -/

open scoped BigOperators

namespace Poklukar.Caterpillar

open SimpleGraph
open Trureturing.OpenProblems.BinghamCaterpillarPs3Family (Parts Vertex caterpillar edgeRel)
open Poklukar.Allocation (contribution score canonical)

variable {D : ℕ}

/-- Each positive part consists of one spine vertex and the given number of leaves. -/
def parts {l : ℕ} (k : Fin l → ℕ) : Parts l :=
  fun i => ⟨k i + 1, Nat.succ_pos _⟩

abbrev Graph {l : ℕ} (k : Fin l → ℕ) := caterpillar (parts k)

def root {l : ℕ} (k : Fin l → ℕ) (i : Fin l) : Vertex (parts k) := ⟨i, 0⟩

def leaf {l : ℕ} (k : Fin l → ℕ) (i : Fin l) (j : Fin (k i)) :
    Vertex (parts k) := ⟨i, j.succ⟩

variable (k : Fin (D + 1) → ℕ)

theorem adj_root_root {i j : Fin (D + 1)} :
    (Graph k).Adj (root k i) (root k j) ↔ (pathGraph (D + 1)).Adj i j := by
  change (_ ∧ (edgeRel _ _ _ ∨ edgeRel _ _ _)) ↔ _
  simp only [edgeRel, root, Fin.val_zero, ne_eq, not_true_eq_false, and_false, false_or,
    true_and, pathGraph_adj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro he
  have := congrArg (fun v : Vertex (parts k) => v.1.val) he
  change i.val = j.val at this
  omega

theorem adj_leaf_iff (i : Fin (D + 1)) (j : Fin (k i)) (v : Vertex (parts k)) :
    (Graph k).Adj (leaf k i j) v ↔ v = root k i := by
  rcases v with ⟨v, r⟩
  change (_ ∧ (edgeRel _ _ _ ∨ edgeRel _ _ _)) ↔ _
  simp only [edgeRel, root, leaf, Fin.val_succ, Nat.add_one_ne_zero,
    false_and, false_or, or_false, and_false]
  constructor
  · rintro ⟨_, h, hr⟩
    subst v
    congr
    exact Fin.ext hr.1
  · intro h
    cases h
    refine ⟨?_, rfl, rfl, Nat.add_one_ne_zero _⟩
    intro he
    have hh := (Sigma.mk.inj he).2
    have hv := congrArg Fin.val (eq_of_heq hh)
    simp [Fin.val_succ] at hv

def spineHom : pathGraph (D + 1) →g Graph k where
  toFun := root k
  map_rel' := (adj_root_root k).2

private theorem connected : (Graph k).Connected := by
  have reach (v : Vertex (parts k)) : (Graph k).Reachable v (root k v.1) := by
    obtain ⟨i, r⟩ := v
    refine Fin.cases ?_ (fun j => ?_) r
    · exact Reachable.refl _
    · exact ((adj_leaf_iff k i j _).2 rfl).reachable
  have : Nonempty (Vertex (parts k)) := ⟨root k 0⟩
  exact ⟨fun v w => (reach v).trans <|
    ((preconnected_pathGraph _ v.1 w.1).map (spineHom k)).trans (reach w).symm⟩

noncomputable section

instance graphAdjDecidable {l : ℕ} (counts : Fin l → ℕ) :
    DecidableRel (Graph counts).Adj := fun u v => by
  change Decidable (u ≠ v ∧ (edgeRel _ u v ∨ edgeRel _ v u))
  unfold edgeRel
  infer_instance

theorem degree_leaf (i : Fin (D + 1)) (j : Fin (k i)) :
    (Graph k).degree (leaf k i j) = 1 := by
  exact degree_eq_one_iff_existsUnique_adj.mpr
    ⟨root k i, (adj_leaf_iff k i j _).2 rfl, fun v => (adj_leaf_iff k i j v).1⟩

private def rootNeighbors (i : Fin (D + 1)) :
    ((pathGraph (D + 1)).neighborSet i ⊕ Fin (k i)) ≃ (Graph k).neighborSet (root k i) := by
  let f : ((pathGraph (D + 1)).neighborSet i ⊕ Fin (k i)) → (Graph k).neighborSet (root k i) :=
    Sum.elim (fun j => ⟨root k j, (adj_root_root k).2 j.property⟩)
      (fun j => ⟨leaf k i j, ((adj_leaf_iff k i j _).2 rfl).symm⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have hv := congrArg Subtype.val h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        exact congrArg Sum.inl (Subtype.ext (congrArg Sigma.fst hv))
      | inr v =>
        have he := congrArg (fun x : Vertex (parts k) => x.2.val) hv
        simp [f, root, leaf, Fin.val_succ] at he
    | inr u =>
      cases v with
      | inl v =>
        have he := congrArg (fun x : Vertex (parts k) => x.2.val) hv
        simp [f, root, leaf, Fin.val_succ] at he
      | inr v =>
        have he := congrArg (fun x : Vertex (parts k) => x.2.val) hv
        change u.val + 1 = v.val + 1 at he
        exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro ⟨⟨j, r⟩, h⟩
    revert h
    refine Fin.cases ?_ (fun s => ?_) r
    · intro h
      exact ⟨Sum.inl ⟨j, (adj_root_root k).1 h⟩, rfl⟩
    · intro h
      have hj := (adj_leaf_iff k j s _).1 h.symm
      have he : i = j := congrArg Sigma.fst hj
      subst j
      exact ⟨Sum.inr s, rfl⟩

theorem degree_root (i : Fin (D + 1)) :
    (Graph k).degree (root k i) = (pathGraph (D + 1)).degree i + k i := by
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr (rootNeighbors k i)]
  rw [Fintype.card_sum, card_neighborSet_eq_degree, Fintype.card_fin]

private theorem sum_fibers {M : Type*} [AddCommMonoid M] (f : Vertex (parts k) → M) :
    ∑ v, f v = ∑ i, (f (root k i) + ∑ j : Fin (k i), f (leaf k i j)) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ (fun j : Fin (k i + 1) => f ⟨i, j⟩)

theorem card_vertices : Fintype.card (Vertex (parts k)) = D + 1 + ∑ i, k i := by
  rw [Fintype.card_sigma]
  change (∑ i : Fin (D + 1), Fintype.card (Fin (k i + 1))) = _
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

theorem isTree : (Graph k).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected k, ?_⟩
  have hdegrees := (Graph k).sum_degrees_eq_twice_card_edges
  rw [sum_fibers] at hdegrees
  simp only [degree_root, degree_leaf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_add_distrib] at hdegrees
  have hpath := (pathGraph (D + 1)).sum_degrees_eq_twice_card_edges
  have hedges := (isTree_pathGraph_add_one D).card_edgeFinset
  rw [Fintype.card_fin] at hedges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, card_vertices]
  omega

private theorem spine_dist (i j : Fin (D + 1)) :
    (Graph k).dist (root k i) (root k j) = Nat.dist i.val j.val := by
  simpa [Nat.dist_eq_max_sub_min, spineHom] using
    (OmegaMath.TreeGraft.tree_dist_of_pathHom (isTree k) (spineHom k)
      (fun _ _ h => congrArg Sigma.fst h) i j)

private def depth (v : Vertex (parts k)) : ℕ := min v.2.val 1

private theorem dist_to_root (v : Vertex (parts k)) :
    (Graph k).dist v (root k v.1) = depth k v := by
  obtain ⟨i, r⟩ := v
  refine Fin.cases ?_ (fun j => ?_) r
  · change (Graph k).dist (root k i) (root k i) = depth k (root k i)
    rw [dist_self]
    rfl
  · change (Graph k).dist (leaf k i j) (root k i) = depth k (leaf k i j)
    rw [dist_eq_one_iff_adj.mpr ((adj_leaf_iff k i j _).2 rfl)]
    change 1 = min (j.val + 1) 1
    omega

private theorem depth_bounds (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0)
    (v : Vertex (parts k)) : depth k v ≤ v.1.val ∧ depth k v ≤ D - v.1.val := by
  have hv := v.1.isLt
  have hd : depth k v ≤ 1 := min_le_right _ _
  by_cases h : depth k v = 0
  · simp [h]
  have hleaf : 0 < k v.1 := by
    have hr : v.2.val < k v.1 + 1 := v.2.isLt
    unfold depth at h
    omega
  have hleft : v.1.val ≠ 0 := by
    intro he
    have hi : v.1 = 0 := Fin.ext he
    rw [hi, hzero] at hleaf
    omega
  have hright : v.1.val ≠ D := by
    intro he
    have hi : v.1 = Fin.last D := Fin.ext he
    rw [hi, hlast] at hleaf
    omega
  omega

theorem diameter (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0) :
    (Graph k).diam = D := by
  have conn := connected k
  have hd : (Graph k).dist (root k 0) (root k (Fin.last D)) = D := by
    rw [spine_dist]
    simp [Nat.dist]
  apply le_antisymm
  · have : Nonempty (Vertex (parts k)) := ⟨root k 0⟩
    obtain ⟨v, w, he⟩ := (Graph k).exists_dist_eq_diam
    rw [← he]
    have hvw := conn.dist_triangle (u := v) (v := root k v.1) (w := w)
    have hrw := conn.dist_triangle (u := root k v.1) (v := root k w.1) (w := w)
    rw [spine_dist, dist_comm (u := root k w.1), dist_to_root] at hrw
    rw [dist_to_root] at hvw
    have hv := depth_bounds k hzero hlast v
    have hw := depth_bounds k hzero hlast w
    rcases le_total v.1.val w.1.val with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hrw
      omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hrw
      omega
  · calc
      D = (Graph k).dist (root k 0) (root k (Fin.last D)) := hd.symm
      _ ≤ (Graph k).diam := dist_le_diam (connected_iff_ediam_ne_top.mp conn)

private theorem dist_leaf_root (i j : Fin (D + 1)) (r : Fin (k i)) :
    (Graph k).dist (leaf k i r) (root k j) = 1 + Nat.dist i.val j.val := by
  rw [← spine_dist k i j]
  have conn := connected k
  apply le_antisymm
  · have h := conn.dist_triangle (u := leaf k i r) (v := root k i) (w := root k j)
    rwa [dist_eq_one_iff_adj.mpr ((adj_leaf_iff k i r _).2 rfl)] at h
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist (leaf k i r) (root k j)
    cases p with
    | @cons _ w _ hadj tail =>
      have hw := (adj_leaf_iff k i r w).1 hadj
      subst w
      rw [← hp, Walk.length_cons]
      simpa [Nat.add_comm] using Nat.add_le_add_left (dist_le tail) 1

def spineEcc (i : Fin (D + 1)) : ℕ := max i.val (D - i.val)

private theorem eccent_toNat (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0)
    (v : Vertex (parts k)) :
    ((Graph k).eccent v).toNat =
      max ((Graph k).dist v (root k 0)) ((Graph k).dist v (root k (Fin.last D))) := by
  apply TreeContact.eccent_toNat_eq_max_dist_of_diametral (isTree k)
  rw [diameter k hzero hlast, spine_dist]
  simp [Nat.dist]

private theorem eccent_root (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0) (i : Fin (D + 1)) :
    ((Graph k).eccent (root k i)).toNat = spineEcc i := by
  have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  rw [eccent_toNat k hzero hlast, spine_dist, spine_dist]
  simp [spineEcc, Nat.dist_zero_right, Nat.dist_eq_sub_of_le hi]

private theorem eccent_leaf (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0)
    (i : Fin (D + 1)) (j : Fin (k i)) :
    ((Graph k).eccent (leaf k i j)).toNat = spineEcc i + 1 := by
  have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  rw [eccent_toNat k hzero hlast, dist_leaf_root, dist_leaf_root,
    Fin.val_zero, Fin.val_last, Nat.dist_zero_right, Nat.dist_eq_sub_of_le hi, spineEcc]
  omega

theorem path_degree_zero (hD : 0 < D) : (pathGraph (D + 1)).degree 0 = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  let one : Fin (D + 1) := ⟨1, by omega⟩
  refine ⟨one, pathGraph_adj.mpr (.inl rfl), fun i hi => Fin.ext ?_⟩
  have h := pathGraph_adj.mp hi
  change i.val = 1
  change 0 + 1 = i.val ∨ i.val + 1 = 0 at h
  omega

theorem path_degree_last (hD : 0 < D) :
    (pathGraph (D + 1)).degree (Fin.last D) = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  let prev : Fin (D + 1) := ⟨D - 1, by omega⟩
  refine ⟨prev, pathGraph_adj.mpr (.inr (show D - 1 + 1 = D by omega)), fun i hi => Fin.ext ?_⟩
  have h := pathGraph_adj.mp hi
  have hi' := i.isLt
  change i.val = D - 1
  change D + 1 = i.val ∨ i.val + 1 = D at h
  omega

theorem path_degree_internal (i : Fin (D + 1)) (hleft : 0 < i.val)
    (hright : i.val < D) : (pathGraph (D + 1)).degree i = 2 := by
  let prev : Fin (D + 1) := ⟨i.val - 1, by omega⟩
  let next : Fin (D + 1) := ⟨i.val + 1, by omega⟩
  have hne : prev ≠ next := by
    intro h
    have hval := congrArg Fin.val h
    change i.val - 1 = i.val + 1 at hval
    omega
  have hset : (pathGraph (D + 1)).neighborFinset i = {prev, next} := by
    ext j
    rw [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (Fin.ext h.symm)
      · exact Or.inl (Fin.ext (show j.val = i.val - 1 by omega))
    · rintro (rfl | rfl)
      · exact Or.inr (show i.val - 1 + 1 = i.val by omega)
      · exact Or.inl rfl
  rw [← card_neighborFinset_eq_degree, hset]
  simp [hne]

/-- The inverse connective eccentricity index over exact rationals. -/
noncomputable def inverseIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  SimpleGraph.Poklukar.inverseIndexWithAdj G

private theorem index_by_fiber (hzero : k 0 = 0) (hlast : k (Fin.last D) = 0) :
    inverseIndex (Graph k) =
      ∑ i : Fin (D + 1),
        ((spineEcc i : ℚ) / (((pathGraph (D + 1)).degree i + k i : ℕ) : ℚ) +
          (k i : ℚ) * ((spineEcc i : ℚ) + 1)) := by
  unfold inverseIndex SimpleGraph.Poklukar.inverseIndexWithAdj SimpleGraph.Poklukar.eccentricity
  rw [sum_fibers]
  apply Finset.sum_congr rfl
  intro i _
  simp [eccent_root k hzero hlast, eccent_leaf k hzero hlast, degree_root, degree_leaf,
    Nat.cast_add, nsmul_eq_mul, mul_add]

variable {m : ℕ}

/-- The internal index i denotes spine position i + 1. -/
def internal (i : Fin m) : Fin (m + 2) := i.succ.castSucc

/-- Extend the internal attachment vector by empty endpoint fibers. -/
def extend (counts : Fin m → ℕ) : Fin (m + 2) → ℕ :=
  Fin.cases 0 (fun j => Fin.lastCases 0 counts j)

@[simp] theorem extend_zero (counts : Fin m → ℕ) : extend counts 0 = 0 := rfl

@[simp] theorem extend_last (counts : Fin m → ℕ) : extend counts (Fin.last (m + 1)) = 0 := by
  change Fin.lastCases 0 counts (Fin.last m) = 0
  rw [Fin.lastCases_last]

@[simp] theorem extend_internal (counts : Fin m → ℕ) (i : Fin m) :
    extend counts (internal i) = counts i := by
  change extend counts i.castSucc.succ = counts i
  simp [extend]

/-- Equation (3) specialized to (a,b) = (-1,1). -/
theorem inverseIndex_eq_score (counts : Fin m → ℕ) :
    inverseIndex (Graph (extend counts)) =
      2 * (m + 1 : ℚ) + score (fun i => spineEcc (internal i)) counts := by
  rw [index_by_fiber _ (extend_zero _) (extend_last _), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hi (i : Fin m) :
      (pathGraph (m + 2)).degree i.castSucc.succ = 2 :=
    path_degree_internal _ (by simp) (by simp)
  have hLast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  have hInt (i : Fin m) : i.castSucc.succ = internal i := Fin.ext rfl
  have hzero : spineEcc (0 : Fin (m + 2)) = m + 1 := by simp [spineEcc]
  have hlast : spineEcc (Fin.last (m + 1)) = m + 1 := by simp [spineEcc]
  simp only [hi, hLast, hInt, extend_zero, extend_last, extend_internal,
    path_degree_zero (Nat.succ_pos m), Nat.cast_one, div_one, Nat.cast_zero, zero_mul,
    add_zero, score, contribution, Nat.cast_add, Nat.cast_ofNat, hzero, hlast]
  have hdeg : (pathGraph (m + 1 + 1)).degree (Fin.last m).succ = 1 := by
    rw [hLast]
    exact path_degree_last (Nat.succ_pos m)
  simp only [hdeg, Nat.cast_one, div_one]
  simp_rw [add_comm (2 : ℚ) (_ : ℚ)]
  ring

/-- Convert zero-based attachment rank into the internal position, ordered
as 1, D−1, 2, D−2, … with smaller positions first at a tie. -/
def alternatingOrder (m : ℕ) : Fin m ≃ Fin m where
  toFun t := ⟨if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2, by
    have ht := t.isLt
    split <;> omega⟩
  invFun i := ⟨if 2 * i.val + 2 ≤ m + 1 then 2 * i.val else 2 * (m - i.val) - 1, by
    have hi := i.isLt
    split <;> omega⟩
  left_inv t := by
    apply Fin.ext
    have ht := t.isLt
    change (if 2 * (if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2) + 2 ≤ m + 1
        then 2 * (if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2)
        else 2 * (m - (if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2)) - 1) = t.val
    split <;> split <;> omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    let t := if 2 * i.val + 2 ≤ m + 1 then 2 * i.val else 2 * (m - i.val) - 1
    change (if t % 2 = 0 then t / 2 else m - 1 - t / 2) = i.val
    unfold t
    split <;> split <;> omega

theorem spineEcc_alternating (t : Fin m) :
    (spineEcc (internal (alternatingOrder m t)) : ℚ) = rankedEcc (m + 1) t := by
  have ht := t.isLt
  change ((max ((alternatingOrder m t).val + 1)
    (m + 1 - ((alternatingOrder m t).val + 1)) : ℕ) : ℚ) = _
  change (↑(max ((if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2) + 1)
    (m + 1 - ((if t.val % 2 = 0 then t.val / 2 else m - 1 - t.val / 2) + 1))) : ℚ) = _
  have hd : rankDepth t ≤ m + 1 := by unfold rankDepth; omega
  rw [rankedEcc, ← Nat.cast_sub hd]
  congr 1
  unfold rankDepth
  split <;> omega

/-- The attachment counts on the spine in Definition 4.1. -/
def canonicalCounts (m c K : ℕ) : Fin m → ℕ :=
  fun i => canonical c K ((alternatingOrder m).symm i)

/-- Poklukar's canonical caterpillar, with m internal vertices and K attached leaves. -/
abbrev canonicalGraph (m c K : ℕ) := Graph (extend (canonicalCounts m c K))

theorem inverseIndex_canonical_eq_rankedScore (m c K : ℕ) :
    inverseIndex (canonicalGraph m c K) =
      2 * (m + 1 : ℚ) + score (fun t : Fin m => rankedEcc (m + 1) t) (canonical c K) := by
  rw [inverseIndex_eq_score, score, score]
  congr 1
  apply Fintype.sum_equiv (alternatingOrder m).symm
  intro i
  rw [← spineEcc_alternating ((alternatingOrder m).symm i)]
  simp [canonicalCounts]

private theorem path_eccent (i : Fin (D + 1)) :
    ((pathGraph (D + 1)).eccent i).toNat = spineEcc i := by
  have dist_formula := @OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist (D + 1)
  have hle : (pathGraph (D + 1)).diam ≤ D := by
    obtain ⟨v, w, hw⟩ := (pathGraph (D + 1)).exists_dist_eq_diam
    rw [← hw, dist_formula, Nat.dist]
    have hv := v.isLt
    have ht := w.isLt
    omega
  have he : (pathGraph (D + 1)).dist 0 (Fin.last D) = D := by
    rw [dist_formula]
    simp [Nat.dist_zero_left]
  have hge : (pathGraph (D + 1)).dist 0 (Fin.last D) ≤ (pathGraph (D + 1)).diam :=
    dist_le_diam (connected_iff_ediam_ne_top.mp (connected_pathGraph_add_one D))
  have hdiam : (pathGraph (D + 1)).dist 0 (Fin.last D) = (pathGraph (D + 1)).diam := by omega
  rw [TreeContact.eccent_toNat_eq_max_dist_of_diametral (isTree_pathGraph_add_one D) hdiam, dist_formula, dist_formula]
  simp [spineEcc, Nat.dist_zero_right, Nat.dist_eq_sub_of_le (Nat.le_of_lt_succ i.isLt)]

/-- Equation (7) for the actual path graph. -/
private theorem inverseIndex_path (m : ℕ) :
    inverseIndex (pathGraph (m + 2)) = pathValue (m + 1) := by
  unfold inverseIndex SimpleGraph.Poklukar.inverseIndexWithAdj SimpleGraph.Poklukar.eccentricity
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hi (i : Fin m) : (pathGraph (m + 2)).degree i.castSucc.succ = 2 :=
    path_degree_internal _ (by simp) (by simp)
  have hLast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  have hdeg : (pathGraph (m + 2)).degree (Fin.last m).succ = 1 := by
    rw [hLast]
    exact path_degree_last (Nat.succ_pos m)
  have hzero : spineEcc (0 : Fin (m + 2)) = m + 1 := by simp [spineEcc]
  have hlast : spineEcc (Fin.last (m + 1)) = m + 1 := by simp [spineEcc]
  simp only [path_eccent, hi, hdeg, hLast, path_degree_zero (Nat.succ_pos m), Nat.cast_one,
    div_one, Nat.cast_ofNat, hzero, hlast]
  have hsum : (∑ i : Fin m, (spineEcc (i.castSucc.succ) : ℚ) / 2) =
      (∑ t ∈ Finset.range m, rankedEcc (m + 1) t) / 2 := by
    calc
      _ = ∑ t : Fin m, rankedEcc (m + 1) t / 2 := by
        apply Fintype.sum_equiv (alternatingOrder m).symm
        intro i
        rw [← spineEcc_alternating ((alternatingOrder m).symm i)]
        simp only [Equiv.apply_symm_apply]
        rfl
      _ = _ := by
        simp_rw [div_eq_mul_inv _ (2 : ℚ)]
        rw [Fin.sum_univ_eq_sum_range (f := fun t => rankedEcc (m + 1) t * (2 : ℚ)⁻¹),
          Finset.sum_mul]
  rw [hsum, ← pathValue_eq_rankedSum (Nat.succ_pos m)]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  ring

/-- Equation (8) with K leaves, cap c, and diameter m + 1. The remainder term
vanishes automatically when K is divisible by c. -/
private theorem inverseIndex_canonical_eq_eight {m c K : ℕ} (hc : 0 < c) (hK : K ≤ m * c) :
    inverseIndex (canonicalGraph m c K) =
      inverseIndex (pathGraph (m + 2)) + K +
        attachmentCoeff c * ((K / c : ℕ) * (m + 1 : ℚ) - (((K / c + 1)^2 / 4 : ℕ) : ℚ)) +
        attachmentCoeff (K % c) * rankedEcc (m + 1) (K / c) := by
  rw [inverseIndex_canonical_eq_rankedScore, canonical_score_sum hc hK, inverseIndex_path,
    ← pathValue_eq_rankedSum (Nat.succ_pos m)]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  ring

/-- The endpoint-zero extension preserves the total number of attached leaves. -/
theorem sum_extend (counts : Fin m → ℕ) :
    (∑ i, extend counts i) = ∑ i, counts i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hLast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  have hInt (i : Fin m) : i.castSucc.succ = internal i := Fin.ext rfl
  simp [hLast, hInt]

private theorem card_canonicalGraph {m c K : ℕ} (hK : K ≤ m * c) :
    Fintype.card (Vertex (parts (extend (canonicalCounts m c K)))) = m + 2 + K := by
  rw [card_vertices, sum_extend]
  have hsum : (∑ i, canonicalCounts m c K i) = ∑ i : Fin m, canonical c K i := by
    apply Fintype.sum_equiv (alternatingOrder m).symm
    intro i
    rfl
  rw [hsum, Poklukar.Allocation.canonical_sum c K hK]

private theorem degree_internal (counts : Fin m → ℕ) (i : Fin m) :
    (Graph (extend counts)).degree (root (extend counts) (internal i)) = 2 + counts i := by
  rw [degree_root, extend_internal, path_degree_internal _ (by simp [internal]) (by simp [internal])]

/-- A caterpillar with empty endpoint fibers has maximum degree `c + 2`
exactly when its internal leaf counts are bounded by `c` and attain it. -/
theorem maxDegree_extend_iff (counts : Fin m → ℕ) {c : ℕ} :
    (Graph (extend counts)).maxDegree = c + 2 ↔
      (∀ i, counts i ≤ c) ∧ ∃ i, counts i = c := by
  have degree_cases (v : Vertex (parts (extend counts))) :
      (Graph (extend counts)).degree v = 1 ∨
        ∃ i, (Graph (extend counts)).degree v = 2 + counts i := by
    obtain ⟨j, r⟩ := v
    refine Fin.cases ?_ (fun t => ?_) r
    · change (Graph (extend counts)).degree (root (extend counts) j) = 1 ∨ _
      refine Fin.cases ?_ (Fin.lastCases ?_ (fun i => ?_)) j
      · left
        rw [degree_root, extend_zero, path_degree_zero (Nat.succ_pos m), Nat.add_zero]
      · left
        change (Graph (extend counts)).degree (root (extend counts) (Fin.last (m + 1))) = 1
        rw [degree_root, extend_last, path_degree_last (Nat.succ_pos m), Nat.add_zero]
      · exact Or.inr ⟨i, degree_internal counts i⟩
    · exact Or.inl (degree_leaf _ j t)
  constructor
  · intro hd
    refine ⟨fun i => ?_, ?_⟩
    · have hi := (Graph (extend counts)).degree_le_maxDegree (root (extend counts) (internal i))
      rw [degree_internal, hd] at hi
      omega
    · let : Nonempty (Vertex (parts (extend counts))) := ⟨root (extend counts) 0⟩
      obtain ⟨v, hv⟩ := (Graph (extend counts)).exists_maximal_degree_vertex
      rw [hd] at hv
      rcases degree_cases v with h | ⟨i, hi⟩
      · omega
      · exact ⟨i, by omega⟩
  · rintro ⟨hcap, i, hi⟩
    apply le_antisymm
    · apply maxDegree_le_of_forall_degree_le
      intro v
      rcases degree_cases v with h | ⟨j, hj⟩
      · omega
      · have := hcap j
        omega
    · have h := (Graph (extend counts)).degree_le_maxDegree (root (extend counts) (internal i))
      rw [degree_internal, hi] at h
      omega

/-- The capacity constraints realize a tree of the prescribed order, exact maximum degree
and diameter. The diameter is m + 1, so the order is m + 2 + K. -/
private theorem canonical_realization {m c K : ℕ} (hc : 0 < c) (hfull : c ≤ K) (hK : K ≤ m * c) :
    (canonicalGraph m c K).IsTree ∧
      Fintype.card (Vertex (parts (extend (canonicalCounts m c K)))) = m + 2 + K ∧
      (canonicalGraph m c K).maxDegree = c + 2 ∧ (canonicalGraph m c K).diam = m + 1 := by
  have hm : 0 < m := by
    by_contra! hz
    have : m = 0 := by omega
    subst m
    simp at hK
    omega
  obtain ⟨t, ht⟩ := Poklukar.Allocation.canonical_attains_cap (m := m) hm hfull
  exact ⟨isTree _, card_canonicalGraph hK,
    (maxDegree_extend_iff _).mpr ⟨fun i => Poklukar.Allocation.canonical_le_cap c K _,
      ⟨alternatingOrder m t, by simpa [canonicalCounts] using ht⟩⟩,
    diameter _ (extend_zero _) (extend_last _)⟩

/-- Clearing the ceiling in (4) gives the left inequality, with diameter m + 1
and maximum degree c + 2. These bounds are exactly the attachment capacities. -/
theorem feasible_iff_capacity {n m c : ℕ} (hc : 0 < c) :
    n + c - 1 ≤ (c + 1) * (m + 1) ∧ m + 1 ≤ n - c - 1 ↔
      c ≤ n - (m + 2) ∧ n - (m + 2) ≤ m * c := by
  have hmul : (c + 1) * (m + 1) = m * c + m + c + 1 := by ring
  rw [hmul]
  omega

/-- The rational score as a function of order, leaf cap and diameter, with
the path contribution expanded using equation (7). -/
def publishedScore (n c D : ℕ) : ℚ :=
  let K := n - D - 1
  let q := K / c
  let r := K % c
  3 * (D : ℚ)^2 / 8 + (D : ℚ) / 2 + n - 1 + (D % 2 : ℕ) / (8 : ℚ) +
    attachmentCoeff c * ((q : ℚ) * D - ((q + 1)^2 / 4 : ℕ)) +
    attachmentCoeff r * rankedEcc D q

/-- The canonical graph at every diameter in (4) has the published score. -/
private theorem inverseIndex_canonical_eq_published {n m c : ℕ} (hc : 0 < c)
    (hlower : n + c - 1 ≤ (c + 1) * (m + 1)) (hupper : m + 1 ≤ n - c - 1) :
    inverseIndex (canonicalGraph m c (n - (m + 2))) = publishedScore n c (m + 1) := by
  have hK := ((feasible_iff_capacity hc).mp ⟨hlower, hupper⟩).2
  have hn : m + 2 ≤ n := by omega
  have hdiff : n - (m + 1) - 1 = n - (m + 2) := by omega
  rw [inverseIndex_canonical_eq_eight hc hK, inverseIndex_path, pathValue, publishedScore, hdiff,
    Nat.cast_sub hn]
  push_cast
  ring

/-- With the paper's feasible diameter bounds, the graph realizes order n exactly. -/
private theorem canonical_realization_of_order {n m c : ℕ} (hc : 0 < c)
    (hlower : n + c - 1 ≤ (c + 1) * (m + 1)) (hupper : m + 1 ≤ n - c - 1) :
    (canonicalGraph m c (n - (m + 2))).IsTree ∧
      Fintype.card (Vertex (parts (extend (canonicalCounts m c (n - (m + 2)))))) = n ∧
      (canonicalGraph m c (n - (m + 2))).maxDegree = c + 2 ∧
      (canonicalGraph m c (n - (m + 2))).diam = m + 1 := by
  obtain ⟨hfull, hK⟩ := (feasible_iff_capacity hc).mp ⟨hlower, hupper⟩
  obtain ⟨ht, hn, hdeg, hdiam⟩ := canonical_realization hc hfull hK
  exact ⟨ht, hn.trans (by omega), hdeg, hdiam⟩

/-- Equation (4), with c = Δ − 2 and a natural diameter. -/
def FeasibleDiameter (n c D : ℕ) : Prop :=
  ⌈((n + c - 1 : ℕ) : ℚ) / ((c + 1 : ℕ) : ℚ)⌉ ≤ (D : ℤ) ∧ D ≤ n - c - 1

theorem feasibleDiameter_iff (n c D : ℕ) :
    FeasibleDiameter n c D ↔ n + c - 1 ≤ (c + 1) * D ∧ D ≤ n - c - 1 := by
  unfold FeasibleDiameter
  rw [Int.ceil_le, div_le_iff₀ (by positivity : (0 : ℚ) < ((c + 1 : ℕ) : ℚ))]
  simp only [Int.cast_natCast, ← Nat.cast_mul, Nat.cast_le, mul_comm D]

/-- Definition 4.1 with the three parameters n, c = Δ − 2, and D. -/
abbrev canonicalCaterpillar (n c D : ℕ) := canonicalGraph (D - 1) c (n - D - 1)

/-- At every feasible diameter the canonical caterpillar realizes the requested
parameters and its inverse index equals the closed expression from (7)–(8). -/
theorem canonical_at_feasible_diameter {n c D : ℕ} (hc : 0 < c) (hn : c + 3 ≤ n)
    (hD : FeasibleDiameter n c D) :
    (canonicalCaterpillar n c D).IsTree ∧
      Fintype.card (Vertex (parts (extend (canonicalCounts (D - 1) c (n - D - 1))))) = n ∧
      (canonicalCaterpillar n c D).maxDegree = c + 2 ∧
      (canonicalCaterpillar n c D).diam = D ∧
      inverseIndex (canonicalCaterpillar n c D) = publishedScore n c D := by
  obtain ⟨hlo, hhi⟩ := (feasibleDiameter_iff n c D).mp hD
  have hpos : D ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hlo
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hdiff : n - (m + 1) - 1 = n - (m + 2) := by omega
  -- Use the graph and carrier at the successor diameter before applying the capacity theorems.
  unfold canonicalCaterpillar
  simp only [Nat.succ_sub_one]
  rw [show n - m.succ - 1 = n - (m + 2) from hdiff]
  obtain ⟨ht, hv, hd, hdiam⟩ := canonical_realization_of_order hc hlo hhi
  exact ⟨ht, hv, hd, hdiam, inverseIndex_canonical_eq_published hc hlo hhi⟩

end

end Poklukar.Caterpillar
