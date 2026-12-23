/- GID: D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Independence-polynomial comparison along pendant-arm transfers and spanning trees. -/

import D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
import D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion
import D5.S3.Combinatorics.Graph.LinearForests.TwoPathConcentration

/-! Path recurrences, pendant-arm transfer, and the spanning-tree comparison. -/

set_option autoImplicit false

open scoped Classical
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
open D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion

namespace D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialPathBound

namespace PendantArmIdentity

variable {R : Type*} [CommRing R]

/-- The shifted path recurrence. Index `n + 1` represents `P_n`, and index zero
represents the empty factor `P_{-1} = 1`. -/
def pathValue (x : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => pathValue x (n + 1) + x * pathValue x n

@[simp] theorem pathValue_zero (x : R) : pathValue x 0 = 1 := rfl
@[simp] theorem pathValue_one (x : R) : pathValue x 1 = 1 := rfl

theorem pathValue_recurrence (x : R) (n : ℕ) :
    pathValue x (n + 2) = pathValue x (n + 1) + x * pathValue x n := rfl

/-- The scalar expression obtained by splitting on whether the common root
is excluded or included. The shorter arm can have length zero. -/
def armEval (x A C : R) (a b : ℕ) : R :=
  A * (pathValue x (a + 1) * pathValue x (b + 1)) +
    x * C * (pathValue x a * pathValue x b)

/-- Increasing both indices by one multiplies the difference of products by
`-x`. At `k = 0` the difference is `x * pathValue x d`. -/
private theorem pathValue_det (x : R) (d k : ℕ) :
    pathValue x (d + k + 2) * pathValue x k -
      pathValue x (d + k + 1) * pathValue x (k + 1) =
        (-x) ^ k * (x * pathValue x d) := by
  induction k with
  | zero =>
    simp [pathValue_recurrence x d]
  | succ k ih =>
    change pathValue x ((d + k + 1) + 2) * pathValue x (k + 1) -
      pathValue x (d + k + 2) * pathValue x (k + 2) =
        (-x) ^ (k + 1) * (x * pathValue x d)
    rw [pathValue_recurrence x (d + k + 1), pathValue_recurrence x k, pow_succ]
    calc
      _ = -x * (pathValue x (d + k + 2) * pathValue x k -
          pathValue x (d + k + 1) * pathValue x (k + 1)) := by ring
      _ = _ := by
        rw [ih]
        ring

/-- Move one tip from the length-`b` arm to the length-`a` arm.
The factor `pathValue x (a - b)` represents `P_{a-b-1}`. -/
theorem one_tip_move (x A C : R) {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    armEval x A C (a + 1) (b - 1) - armEval x A C a b =
      x ^ 2 * (-x) ^ (b - 1) * pathValue x (a - b) * (C - A) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = k + 1 := ⟨b - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = d + k + 1 := ⟨a - (k + 1), by omega⟩
  have hgap : d + k + 1 - (k + 1) = d := by omega
  change armEval x A C (d + k + 2) k - armEval x A C (d + k + 1) (k + 1) =
    x ^ 2 * (-x) ^ k * pathValue x (d + k + 1 - (k + 1)) * (C - A)
  rw [hgap]
  calc
    _ = A * (pathValue x (d + (k + 1) + 2) * pathValue x (k + 1) -
        pathValue x (d + (k + 1) + 1) * pathValue x (k + 2)) +
        x * C * (pathValue x (d + k + 2) * pathValue x k -
          pathValue x (d + k + 1) * pathValue x (k + 1)) := by
      unfold armEval
      ring
    _ = _ := by
      rw [pathValue_det x d (k + 1), pathValue_det x d k, pow_succ]
      ring

/-- At nonpositive real activity the move increases the evaluation whenever
the residual path factor is nonnegative and the root-included weight dominates. -/
theorem armEval_le_one_tip_move {x A C : ℝ} {a b : ℕ}
    (hb : 1 ≤ b) (hab : b ≤ a) (hx : x ≤ 0)
    (hpath : 0 ≤ pathValue x (a - b)) (hAC : A ≤ C) :
    armEval x A C a b ≤ armEval x A C (a + 1) (b - 1) := by
  apply sub_nonneg.mp
  rw [one_tip_move x A C hb hab]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg x) (pow_nonneg (neg_nonneg.mpr hx) _)) hpath)
    (sub_nonneg.mpr hAC)

end PendantArmIdentity

namespace PathPartition

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open PendantArmIdentity (pathValue pathValue_recurrence)

/-- Transport the weighted partition across an adjacency-preserving and
adjacency-reflecting embedding, on the image of the given vertex domain. -/
theorem partition_map_embedding {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [CommSemiring R] (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α ↪ β) (hf : ∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v)
    (V : Finset α) (w : β → R) :
    partition H (V.map f) w = partition G V (fun u => w (f u)) := by
  have hind (S : Finset α) :
      H.IsIndepSet (S.map f : Set β) ↔ G.IsIndepSet (S : Set α) := by
    constructor
    · intro h u hu v hv hne hadj
      exact h (mem_map_of_mem f hu) (mem_map_of_mem f hv)
        (fun he => hne (f.injective he)) ((hf u v).mpr hadj)
    · intro h u hu v hv hne hadj
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
      exact h ha hb (fun he => hne (congrArg f he)) ((hf a b).mp hadj)
  have hconfig : configurations H (V.map f) =
      (configurations G V).map (Finset.mapEmbedding f).toEmbedding := by
    ext T
    simp only [configurations, mem_filter, mem_powerset, mem_map, Finset.mapEmbedding_apply,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hsub, hT⟩
      obtain ⟨S, hS, rfl⟩ := subset_map_iff.mp hsub
      exact ⟨S, ⟨hS, (hind S).mp hT⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hT⟩, rfl⟩
      exact ⟨map_subset_map.mpr hS, (hind S).mpr hT⟩
  simp only [partition, hconfig, Finset.sum_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, Finset.prod_map]

theorem independenceEval_eq_partition {V : Type*} [d : DecidableEq V]
    (G : SimpleGraph V) [a : DecidableRel G.Adj] (U : Finset V) (x : ℝ) :
    independenceEval G U x = partition G U (fun _ => x) := by
  have hd : d = Classical.decEq V := Subsingleton.elim _ _
  have ha : a = fun u v => Classical.propDecidable (G.Adj u v) := Subsingleton.elim _ _
  subst d
  subst a
  rfl

private theorem mem_path_prefix {m n : ℕ} (h : m ≤ n) (i : Fin n) :
    i ∈ (univ : Finset (Fin m)).map (Fin.castLEEmb h) ↔ i.val < m := by
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.isLt
  · intro hi
    exact mem_map.mpr ⟨⟨i.val, hi⟩, mem_univ _, Fin.ext rfl⟩

private theorem erase_last_eq_prefix (n : ℕ) :
    (univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)) =
      (univ : Finset (Fin (n + 1))).map (Fin.castLEEmb (Nat.le_succ (n + 1))) := by
  ext i
  simp only [mem_erase, mem_univ, and_true, mem_path_prefix, ne_eq, Fin.ext_iff, Fin.val_last]
  have := i.isLt
  omega

private theorem closedComplement_last_eq_prefix (n : ℕ) :
    closedComplement (pathGraph (n + 2)) univ (Fin.last (n + 1)) =
      (univ : Finset (Fin n)).map (Fin.castLEEmb (show n ≤ n + 2 by omega)) := by
  ext i
  simp only [closedComplement, mem_filter, mem_erase, mem_univ, and_true, mem_path_prefix,
    pathGraph_adj, ne_eq, Fin.ext_iff, Fin.val_last]
  have := i.isLt
  omega

private theorem partition_path_prefix {R : Type*} [CommSemiring R] {m n : ℕ}
    (h : m ≤ n) (x : R) :
    partition (pathGraph n) (univ.map (Fin.castLEEmb h)) (fun _ => x) =
      partition (pathGraph m) univ (fun _ => x) :=
  partition_map_embedding (pathGraph m) (pathGraph n) (Fin.castLEEmb h)
    (fun _ _ => by simp only [pathGraph_adj, Fin.coe_castLEEmb, Fin.val_castLE])
    univ (fun _ => x)

theorem independenceEval_path_zero (x : ℝ) :
    independenceEval (pathGraph 0) univ x = 1 := by
  rw [independenceEval_eq_partition, univ_eq_empty]
  exact partition_empty _ _

theorem independenceEval_path_one (x : ℝ) :
    independenceEval (pathGraph 1) univ x = 1 + x := by
  rw [univ_unique]
  exact independenceEval_singleton (pathGraph 1) 0 x

/-- Deleting the last vertex leaves a path on `n + 1` vertices. Including
that vertex also removes its sole neighbor, leaving a path on `n` vertices. -/
theorem independenceEval_path_recurrence (n : ℕ) (x : ℝ) :
    independenceEval (pathGraph (n + 2)) univ x =
      independenceEval (pathGraph (n + 1)) univ x + x * independenceEval (pathGraph n) univ x := by
  simp only [independenceEval_eq_partition]
  rw [partition_delete _ _ (Fin.last (n + 1)) (mem_univ _),
    erase_last_eq_prefix, closedComplement_last_eq_prefix, partition_path_prefix,
    partition_path_prefix]

/-- The graph partition agrees with the shifted scalar recurrence at every real activity. -/
theorem independenceEval_path (n : ℕ) (x : ℝ) :
    independenceEval (pathGraph n) univ x = pathValue x (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [independenceEval_path_zero, PendantArmIdentity.pathValue_one]
  | one =>
    rw [independenceEval_path_one, pathValue_recurrence x 0]
    simp
  | more n ih₀ ih₁ =>
    rw [independenceEval_path_recurrence, ih₀, ih₁, pathValue_recurrence x (n + 1)]

end PathPartition

namespace ArmFactorization

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open D5.S3.StatisticalMechanics.HardCore.PartitionRelabeling (partition_relabel)
open D5.S3.Combinatorics.Graph.LinearForests.TwoPathConcentration (partition_sum)
open PendantArmIdentity (armEval pathValue)

open D5.S3.Combinatorics.Graph.LinearForests.TwoPathConcentration (partition_subtype)
open PathPartition (independenceEval_eq_partition)

/-- Transport the partition to the three factors and evaluate both paths. -/
theorem partition_of_path_sum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (K : Finset W) (m n : ℕ)
    (e : ((pathGraph m ⊕g pathGraph n) ⊕g H.induce (K : Set W)) ≃g
      G.induce (S : Set V)) (x : ℝ) :
    partition G S (fun _ => x) =
      (pathValue x (m + 1) * pathValue x (n + 1)) * partition H K (fun _ => x) := by
  have h := partition_relabel _ _ e.toEquiv (fun i j => e.map_rel_iff)
    univ (fun _ => x)
  rw [image_univ_equiv, partition_subtype G S (fun _ => x)] at h
  rw [h, ← Finset.univ_disjSum_univ, partition_sum, ← Finset.univ_disjSum_univ,
    partition_sum, partition_subtype H K (fun _ => x)]
  have hp (k : ℕ) : partition (pathGraph k) univ (fun _ => x) = pathValue x (k + 1) := by
    have hEq : (inferInstance : DecidableEq (Fin k)) = Classical.decEq (Fin k) :=
      Subsingleton.elim _ _
    have hAdj : (inferInstance : DecidableRel (pathGraph k).Adj) =
        (fun u v => Classical.propDecidable ((pathGraph k).Adj u v)) :=
      Subsingleton.elim _ _
    refine (congrArg₂ (fun d a => @partition (Fin k) ℝ d (pathGraph k) a _
      univ (fun _ => x)) hEq hAdj).trans ?_
    exact (@independenceEval_eq_partition (Fin k) (Classical.decEq (Fin k))
      (pathGraph k) (fun u v => Classical.propDecidable ((pathGraph k).Adj u v))
      univ x).symm.trans (PathPartition.independenceEval_path k x)
  rw [hp, hp]

private theorem pathValue_tail (x : ℝ) (k : ℕ) :
    pathValue x ((k - 1) + 1) = pathValue x k := by
  cases k <;> simp

/-- Splitting at the root keeps both full arms when it is excluded and
keeps their truncated tails when it is included. -/
theorem independenceEval_eq_armEval {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (D E : Finset W) (a b : ℕ)
    (deleteIso : ((pathGraph a ⊕g pathGraph b) ⊕g H.induce (D : Set W)) ≃g
      G.induce ((univ.erase v : Finset V) : Set V))
    (closedIso : ((pathGraph (a - 1) ⊕g pathGraph (b - 1)) ⊕g H.induce (E : Set W)) ≃g
      G.induce ((closedComplement G univ v : Finset V) : Set V))
    (x : ℝ) :
    independenceEval G univ x = armEval x (independenceEval H D x) (independenceEval H E x) a b := by
  unfold independenceEval
  rw [partition_delete G univ v (mem_univ _), partition_of_path_sum G H _ D a b deleteIso x,
    partition_of_path_sum G H _ E (a - 1) (b - 1) closedIso x, pathValue_tail, pathValue_tail]
  unfold armEval
  ring

/-- The four isomorphisms give the same core evaluations before and after
the one-tip move, including when the shorter arm disappears. -/
theorem independenceEval_arm_move {V W : Type*} [Fintype V]
    (T U : SimpleGraph V) (H : SimpleGraph W) (v : V) (D E : Finset W) (a b : ℕ)
    (deleteBefore : ((pathGraph a ⊕g pathGraph b) ⊕g H.induce (D : Set W)) ≃g
      T.induce ((univ.erase v : Finset V) : Set V))
    (closedBefore : ((pathGraph (a - 1) ⊕g pathGraph (b - 1)) ⊕g H.induce (E : Set W)) ≃g
      T.induce ((closedComplement T univ v : Finset V) : Set V))
    (deleteAfter : ((pathGraph (a + 1) ⊕g pathGraph (b - 1)) ⊕g H.induce (D : Set W)) ≃g
      U.induce ((univ.erase v : Finset V) : Set V))
    (closedAfter : ((pathGraph a ⊕g pathGraph ((b - 1) - 1)) ⊕g H.induce (E : Set W)) ≃g
      U.induce ((closedComplement U univ v : Finset V) : Set V))
    (x : ℝ) :
    independenceEval T univ x = armEval x (independenceEval H D x) (independenceEval H E x) a b ∧
    independenceEval U univ x =
      armEval x (independenceEval H D x) (independenceEval H E x) (a + 1) (b - 1) := by
  exact ⟨independenceEval_eq_armEval T H v D E a b deleteBefore closedBefore x,
    independenceEval_eq_armEval U H v D E (a + 1) (b - 1) deleteAfter
      (by simpa using closedAfter) x⟩

end ArmFactorization

namespace PathFactorNonnegative

open SimpleGraph OmegaMath.TreeGraft
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval independenceEval_le_of_subset)
open PendantArmIdentity (pathValue pathValue_zero)

/-- The residual scalar factor is nonnegative when all induced evaluations of the tree are. -/
theorem pathValue_sub_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} {a b : ℕ} (X : PendantArm T v a)
    (hT : T.IsTree) (hab : b ≤ a) {x : ℝ}
    (hnonneg : ∀ S : Finset V, 0 ≤ independenceEval T S x) :
    0 ≤ pathValue x (a - b) := by
  by_cases heq : a = b
  · rw [heq, Nat.sub_self, pathValue_zero]
    exact zero_le_one
  let n := a - b - 1
  have hn : n + 1 = a - b := by dsimp [n]; omega
  let prefixIndex : Fin n ↪ Fin (a + 1) := Fin.castLEEmb (by dsimp [n]; omega)
  let f : Fin n ↪ V := ⟨fun i => X.path (prefixIndex i), X.injective.comp prefixIndex.injective⟩
  have hf (i j : Fin n) : T.Adj (f i) (f j) ↔ (pathGraph n).Adj i j := by
    rw [pathGraph_adj]
    constructor
    · intro h
      change T.Adj (X.path (prefixIndex i)) (X.path (prefixIndex j)) at h
      have hd := tree_dist_of_pathHom hT X.path X.injective (prefixIndex i) (prefixIndex j)
      rw [dist_eq_one_iff_adj.mpr h] at hd
      change 1 = max i.val j.val - min i.val j.val at hd
      omega
    · intro h
      apply X.path.map_rel
      rw [pathGraph_adj]
      exact h
  have hEval : independenceEval T (Finset.univ.map f) x =
      independenceEval (pathGraph n) Finset.univ x :=
    @PathPartition.partition_map_embedding (Fin n) V ℝ
      (Classical.decEq _) (Classical.decEq _) _ (pathGraph n) T
      (fun _ _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)
      f hf Finset.univ (fun _ => x)
  rw [← hn, ← PathPartition.independenceEval_path, ← hEval]
  exact hnonneg _

/-- At nonpositive activity, deleting the root's neighbors from the root-deleted
core increases its evaluation under induced nonnegativity. -/
theorem core_eval_le_closedCore_eval {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} {a b : ℕ}
    (X : PendantArm T v a) (Y : PendantArm T v b) {x : ℝ} (hx : x ≤ 0)
    (hnonneg : ∀ S : Finset V, 0 ≤ independenceEval T S x) :
    independenceEval T (PendantDeletionIso.core X Y) x ≤
      independenceEval T (PendantClosedDeletionIso.closedCore X Y) x :=
  independenceEval_le_of_subset T (Finset.filter_subset _ _) hx (fun S _ => hnonneg S)

end PathFactorNonnegative

namespace LowerComposition

open Set
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)

variable {V : Type*} [Fintype V]

/- A transfer is checked on the interval anchored at the starting graph's
   greatest root.  The inequality is deliberately an explicit field of the
   relation, so a tree move cannot be used without its local estimate. -/
def TreeTransfer (r₀ : ℝ) (G H : SimpleGraph V) : Prop :=
  ∀ x ∈ Icc r₀ 0, independenceEval G Finset.univ x ≤
    independenceEval H Finset.univ x

theorem greatest_root_le_of_treeTransfer
    (G H : SimpleGraph V) {rG rH : ℝ}
    (_hrootG : IsGreatest {x : ℝ | independenceEval G Finset.univ x = 0} rG)
    (hrootH : IsGreatest {x : ℝ | independenceEval H Finset.univ x = 0} rH)
    (hrH : rH ≤ 0)
    (hposG : ∀ x ∈ Ioc rG 0,
      0 < independenceEval G Finset.univ x)
    (htransfer : ∀ x ∈ Icc rG 0,
      independenceEval G Finset.univ x ≤ independenceEval H Finset.univ x) :
    rH ≤ rG := by
  by_contra hnot
  have hlt : rG < rH := lt_of_not_ge hnot
  have hinterval : rH ∈ Icc rG 0 := ⟨hlt.le, hrH⟩
  have hpositive : 0 < independenceEval G Finset.univ rH :=
    hposG rH ⟨hlt, hrH⟩
  have hle := htransfer rH hinterval
  have hzero : independenceEval H Finset.univ rH = 0 := hrootH.1
  rw [hzero] at hle
  exact (not_lt_of_ge hle) hpositive

theorem greatest_root_le_of_treeTransfer_on_root_interval
    (G H : SimpleGraph V) {rG rH : ℝ}
    (hrootG : IsGreatest {x : ℝ | independenceEval G Finset.univ x = 0} rG)
    (hrootH : IsGreatest {x : ℝ | independenceEval H Finset.univ x = 0} rH)
    (hrH : rH ≤ 0)
    (hposG : ∀ x ∈ Ioc rG 0,
      0 < independenceEval G Finset.univ x)
    (htransfer : TreeTransfer rG G H) :
    rH ≤ rG :=
  greatest_root_le_of_treeTransfer G H hrootG hrootH hrH hposG htransfer

/- The transitive closure is the successive tree-transfer path. -/
theorem pointwise_compare_of_treeTransfer_chain
    (r₀ : ℝ) (G H : SimpleGraph V)
    (hchain : Relation.TransGen (TreeTransfer r₀) G H)
    {x : ℝ} (hx : x ∈ Icc r₀ 0) :
    independenceEval G Finset.univ x ≤ independenceEval H Finset.univ x := by
  induction hchain with
  | single hstep => exact hstep x hx
  | tail hchain hstep ih =>
      exact ih.trans (hstep x hx)

theorem pointwise_compare_of_treeTransfer_chain_root_interval
    (r₀ : ℝ) (G H : SimpleGraph V)
    (hchain : Relation.TransGen (TreeTransfer r₀) G H)
    {x : ℝ} (hx : x ∈ Icc r₀ 0) :
    independenceEval G Finset.univ x ≤ independenceEval H Finset.univ x :=
  pointwise_compare_of_treeTransfer_chain r₀ G H hchain hx

end LowerComposition

namespace SpanningLowerBridge

open Finset Set SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
open LowerComposition
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion (closedComplement)

open D5.S3.Combinatorics.Graph.LinearForests.FiniteForestCatalan (partition_add_edge)

variable {V : Type*} [Fintype V]

private theorem independenceEval_add_edge (G : SimpleGraph V) (U : Finset V) (u v : V)
    (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) (hn : ¬ G.Adj u v) (x : ℝ) :
    independenceEval G U x = independenceEval (G ⊔ edge u v) U x +
      x ^ 2 * independenceEval G (closedComplement G U u ∩ closedComplement G U v) x := by
  have h := @partition_add_edge V ℝ (Classical.decEq V) _
    G (fun a b => Classical.propDecidable (G.Adj a b)) U u v hu hv hne hn (fun _ => x)
  have hAdj : (SimpleGraph.Sup.adjDecidable V G (edge u v) :
      DecidableRel (G ⊔ edge u v).Adj) =
      (fun a b => Classical.propDecidable ((G ⊔ edge u v).Adj a b)) :=
    Subsingleton.elim _ _
  rw [hAdj] at h
  simpa only [independenceEval, pow_two] using h

private theorem independenceEval_iso {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : ℝ) :
    independenceEval G univ x = independenceEval H univ x := by
  simpa only [independenceEval, Finset.map_univ_equiv] using
    (PathPartition.partition_map_embedding G H e.toEquiv.toEmbedding
      (fun _ _ => e.map_rel_iff) univ (fun _ => x)).symm

/-- A connected graph is bounded above by the path of the same order on its
inclusive greatest-root interval. The step relation can be instantiated by
`RootedM1` at a fixed vertex using `RootedM1.reaches_path` for reachability. -/
theorem connected_le_path_of_tree_steps [Nonempty V]
    (step : SimpleGraph V → SimpleGraph V → Prop)
    (reachesPath : ∀ T, T.IsTree →
      ∃ P, Relation.ReflTransGen step T P ∧ Nonempty (P ≃g pathGraph (Fintype.card V)))
    (stepTransfer : ∀ T U, step T U → ∀ r,
      IsGreatest {x : ℝ | independenceEval T univ x = 0} r → TreeTransfer r T U)
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ r ∈ Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | independenceEval G univ x = 0} r ∧
      ∀ x ∈ Icc r 0,
        independenceEval G univ x ≤ independenceEval (pathGraph (Fintype.card V)) univ x := by
  have hV : (univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨r, hr, hroot, hpos, _, hsubgraph⟩ :=
    exists_greatest_independence_root_subgraphs G hV independenceEval_add_edge
  have graphRoots (T : SimpleGraph V) : ∃ s : ℝ, s ≤ 0 ∧
      IsGreatest {x : ℝ | independenceEval T univ x = 0} s ∧
      (∀ x ∈ Ioc s 0, 0 < independenceEval T univ x) := by
    obtain ⟨s, hs, hgreatest, hpositive, _, _⟩ :=
      exists_greatest_independence_root T univ hV
    exact ⟨s, hs.2.le, hgreatest, hpositive univ Finset.Subset.rfl⟩
  choose root hrootData using graphRoots
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hTr : root T ≤ r := by
    by_contra! h
    have hpositive := hpos T hTG univ (root T) ⟨h, (hrootData T).1⟩
    exact hpositive.ne' (hrootData T).2.1.1
  have liftChain {U : SimpleGraph V} (chain : Relation.ReflTransGen step T U) :
      root U ≤ r ∧ Relation.ReflTransGen (TreeTransfer r) T U := by
    induction chain with
    | refl => exact ⟨hTr, .refl⟩
    | @tail A B _ hAB ih =>
      have htransfer := stepTransfer A B hAB (root A) (hrootData A).2.1
      have hBA := greatest_root_le_of_treeTransfer_on_root_interval A B
        (hrootData A).2.1 (hrootData B).2.1 (hrootData B).1 (hrootData A).2.2 htransfer
      exact ⟨hBA.trans ih.1, ih.2.tail (fun x hx => htransfer x ⟨ih.1.trans hx.1, hx.2⟩)⟩
  obtain ⟨P, chain, ⟨e⟩⟩ := reachesPath T hT
  refine ⟨r, hr, hroot, fun x hx => (hsubgraph T hTG univ x hx).trans ?_⟩
  rw [← independenceEval_iso e x]
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (liftChain chain).2 with heq | hchain
  · rw [heq]
  · exact pointwise_compare_of_treeTransfer_chain_root_interval r T P hchain hx

end SpanningLowerBridge

end D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialPathBound
