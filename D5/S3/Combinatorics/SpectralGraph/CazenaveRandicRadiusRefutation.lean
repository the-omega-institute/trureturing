/- GID: D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.claim; result=D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.result; claim=D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.claim
   digest: A depth-four 27-ary tree refutes Cazenave Table 1 row 39. -/

import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
The word tree gives the same labeled counterexample for both radius conjectures.
Its unordered leaf edges already violate the Randić bound.
-/

open Matrix Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation

open CazenaveRandicSpectralBound (adjEig)

/-! The vertices are words of length at most four over Fin 27. -/

private abbrev Letter := Fin 27
private abbrev Vertex := Σ d : Fin 5, Fin d.val → Letter

private abbrev depth (v : Vertex) : ℕ := v.1.val
private def root : Vertex := ⟨0, Fin.elim0⟩

private instance : Nonempty Vertex := ⟨root⟩

private theorem vertex_ext {v w : Vertex} (h : depth v = depth w)
    (hw : ∀ i : Fin (depth v), v.2 i = w.2 (Fin.cast h i)) : v = w := by
  obtain ⟨⟨d, hd⟩, f⟩ := v
  obtain ⟨⟨e, he⟩, g⟩ := w
  change d = e at h
  subst e
  congr
  funext i
  exact hw i

private theorem eq_root_of_depth_zero {v : Vertex} (h : depth v = 0) : v = root := by
  apply vertex_ext h
  intro i
  exact Fin.elim0 (Fin.cast h i)

private def parent (v : Vertex) : Vertex :=
  ⟨⟨depth v - 1, by have := v.1.isLt; unfold depth; omega⟩,
   fun i => v.2 ⟨i.val, by have hi := i.isLt; change i.val < depth v - 1 at hi; change i.val < depth v; omega⟩⟩

@[simp] private theorem depth_parent (v : Vertex) : depth (parent v) = depth v - 1 := rfl

private def child (v : Vertex) (h : depth v < 4) (a : Letter) : Vertex :=
  ⟨⟨depth v + 1, by omega⟩, Fin.snoc v.2 a⟩

@[simp] private theorem depth_child (v : Vertex) (h : depth v < 4) (a : Letter) :
    depth (child v h a) = depth v + 1 := rfl

private theorem parent_child (v : Vertex) (h : depth v < 4) (a : Letter) :
    parent (child v h a) = v := by
  apply vertex_ext (by simp)
  intro i
  let j : Fin (depth v) := Fin.cast (by simp) i
  change Fin.snoc (α := fun _ => Letter) v.2 a j.castSucc = v.2 j
  exact Fin.snoc_castSucc (α := fun _ => Letter) (p := v.2) (x := a) (i := j)

private abbrev IsParent (v w : Vertex) : Prop := 0 < depth w ∧ parent w = v

private def tree : SimpleGraph Vertex where
  Adj v w := IsParent v w ∨ IsParent w v
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro v hv
    have ⟨hp, he⟩ := hv.elim id id
    have h := congrArg depth he
    simp only [depth_parent] at h
    omega⟩

private instance treeDecidableAdj : DecidableRel tree.Adj :=
  fun v w => inferInstanceAs (Decidable
    ((0 < depth w ∧ parent w = v) ∨ (0 < depth v ∧ parent v = w)))

private theorem child_adj (v : Vertex) (h : depth v < 4) (a : Letter) :
    tree.Adj v (child v h a) := Or.inl ⟨by simp, parent_child v h a⟩

private theorem parent_adj (v : Vertex) (h : 0 < depth v) :
    tree.Adj (parent v) v := Or.inl ⟨h, rfl⟩

private def rootWalk (v : Vertex) : tree.Walk root v :=
  if h : depth v = 0 then eq_root_of_depth_zero h ▸ SimpleGraph.Walk.nil
  else (rootWalk (parent v)).concat (parent_adj v (Nat.pos_of_ne_zero h))
termination_by depth v
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide)

private theorem rootWalk_length (v : Vertex) : (rootWalk v).length = depth v := by
  rw [rootWalk]
  split
  · next h =>
    have he := eq_root_of_depth_zero h
    subst v
    rfl
  · next h =>
    rw [SimpleGraph.Walk.length_concat, rootWalk_length, depth_parent]
    omega
termination_by depth v
decreasing_by
  simp_wf
  change 0 < depth v
  exact Nat.pos_of_ne_zero (by assumption)

private theorem tree_connected : tree.Connected := by
  exact ⟨fun v w => ⟨(rootWalk v).reverse.append (rootWalk w)⟩⟩

private theorem card_vertex : Fintype.card Vertex = 551881 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi_const, Fintype.card_fin]
  simp [Fin.sum_univ_succ]

/-! Neighbors split into the children and the parent. -/

private theorem depth_le_four (v : Vertex) : depth v ≤ 4 := by
  have h := v.1.isLt
  exact Nat.le_of_lt_succ h

private theorem IsParent.depth_eq {v w : Vertex} (h : IsParent v w) :
    depth w = depth v + 1 := by
  have he := congrArg depth h.2
  simp only [depth_parent] at he
  have hp := h.1
  omega

private def lastLetter (v : Vertex) (h : 0 < depth v) : Letter :=
  v.2 ⟨depth v - 1, Nat.sub_lt h (by decide)⟩

private theorem child_last (v : Vertex) (h : depth v < 4) (a : Letter) :
    lastLetter (child v h a) (by simp) = a := by
  change Fin.snoc (α := fun _ => Letter) v.2 a ⟨(depth v + 1) - 1, _⟩ = a
  exact Fin.snoc_last (α := fun _ => Letter) (p := v.2) (x := a)

private theorem child_injective (v : Vertex) (h : depth v < 4) : Function.Injective (child v h) := by
  intro a b hab
  let readLast (w : Vertex) : Letter := if d : 0 < depth w then lastLetter w d else 0
  have eq := congrArg readLast hab
  have ha : 0 < depth (child v h a) := Nat.succ_pos _
  have hb : 0 < depth (child v h b) := Nat.succ_pos _
  simpa only [readLast, dite_eq_left ha, dite_eq_left hb, child_last] using eq

private theorem IsParent.eq_child {v w : Vertex} (h : IsParent v w)
    (hv : depth v < 4) : child v hv (lastLetter w h.1) = w := by
  have hd := h.depth_eq
  have he := h.2
  subst v
  apply vertex_ext (by simp; omega)
  intro i
  change Fin.snoc (α := fun _ => Letter) (parent w).2 (lastLetter w h.1) i = _
  by_cases hi : i.val < depth (parent w)
  · let j : Fin (depth (parent w)) := ⟨i.val, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rw [← hj]
    calc
      _ = (parent w).2 j := Fin.snoc_castSucc (α := fun _ => Letter)
        (p := (parent w).2) (x := lastLetter w h.1) (i := j)
      _ = _ := rfl
  · have hj : i = Fin.last (depth (parent w)) := Fin.eq_last_of_not_lt hi
    rw [hj]
    calc
      _ = lastLetter w h.1 := Fin.snoc_last (α := fun _ => Letter)
        (p := (parent w).2) (x := lastLetter w h.1)
      _ = _ := rfl

private def childEmbedding (v : Vertex) (h : depth v < 4) : Letter ↪ Vertex :=
  ⟨child v h, child_injective v h⟩

private def children (v : Vertex) : Finset Vertex :=
  if h : depth v < 4 then univ.map (childEmbedding v h) else ∅

private def parents (v : Vertex) : Finset Vertex :=
  if 0 < depth v then {parent v} else ∅

private theorem mem_children {v w : Vertex} : w ∈ children v ↔ IsParent v w := by
  constructor
  · intro hw
    unfold children at hw
    split at hw
    · next h =>
      obtain ⟨a, _, rfl⟩ := mem_map.mp hw
      exact ⟨by simp [childEmbedding], parent_child v h a⟩
    · exact (notMem_empty _ hw).elim
  · intro h
    have hd := h.depth_eq
    have hw := depth_le_four w
    have hv : depth v < 4 := by omega
    rw [children, dite_eq_left hv]
    exact mem_map.mpr ⟨lastLetter w h.1, mem_univ _, h.eq_child hv⟩

private theorem mem_parents {v w : Vertex} : w ∈ parents v ↔ IsParent w v := by
  by_cases h : 0 < depth v <;> simp [parents, IsParent, h, eq_comm]

private theorem children_disjoint_parents (v : Vertex) : Disjoint (children v) (parents v) := by
  refine disjoint_left.mpr fun w hw hwp => ?_
  have h₁ := (mem_children.mp hw).depth_eq
  have h₂ := (mem_parents.mp hwp).depth_eq
  omega

private theorem neighborFinset_eq (v : Vertex) :
    tree.neighborFinset v = children v ∪ parents v := by
  classical
  ext w
  rw [SimpleGraph.mem_neighborFinset, mem_union, mem_children, mem_parents]
  rfl

private theorem sum_neighbors (v : Vertex) {M : Type*} [AddCommMonoid M] (f : Vertex → M) :
    ∑ w ∈ tree.neighborFinset v, f w =
      (if h : depth v < 4 then ∑ a : Letter, f (child v h a) else 0) +
      (if 0 < depth v then f (parent v) else 0) := by
  classical
  rw [neighborFinset_eq, sum_union (children_disjoint_parents v)]
  unfold children parents
  by_cases h : depth v < 4 <;> by_cases h' : 0 < depth v <;>
    simp [h, h', childEmbedding]

private theorem degree_eq (v : Vertex) :
    tree.degree v = (if depth v < 4 then 27 else 0) + (if 0 < depth v then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, sum_neighbors]
  by_cases h : depth v < 4 <;>
    simp only [h, dite_true, dite_false, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]

private theorem degree_leaf {v : Vertex} (h : depth v = 4) : tree.degree v = 1 := by
  simp [degree_eq, h]

private theorem degree_leaf_parent {v : Vertex} (h : depth v = 4) : tree.degree (parent v) = 28 := by
  simp [degree_eq, h]

/-! The unordered edges are indexed by the nonroot vertices. -/

private def edgeFrom : Vertex ↪ Sym2 Vertex where
  toFun v := s(parent v, v)
  inj' := by
    intro v w h
    rcases Sym2.eq_iff.mp h with h' | ⟨hp, hq⟩
    · exact h'.2
    · have ha := congrArg depth hp
      have hb := congrArg depth hq
      simp only [depth_parent] at ha hb
      have hv : depth v = 0 := by omega
      have hw : depth w = 0 := by omega
      exact (eq_root_of_depth_zero hv).trans (eq_root_of_depth_zero hw).symm

private theorem mem_nonroot {v : Vertex} : v ∈ univ.erase root ↔ 0 < depth v := by
  rw [mem_erase]
  constructor
  · rintro ⟨hne, _⟩
    exact Nat.pos_of_ne_zero (fun h => hne (eq_root_of_depth_zero h))
  · intro hp
    refine ⟨fun h => ?_, mem_univ _⟩
    subst v
    exact (Nat.lt_irrefl 0) hp

private theorem edgeFinset_eq : tree.edgeFinset = (univ.erase root).map edgeFrom := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ v w =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_map]
    constructor
    · rintro (⟨hp, he⟩ | ⟨hp, he⟩)
      · exact ⟨w, mem_nonroot.mpr hp, by change s(parent w, w) = s(v, w); rw [he]⟩
      · exact ⟨v, mem_nonroot.mpr hp, by change s(parent v, v) = s(v, w); rw [he, Sym2.eq_swap]⟩
    · rintro ⟨u, hu, he⟩
      apply (tree.mem_edgeSet).mp
      rw [← he]
      exact (tree.mem_edgeSet).mpr (parent_adj u (mem_nonroot.mp hu))

private theorem card_edges : tree.edgeFinset.card = 551880 := by
  rw [edgeFinset_eq, card_map, card_erase_of_mem (mem_univ _), card_univ, card_vertex]

private theorem tree_isTree : tree.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨tree_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    card_edges, card_vertex]

private noncomputable def edgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)),
    fun u v => congrArg (fun t : ℝ => 1 / Real.sqrt t)
      (mul_comm (G.degree u : ℝ) (G.degree v : ℝ))⟩

private noncomputable def randic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeWeight G e

private def leafEmbedding : (Fin 4 → Letter) ↪ Vertex :=
  ⟨fun w => ⟨4, w⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

private def leafEdges : Finset (Sym2 Vertex) := univ.map (leafEmbedding.trans edgeFrom)

private theorem leafEdges_subset : leafEdges ⊆ tree.edgeFinset := by
  intro e he
  obtain ⟨w, _, rfl⟩ := mem_map.mp he
  exact SimpleGraph.mem_edgeFinset.mpr
    ((tree.mem_edgeSet).mpr (parent_adj (leafEmbedding w) (by change 0 < 4; decide)))

private theorem card_leafEdges : leafEdges.card = 531441 := by
  rw [leafEdges, card_map, card_univ, Fintype.card_pi_const, Fintype.card_fin]
  norm_num

private theorem sum_leafEdges : (∑ e ∈ leafEdges, edgeWeight tree e) = 531441 / Real.sqrt 28 := by
  have hw : ∀ e ∈ leafEdges, edgeWeight tree e = 1 / Real.sqrt 28 := by
    intro e he
    obtain ⟨w, _, rfl⟩ := mem_map.mp he
    let v := leafEmbedding w
    change 1 / Real.sqrt ((tree.degree (parent v) : ℝ) * (tree.degree v : ℝ)) =
      1 / Real.sqrt 28
    rw [degree_leaf_parent (v := v) rfl, degree_leaf (v := v) rfl]
    norm_num
  rw [sum_congr rfl hw, sum_const, card_leafEdges, nsmul_eq_mul, mul_one_div]
  norm_num

private theorem tree_randic_lower : 531441 / Real.sqrt 28 ≤ randic tree := by
  rw [← sum_leafEdges, randic]
  apply sum_le_sum_of_subset_of_nonneg leafEdges_subset
  intro e _ _
  induction e using Sym2.inductionOn with
  | _ v w =>
    exact one_div_nonneg.mpr (Real.sqrt_nonneg _)

private theorem tree_randic_strict : (9 : ℝ)^5 < randic tree := by
  apply lt_of_lt_of_le _ tree_randic_lower
  have hp : 0 < Real.sqrt (28 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (28 : ℝ) < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  apply (lt_div_iff₀ hp).mpr
  calc
    (9 : ℝ)^5 * Real.sqrt 28 ≤ 9^5 * 6 :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    _ < 531441 := by norm_num

/-! A signed depth gives the radius lower bound in another root branch. -/

private def branch (v : Vertex) : Option Letter :=
  if h : 0 < depth v then some (v.2 ⟨0, h⟩) else none

private def potential (a : Letter) (v : Vertex) : ℤ :=
  if branch v = some a then (depth v : ℤ) else -(depth v : ℤ)

private theorem branch_eq_of_parent {v w : Vertex} (h : IsParent v w) (hv : 0 < depth v) :
    branch w = branch v := by
  unfold branch
  rw [dite_eq_left h.1, dite_eq_left hv]
  obtain ⟨hw, rfl⟩ := h
  rfl

private theorem potential_step (a : Letter) {v w : Vertex} (h : tree.Adj v w) :
    potential a w ≤ potential a v + 1 := by
  have hp {x y : Vertex} (hxy : IsParent x y) :
      potential a y ≤ potential a x + 1 ∧ potential a x ≤ potential a y + 1 := by
    have hd := hxy.depth_eq
    by_cases hx : 0 < depth x
    · unfold potential
      rw [branch_eq_of_parent hxy hx]
      split_ifs <;> omega
    · have hz : depth x = 0 := by omega
      have hy : depth y = 1 := by omega
      unfold potential
      rw [hz, hy]
      split_ifs <;> omega
  exact h.elim (fun h' => (hp h').1) (fun h' => (hp h').2)

private theorem walk_length_ge_difference {V : Type*} {G : SimpleGraph V}
    (f : V → ℤ) (hf : ∀ {v w}, G.Adj v w → f w ≤ f v + 1)
    {v w : V} (p : G.Walk v w) : f w ≤ f v + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hh := hf h
    rw [SimpleGraph.Walk.length_cons]
    omega

private def constantLeaf (a : Letter) : Vertex := ⟨4, fun _ => a⟩

private theorem branch_constantLeaf (a : Letter) : branch (constantLeaf a) = some a := rfl

private theorem exists_different_branch (v : Vertex) : ∃ a : Letter, branch v ≠ some a := by
  by_cases h : branch v = some 0
  · refine ⟨1, ?_⟩
    rw [h]
    decide
  · exact ⟨0, h⟩

private theorem far_leaf_dist (v : Vertex) (a : Letter) (ha : branch v ≠ some a) :
    tree.dist v (constantLeaf a) = depth v + 4 := by
  apply le_antisymm
  · calc
      _ ≤ ((rootWalk v).reverse.append (rootWalk (constantLeaf a))).length :=
        tree.dist_le _
      _ = _ := by simp [rootWalk_length, constantLeaf]
  · obtain ⟨p, hp⟩ := tree_connected.exists_walk_length_eq_dist v (constantLeaf a)
    have hlen := walk_length_ge_difference (potential a) (potential_step a) p
    rw [hp] at hlen
    have hleaf : potential a (constantLeaf a) = 4 := by
      unfold potential
      rw [branch_constantLeaf, ite_eq_left rfl]
      rfl
    rw [hleaf] at hlen
    unfold potential at hlen
    rw [ite_eq_right ha] at hlen
    omega

private theorem root_eccentricity_le : tree.eccent root ≤ 4 := by
  apply iSup_le
  intro v
  calc
    _ ≤ ((rootWalk v).length : ℕ∞) := tree.edist_le (rootWalk v)
    _ ≤ 4 := by
      rw [rootWalk_length]
      exact_mod_cast depth_le_four v

private theorem tree_radius : tree.radius = 4 := by
  apply le_antisymm (tree.radius_le_eccent.trans root_eccentricity_le)
  apply le_iInf
  intro v
  obtain ⟨a, ha⟩ := exists_different_branch v
  have h := (tree_connected v (constantLeaf a)).coe_dist_eq_edist
  rw [far_leaf_dist v a ha] at h
  calc
    4 ≤ ((depth v + 4 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_left 4 (depth v)
    _ = tree.edist v (constantLeaf a) := h
    _ ≤ tree.eccent v := tree.edist_le_eccent

/-! Positive weights at each depth give the exact top adjacency eigenvalue. -/

private def layerWeight : Nat → Nat
  | 0 => 729
  | 1 => 243
  | 2 => 54
  | 3 => 9
  | _ => 1

private theorem weightedLayerEquations :
    27 * layerWeight 1 = 9 * layerWeight 0 ∧
    layerWeight 0 + 27 * layerWeight 2 = 9 * layerWeight 1 ∧
    layerWeight 1 + 27 * layerWeight 3 = 9 * layerWeight 2 ∧
    layerWeight 2 + 27 * layerWeight 4 = 9 * layerWeight 3 ∧
    layerWeight 3 = 9 * layerWeight 4 := by decide


private noncomputable def weight (v : Vertex) : ℝ := layerWeight (depth v)

private theorem weight_pos (v : Vertex) : 0 < weight v := by
  unfold weight
  have hd := depth_le_four v
  generalize depth v = d at *
  interval_cases d <;> norm_num [layerWeight]

private theorem layer_equation (d : ℕ) (hd : d ≤ 4) :
    (if d < 4 then 27 * layerWeight (d + 1) else 0) +
      (if 0 < d then layerWeight (d - 1) else 0) = 9 * layerWeight d := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := weightedLayerEquations
  interval_cases d
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem tree_weight_equation (v : Vertex) :
    (tree.adjMatrix ℝ *ᵥ weight) v = 9 * weight v := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, sum_neighbors]
  simp only [weight, depth_child, depth_parent, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h := layer_equation (depth v) (depth_le_four v)
  by_cases hi : depth v < 4 <;> by_cases hp : 0 < depth v
  all_goals
    simp only [hi, hp, dite_true, dite_false, ite_true, ite_false] at h ⊢
    exact_mod_cast h

/-- The largest adjacency eigenvalue in decreasing algebraic order. -/
private noncomputable def adjTop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : 0 < Fintype.card V) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, h⟩

/-- A weighted maximum-coordinate comparison bounds the magnitude of every eigenvalue. -/
private theorem abs_eigenvalue_le_of_positive_mulVec {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j) (w : V → ℝ) (c : ℝ)
    (hw : ∀ i, 0 < w i) (hAw : ∀ i, (A *ᵥ w) i = c * w i)
    (x : V → ℝ) (hx : x ≠ 0) (μ : ℝ) (hAx : ∀ i, (A *ᵥ x) i = μ * x i) :
    |μ| ≤ c := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  change x k ≠ 0 at hk
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset V) (fun j => |x j| / w j)
    ⟨k, mem_univ k⟩
  have hib (j : V) : |x j| ≤ (|x i| / w i) * w j :=
    (div_le_iff₀ (hw j)).mp (hi j (mem_univ j))
  have hxi : 0 < |x i| :=
    (div_pos_iff_of_pos_right (hw i)).mp
      ((div_pos (abs_pos.mpr hk) (hw k)).trans_le (hi k (mem_univ k)))
  have hb : |(A *ᵥ x) i| ≤ (|x i| / w i) * (A *ᵥ w) i := by
    calc
      _ ≤ ∑ j, |A i j * x j| := abs_sum_le_sum_abs _ _
      _ = ∑ j, A i j * |x j| := by simp_rw [abs_mul, abs_of_nonneg (hA _ _)]
      _ ≤ ∑ j, A i j * ((|x i| / w i) * w j) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hib j) (hA i j))
      _ = _ := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  rw [hAx, abs_mul, hAw] at hb
  have he : (|x i| / w i) * (c * w i) = c * |x i| := by
    field_simp [(hw i).ne']
  rw [he] at hb
  exact (mul_le_mul_iff_left₀ hxi).mp hb

private theorem tree_adj_eigenvalue_abs_le (i : Vertex) :
    |(tree.isHermitian_adjMatrix ℝ).eigenvalues i| ≤ 9 := by
  let H := tree.isHermitian_adjMatrix ℝ
  let x : Vertex → ℝ := H.eigenvectorBasis i
  have hx : x ≠ 0 := by
    intro hz
    exact H.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hz)
  refine abs_eigenvalue_le_of_positive_mulVec (tree.adjMatrix ℝ) ?_ weight 9
    weight_pos tree_weight_equation x hx (H.eigenvalues i) ?_
  · intro u v
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · intro v
    exact congrFun (H.mulVec_eigenvectorBasis i) v

private theorem tree_adjTop (h : 0 < Fintype.card Vertex) : adjTop tree h = 9 := by
  let A := tree.adjMatrix ℝ
  let H := tree.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card Vertex) ≃ Vertex :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have hupper (i : Fin (Fintype.card Vertex)) : H.eigenvalues₀ i ≤ 9 := by
    have hi := tree_adj_eigenvalue_abs_le (e i)
    have hb := (le_abs_self _).trans hi
    simpa only [H, Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using hb
  let T := A.toEuclideanLin
  let w := WithLp.toLp 2 weight
  have heig : Module.End.HasEigenvalue T 9 := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      funext v
      exact tree_weight_equation v
    · intro hw
      have hz := congrArg (fun x : EuclideanSpace ℝ Vertex => x root) hw
      change weight root = 0 at hz
      exact (weight_pos root).ne' hz
  obtain ⟨i, hi⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr H).exists_eigenvalues_eq
      finrank_euclideanSpace heig
  change H.eigenvalues₀ i = 9 at hi
  change H.eigenvalues₀ ⟨0, h⟩ = 9
  have hzero : (⟨0, h⟩ : Fin (Fintype.card Vertex)) ≤ i := Nat.zero_le i.val
  apply le_antisymm (hupper _)
  calc
    9 = H.eigenvalues₀ i := hi.symm
    _ ≤ H.eigenvalues₀ ⟨0, h⟩ := H.eigenvalues₀_antitone hzero

/-! Relabeling preserves distance, adjacency spectrum and the unordered edge sum. -/

section Relabel

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

omit [Fintype V] [Fintype W] in
private theorem edist_map_le (e : G ≃g H) (u v : V) :
    H.edist (e u) (e v) ≤ G.edist u v := by
  rw [G.edist_eq_sInf]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  change H.edist (e.toHom u) (e.toHom v) ≤ (p.length : ℕ∞)
  simpa only [SimpleGraph.Walk.length_map] using H.edist_le (p.map e.toHom)

omit [Fintype V] [Fintype W] in
private theorem edist_iso (e : G ≃g H) (u v : V) :
    H.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm (edist_map_le e u v)
  simpa only [RelIso.symm_apply_apply] using edist_map_le e.symm (e u) (e v)

private theorem radius_iso (e : G ≃g H) : H.radius = G.radius := by
  have he (u : V) : H.eccent (e u) = G.eccent u := by
    change (⨆ v, H.edist (e u) v) = ⨆ v, G.edist u v
    rw [← e.toEquiv.iSup_comp (g := H.edist (e u))]
    exact iSup_congr (edist_iso e u)
  change (⨅ u, H.eccent u) = ⨅ u, G.eccent u
  rw [← e.toEquiv.iInf_comp (g := H.eccent)]
  exact iInf_congr he

variable [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem adjacency_iso (e : G ≃g H) :
    H.adjMatrix ℝ = Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
  change (if H.Adj u v then (1 : ℝ) else 0) =
    (if G.Adj (e.symm u) (e.symm v) then 1 else 0)
  simp only [e.symm.map_adj_iff]

private theorem adjTop_isGreatest (G : SimpleGraph V) [DecidableRel G.Adj] (n : 0 < Fintype.card V) :
    IsGreatest (spectrum ℝ (G.adjMatrix ℝ)) (adjTop G n) := by
  let H := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card V)) : H.eigenvalues (e i) = H.eigenvalues₀ i :=
    congrArg H.eigenvalues₀ (e.symm_apply_apply i)
  rw [H.spectrum_real_eq_range_eigenvalues]
  constructor
  · exact ⟨e ⟨0,n⟩, he _⟩
  · rintro _ ⟨i, rfl⟩
    exact H.eigenvalues₀_antitone (show (0 : ℕ) ≤ (e.symm i).val from Nat.zero_le _)

private theorem adjTop_iso (e : G ≃g H) (n : 0 < Fintype.card V) (m : 0 < Fintype.card W) :
    adjTop H m = adjTop G n := by
  have hs : spectrum ℝ (H.adjMatrix ℝ) = spectrum ℝ (G.adjMatrix ℝ) := by
    rw [adjacency_iso e]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℝ e.toEquiv) _
  have hh := adjTop_isGreatest H m
  rw [hs] at hh
  exact hh.unique (adjTop_isGreatest G n)

private theorem randic_iso (e : G ≃g H) : randic H = randic G := by
  unfold randic
  rw [Finset.sum_subtype _ (fun _ => SimpleGraph.mem_edgeFinset),
    Finset.sum_subtype _ (fun _ => SimpleGraph.mem_edgeFinset)]
  refine (Equiv.sum_comp e.mapEdgeSet (fun d => edgeWeight H d.val)).symm.trans ?_
  apply sum_congr rfl
  intro d _
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.inductionOn with
  | _ u v =>
    change 1 / Real.sqrt ((H.degree (e u) : ℝ) * (H.degree (e v) : ℝ)) =
      1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
    rw [e.degree_eq, e.degree_eq]

end Relabel

/-! Label the word tree by consecutive vertices. -/

private noncomputable def labelVertices : Vertex ≃ Fin (551879 + 2) :=
  Fintype.equivOfCardEq (by rw [card_vertex, Fintype.card_fin])

/-- The depth-four word tree on a labeling by consecutive vertices. -/
noncomputable def finTree : SimpleGraph (Fin (551879 + 2)) :=
  tree.comap labelVertices.symm

/-- Decidable adjacency induced by the word-tree labeling. -/
noncomputable instance finTreeDecidableAdj : DecidableRel finTree.Adj :=
  SimpleGraph.instDecidableComapAdj _ _

private noncomputable def finTreeIso : tree ≃g finTree :=
  (SimpleGraph.Iso.comap labelVertices.symm tree).symm

private theorem card_fin_add_two_pos (n : ℕ) : 0 < Fintype.card (Fin (n + 2)) := by
  rw [Fintype.card_fin]
  exact Nat.succ_pos _

private theorem adjEig_zero_eq_adjTop {n : ℕ} (G : SimpleGraph (Fin (n + 2)))
    [DecidableRel G.Adj] (h : 0 < Fintype.card (Fin (n + 2))) :
    adjEig G 0 = adjTop G h := rfl

private theorem repository_randic_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound.randic G = randic G := rfl

/-- The labeled tree has radius four and largest algebraic adjacency eigenvalue nine. -/
theorem finTree_properties :
    finTree.IsTree ∧ finTree.radius = 4 ∧ adjEig finTree 0 = 9 := by
  refine ⟨finTreeIso.isTree_iff.mp tree_isTree, (radius_iso finTreeIso).trans tree_radius, ?_⟩
  have h : 0 < Fintype.card Vertex := by
    rw [card_vertex]
    decide
  have hfin := card_fin_add_two_pos 551879
  rw [adjEig_zero_eq_adjTop finTree hfin]
  exact (adjTop_iso finTreeIso h hfin).trans (tree_adjTop h)

/-- Table 1 row 39 on the labeled vertex types used by the source's Lean corpus. -/
def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj],
    G.Connected →
      D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound.randic G ≤
        (adjEig G 0) ^ (1 + G.radius.toNat)

/-- The labeled word tree refutes Table 1 row 39 (#1009909). -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨htree, hradius, heig⟩ := finTree_properties
  have hm := h 551879 finTree htree.connected
  rw [repository_randic_eq, randic_iso finTreeIso, heig, hradius] at hm
  exact (not_le_of_gt tree_randic_strict) hm

end D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation
