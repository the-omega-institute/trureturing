/- GID: D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/RootedTreeOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Level functions characterise rooted trees and give the overlap of root paths. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Level functions and common initial segments in rooted trees

Fix a vertex `o` of a graph. A level function vanishes only at `o`, changes by one along every edge,
and every other vertex has exactly one neighbour one level below it.

* `isLevel_iff`: a level function exists exactly on trees, and it is the distance from `o`.
* `dist_add_two_mul_commonEdges`: in a tree the number `(v | a)_o` of initial edges shared by the
  paths from `o` to `v` and to `a` satisfies `d(v, a) + 2 (v | a)_o = d(o, v) + d(o, a)`.
* `commonEdges_congr`: this number is determined by `a` and the first `d(o, a)` edges of the path to
  `v`.

No finiteness is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {o : V}

/-- `(v | a)_o`: the number of initial edges that the paths from `o` to `v` and from `o` to `a` have
in common. In a tree both paths are unique. -/
noncomputable def commonEdges (G : SimpleGraph V) (o v a : V) : ℕ :=
  sSup {n | ∃ (P : G.Walk o v) (Q : G.Walk o a), P.IsPath ∧ Q.IsPath ∧ n ≤ P.length ∧
    n ≤ Q.length ∧ ∀ k ≤ n, P.getVert k = Q.getVert k}

/-- A level function on a graph with root `o`: levels of neighbours differ by one, and every vertex
other than the root has exactly one neighbour one level lower. -/
structure IsLevel (G : SimpleGraph V) (o : V) (l : V → ℕ) : Prop where
  root : ∀ v, l v = 0 ↔ v = o
  adj : ∀ v w, G.Adj v w → l w = l v + 1 ∨ l v = l w + 1
  exists_parent : ∀ v, l v ≠ 0 → ∃ w, G.Adj v w ∧ l v = l w + 1
  parent_unique : ∀ v w w', G.Adj v w → G.Adj v w' → l v = l w + 1 → l v = l w' + 1 → w = w'

section Level

variable {l : V → ℕ}

private theorem le_add_length (H : IsLevel G o l) {u v : V} (p : G.Walk u v) :
    l v ≤ l u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := H.adj _ _ h
    rw [Walk.length_cons]
    omega

private theorem exists_walk (H : IsLevel G o l) (n : ℕ) :
    ∀ v, l v = n → ∃ p : G.Walk o v, p.length = n := by
  induction n with
  | zero =>
    intro v hv
    obtain rfl := (H.root v).1 hv
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    obtain ⟨w, hw, hl⟩ := H.exists_parent v (by omega)
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨p.concat hw.symm, by rw [Walk.length_concat, hp]⟩

private theorem connected (H : IsLevel G o l) : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨o, fun v => (exists_walk H _ v rfl).elim fun p _ => ⟨p⟩⟩

private theorem dist_eq (H : IsLevel G o l) (v : V) : G.dist o v = l v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk H _ v rfl
    exact hp ▸ dist_le p
  · obtain ⟨p, hp⟩ := (connected H).exists_walk_length_eq_dist o v
    have := le_add_length H p
    rwa [(H.root o).2 rfl, zero_add, hp] at this

private theorem isTree (H : IsLevel G o l) : G.IsTree := by
  classical
  refine ⟨connected H, ?_⟩
  intro v c hc
  obtain ⟨u, hu, hmax⟩ := c.support.toFinset.exists_max_image l
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hu
  have hc' := hc.rotate hu
  have hsupp : ∀ x ∈ (c.rotate u hu).support, x ∈ c.support := by
    intro x hx
    simpa using hx
  have hlow : ∀ x, G.Adj u x → x ∈ (c.rotate u hu).support → l u = l x + 1 := by
    intro x hx hmem
    have h1 := hmax x (List.mem_toFinset.2 (hsupp x hmem))
    have h2 := H.adj u x hx
    omega
  have hnil : ¬(c.rotate u hu).Nil := hc'.not_nil
  have h1 : G.Adj u (c.rotate u hu).snd := Walk.adj_snd hnil
  have h2 : G.Adj u (c.rotate u hu).penultimate := (Walk.adj_penultimate hnil).symm
  exact hc'.snd_ne_penultimate (H.parent_unique u _ _ h1 h2
    (hlow _ h1 (Walk.getVert_mem_support _ _)) (hlow _ h2 (Walk.getVert_mem_support _ _)))

private theorem isLevel_dist (hG : G.IsTree) (o : V) : IsLevel G o (G.dist o) where
  root v := by rw [hG.connected.dist_eq_zero_iff]; exact eq_comm
  adj v w h := (hG.dist_eq_dist_add_one_of_adj o h).symm
  exists_parent v hv := by
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist o v
    have hnil : ¬p.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      omega
    refine ⟨p.penultimate, (Walk.adj_penultimate hnil).symm, ?_⟩
    have h1 : G.dist o p.penultimate ≤ p.length - 1 := by
      have := dist_le (p.take (p.length - 1))
      rwa [Walk.take_length, min_eq_left (Nat.sub_le _ _)] at this
    rcases hG.dist_eq_dist_add_one_of_adj o (Walk.adj_penultimate hnil) with h | h <;> omega
  parent_unique v w w' hw hw' hl hl' := by
    have key : ∀ w, G.Adj v w → G.dist o v = G.dist o w + 1 →
        ∃ p : G.Walk o v, p.IsPath ∧ p.penultimate = w := by
      intro w hw hl
      obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist o w
      exact ⟨p.concat hw.symm, Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hp, hl]),
        Walk.penultimate_concat _ _⟩
    obtain ⟨p, hp, rfl⟩ := key w hw hl
    obtain ⟨q, hq, rfl⟩ := key w' hw' hl'
    rw [(hG.existsUnique_path o v).unique hp hq]

end Level

/-- **Level functions characterise trees.** A function `l` is a level function for the root `o` if
and only if the graph is a tree and `l` is the distance from `o`. -/
theorem isLevel_iff (l : V → ℕ) : IsLevel G o l ↔ G.IsTree ∧ l = G.dist o := by
  constructor
  · intro H
    exact ⟨isTree H, funext fun v => (dist_eq H v).symm⟩
  · rintro ⟨hG, rfl⟩
    exact isLevel_dist hG o

/-! ### Common initial edges of root paths -/

section Tree

variable (hG : G.IsTree)
include hG

private theorem length_eq {v : V} {P : G.Walk o v} (hP : P.IsPath) : P.length = G.dist o v := by
  obtain ⟨p, hp, hp'⟩ := hG.connected.exists_path_of_dist o v
  rw [← hp', (hG.existsUnique_path o v).unique hP hp]

private theorem dist_getVert {v : V} {P : G.Walk o v} (hP : P.IsPath) (k : ℕ) :
    G.dist o (P.getVert k) = min k (G.dist o v) := by
  have h0 := length_eq hG hP
  have h1 := dist_le (P.take k)
  have h2 := dist_le (P.drop k)
  have h3 := hG.connected.dist_triangle (u := o) (v := P.getVert k) (w := v)
  rw [Walk.take_length] at h1
  rw [Walk.drop_length] at h2
  omega

private theorem getVert_eq_of_eq {v w : V} {P : G.Walk o v} {Q : G.Walk o w} (hP : P.IsPath)
    (hQ : Q.IsPath) (h : v = w) (k : ℕ) : P.getVert k = Q.getVert k := by
  subst h
  rw [(hG.existsUnique_path o v).unique hP hQ]

private theorem getVert_eq_of_adj_aux {x y : V} (h : G.Adj x y) (hl : G.dist o y = G.dist o x + 1)
    {m : ℕ} (hx : m ≤ G.dist o x) {P : G.Walk o x} {Q : G.Walk o y} (hP : P.IsPath)
    (hQ : Q.IsPath) : P.getVert m = Q.getVert m := by
  have hP' : (P.concat h).IsPath := Walk.isPath_of_length_eq_dist _
    (by rw [Walk.length_concat, length_eq hG hP, hl])
  rw [← (hG.existsUnique_path o y).unique hP' hQ, Walk.concat_eq_append, Walk.getVert_append']
  rw [ite_eq_left (by rwa [length_eq hG hP])]

private theorem getVert_eq_of_adj {x y : V} (h : G.Adj x y) {m : ℕ} (hx : m ≤ G.dist o x)
    (hy : m ≤ G.dist o y) {P : G.Walk o x} {Q : G.Walk o y} (hP : P.IsPath) (hQ : Q.IsPath) :
    P.getVert m = Q.getVert m := by
  rcases hG.dist_eq_dist_add_one_of_adj o h with hl | hl
  · exact (getVert_eq_of_adj_aux hG h.symm hl hy hQ hP).symm
  · exact getVert_eq_of_adj_aux hG h hl hx hP hQ

private theorem getVert_eq_of_walk {x y : V} (W : G.Walk x y) {m : ℕ}
    (hW : ∀ z ∈ W.support, m ≤ G.dist o z) {P : G.Walk o x} {Q : G.Walk o y} (hP : P.IsPath)
    (hQ : Q.IsPath) : P.getVert m = Q.getVert m := by
  induction W with
  | nil => exact getVert_eq_of_eq hG hP hQ rfl m
  | cons h W ih =>
    obtain ⟨R, hR, -⟩ := hG.connected.exists_path_of_dist o _
    rw [getVert_eq_of_adj hG h (hW _ (by simp)) (hW _ (by simp)) hP hR]
    exact ih (fun z hz => hW z (by simp [hz])) hR hQ

private theorem mem_common_iff {v a : V} {P : G.Walk o v} {Q : G.Walk o a} (hP : P.IsPath)
    (hQ : Q.IsPath) (n : ℕ) :
    n ∈ {n | ∃ (P : G.Walk o v) (Q : G.Walk o a), P.IsPath ∧ Q.IsPath ∧ n ≤ P.length ∧
      n ≤ Q.length ∧ ∀ k ≤ n, P.getVert k = Q.getVert k} ↔
      n ≤ G.dist o v ∧ n ≤ G.dist o a ∧ ∀ k ≤ n, P.getVert k = Q.getVert k := by
  constructor
  · rintro ⟨P', Q', hP', hQ', h1, h2, h3⟩
    refine ⟨length_eq hG hP' ▸ h1, length_eq hG hQ' ▸ h2, fun k hk => ?_⟩
    rw [getVert_eq_of_eq hG hP hP' rfl, getVert_eq_of_eq hG hQ hQ' rfl, h3 k hk]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨P, Q, hP, hQ, by rwa [length_eq hG hP], by rwa [length_eq hG hQ], h3⟩

private theorem commonEdges_spec {v a : V} {P : G.Walk o v} {Q : G.Walk o a} (hP : P.IsPath)
    (hQ : Q.IsPath) : (commonEdges G o v a ≤ G.dist o v ∧ commonEdges G o v a ≤ G.dist o a ∧
      ∀ k ≤ commonEdges G o v a, P.getVert k = Q.getVert k) ∧
      ∀ n, n ≤ G.dist o v → n ≤ G.dist o a → (∀ k ≤ n, P.getVert k = Q.getVert k) →
        n ≤ commonEdges G o v a := by
  have hb : BddAbove {n | ∃ (P : G.Walk o v) (Q : G.Walk o a), P.IsPath ∧ Q.IsPath ∧
      n ≤ P.length ∧ n ≤ Q.length ∧ ∀ k ≤ n, P.getVert k = Q.getVert k} :=
    ⟨G.dist o v, fun n hn => ((mem_common_iff hG hP hQ n).1 hn).1⟩
  constructor
  · rw [← mem_common_iff hG hP hQ]
    refine Nat.sSup_mem ⟨0, (mem_common_iff hG hP hQ 0).2 ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩⟩ hb
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [Walk.getVert_zero, Walk.getVert_zero]
  · intro n h1 h2 h3
    exact le_csSup hb ((mem_common_iff hG hP hQ n).2 ⟨h1, h2, h3⟩)

/-- **The overlap of two root paths.** In a tree with root `o`,
`d(v, a) + 2 (v | a)_o = d(o, v) + d(o, a)`. -/
theorem dist_add_two_mul_commonEdges (o v a : V) :
    G.dist v a + 2 * commonEdges G o v a = G.dist o v + G.dist o a := by
  classical
  obtain ⟨P, hP, -⟩ := hG.connected.exists_path_of_dist o v
  obtain ⟨Q, hQ, -⟩ := hG.connected.exists_path_of_dist o a
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := commonEdges_spec hG hP hQ
  set n := commonEdges G o v a with hn
  have hupper : G.dist v a ≤ (G.dist o v - n) + (G.dist o a - n) := by
    have e1 : G.dist (P.getVert n) v ≤ G.dist o v - n := by
      have := dist_le (P.drop n)
      rwa [Walk.drop_length, length_eq hG hP] at this
    have e2 : G.dist (Q.getVert n) a ≤ G.dist o a - n := by
      have := dist_le (Q.drop n)
      rwa [Walk.drop_length, length_eq hG hQ] at this
    rw [← h3 n le_rfl] at e2
    rw [dist_comm] at e1
    exact hG.connected.dist_triangle.trans (Nat.add_le_add e1 e2)
  have hlower : G.dist o v + G.dist o a ≤ G.dist v a + 2 * n := by
    obtain ⟨W, hW⟩ := hG.connected.exists_walk_length_eq_dist v a
    obtain ⟨z, hz, hmin⟩ := W.support.toFinset.exists_min_image (G.dist o)
      ⟨v, List.mem_toFinset.2 W.start_mem_support⟩
    rw [List.mem_toFinset] at hz
    have hmin' : ∀ x ∈ W.support, G.dist o z ≤ G.dist o x := fun x hx =>
      hmin x (List.mem_toFinset.2 hx)
    have h5 := h4 (G.dist o z) (hmin' _ W.start_mem_support) (hmin' _ W.end_mem_support)
      fun k hk => getVert_eq_of_walk hG W (fun x hx => hk.trans (hmin' x hx)) hP hQ
    have h6 := congrArg Walk.length (W.take_spec hz)
    rw [Walk.length_append, hW] at h6
    have h7 := hG.connected.dist_triangle (u := o) (v := z) (w := v)
    have h8 := hG.connected.dist_triangle (u := o) (v := z) (w := a)
    have h9 := dist_le (W.takeUntil z hz)
    have h10 := dist_le (W.dropUntil z hz)
    rw [dist_comm] at h9
    omega
  omega

/-- In a tree with root `o`, the number `(v | a)_o` depends only on `a` and on the first `d(o, a)`
edges of the path from `o` to `v`. -/
theorem commonEdges_congr {v v' a : V} {P : G.Walk o v} {P' : G.Walk o v'} (hP : P.IsPath)
    (hP' : P'.IsPath) (h : ∀ k ≤ G.dist o a, P.getVert k = P'.getVert k) :
    commonEdges G o v a = commonEdges G o v' a := by
  obtain ⟨Q, hQ, -⟩ := hG.connected.exists_path_of_dist o a
  have key : ∀ {v v' : V} {P : G.Walk o v} {P' : G.Walk o v'}, P.IsPath → P'.IsPath →
      (∀ k ≤ G.dist o a, P.getVert k = P'.getVert k) →
        commonEdges G o v a ≤ commonEdges G o v' a := by
    intro v v' P P' hP hP' h
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := commonEdges_spec hG hP hQ
    refine (commonEdges_spec hG hP' hQ).2 _ ?_ h2 fun k hk => ?_
    · have h5 := dist_getVert hG hP (commonEdges G o v a)
      have h6 := dist_getVert hG hP' (commonEdges G o v a)
      rw [h _ h2] at h5
      omega
    · rw [← h k (hk.trans h2), h3 k hk]
  exact le_antisymm (key hP hP' h) (key hP' hP fun k hk => (h k hk).symm)

end Tree

end D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
