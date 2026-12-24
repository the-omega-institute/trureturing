/- GID: D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ApexWienerRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Extremal.Turan]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation.claim; result=D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation.result; claim=D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation.claim
   digest: Two cliques sharing one vertex refute the apex-tree Wiener conjecture. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! A counterexample to Conjecture 67 of arXiv:2303.11405v1, §9. -/

open SimpleGraph Finset
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.ApexWienerRefutation

/-- Delete the given vertices and retain every edge between survivors. -/
private def deleteVertices {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (removed : Finset V) : SimpleGraph {v : V // v ∉ removed} :=
  G.induce {v | v ∉ removed}

/-- The minimum number of deletions that leaves an induced tree is exactly `ℓ`. -/
private def IsApexTree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  (∃ removed : Finset V, removed.card = ℓ ∧ (deleteVertices G removed).IsTree) ∧
    ∀ removed : Finset V, removed.card < ℓ → ¬ (deleteVertices G removed).IsTree

/-- Sum shortest-path distances over unordered distinct pairs. -/
private noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0

/-- Increasing edges on consecutive blocks of sizes `a`, `c`, and `b`.
The middle block is the path. Its endpoints attach to the last vertex of the
left clique and the first vertex of the right clique. -/
private def dumbbellForward (a b c u v : ℕ) : Prop :=
  (u < v ∧ (v < a ∨ (a + c ≤ u ∧ v < a + c + b))) ∨
    (a ≤ u ∧ v < a + c ∧ u + 1 = v) ∨
    (u < a ∧ a = v ∧ 0 < c ∧ u + 1 = v) ∨
    (a ≤ u ∧ u + 1 = a + c ∧ v = a + c ∧ 0 < b)

/-- The source graph `D_c(a,b)`, on disjoint clique and path vertex blocks. -/
private def dumbbell (a b c : ℕ) : SimpleGraph (Fin (a + c + b)) where
  Adj u v := dumbbellForward a b c u.val v.val ∨ dumbbellForward a b c v.val u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u
    simp only [or_self, dumbbellForward]
    omega⟩

private instance (a b c : ℕ) : DecidableRel (dumbbell a b c).Adj := fun u v => by
  change Decidable (dumbbellForward a b c u.val v.val ∨ dumbbellForward a b c v.val u.val)
  unfold dumbbellForward
  infer_instance

/-- The balanced dumbbell specified by the source at order `n` and apex index `ℓ`. -/
private def balancedDumbbell (n ℓ : ℕ) :
    SimpleGraph (Fin ((ℓ + 1) / 2 + (n - ℓ) + ℓ / 2)) :=
  dumbbell ((ℓ + 1) / 2) (ℓ / 2) (n - ℓ)

/-- The full maximal-Wiener assertion of Conjecture 67. -/
def claim : Prop :=
  ∀ (n ℓ : ℕ), 3 ≤ ℓ → ℓ + 1 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.Connected → IsApexTree G ℓ →
      (∀ H : SimpleGraph (Fin n), H.Connected → IsApexTree H ℓ → wiener H ≤ wiener G) →
      Nonempty (G ≃g balancedDumbbell n ℓ)

/-- The cliques on `{0,1,2,3,4}` and `{0,5,6,7,8}` share vertex zero. -/
private def gluedK5 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧
    ((u.val ≤ 4 ∧ v.val ≤ 4) ∨ ((u.val = 0 ∨ 5 ≤ u.val) ∧ (v.val = 0 ∨ 5 ≤ v.val)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hl => Or.inl hl.symm)
    (fun hr => Or.inr hr.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel gluedK5.Adj := fun u v => by
  change Decidable (_ ∧ ((_ ∧ _) ∨ ((_ ∨ _) ∧ (_ ∨ _))))
  infer_instance

private theorem gluedK5_adj_zero {u : Fin 9} (hu : u ≠ 0) : gluedK5.Adj u 0 := by
  refine ⟨hu, ?_⟩
  by_cases h : u.val ≤ 4
  · exact Or.inl ⟨h, by decide⟩
  · exact Or.inr ⟨Or.inr (by omega), Or.inl rfl⟩

private theorem gluedK5_connected : gluedK5.Connected := by
  have toCenter (u : Fin 9) : gluedK5.Reachable u 0 := by
    by_cases hu : u = 0
    · subst u
      rfl
    · exact (gluedK5_adj_zero hu).reachable
  exact ⟨fun u v => (toCenter u).trans (toCenter v).symm⟩

private theorem gluedK5_dist_of_ne {u v : Fin 9} (hne : u ≠ v) :
    gluedK5.dist u v = if gluedK5.Adj u v then 1 else 2 := by
  by_cases ha : gluedK5.Adj u v
  · simp [ha, dist_eq_one_iff_adj.mpr ha]
  have hu : u ≠ 0 := by
    rintro rfl
    exact ha (gluedK5_adj_zero hne.symm).symm
  have hv : v ≠ 0 := by
    rintro rfl
    exact ha (gluedK5_adj_zero hne)
  have hle := gluedK5_connected.dist_triangle (u := u) (v := 0) (w := v)
  rw [dist_eq_one_iff_adj.mpr (gluedK5_adj_zero hu),
    dist_eq_one_iff_adj.mpr (gluedK5_adj_zero hv).symm] at hle
  have h0 : gluedK5.dist u v ≠ 0 := fun h => hne (gluedK5_connected.dist_eq_zero_iff.mp h)
  have h1 : gluedK5.dist u v ≠ 1 := fun h => ha (dist_eq_one_iff_adj.mp h)
  simp only [ite_eq_right ha]
  omega

private theorem gluedK5_wiener : wiener gluedK5 = 52 := by
  unfold wiener
  calc
    _ = ∑ u : Fin 9, ∑ v : Fin 9,
        (if u < v then (if gluedK5.Adj u v then 1 else 2) else 0) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : u < v
      · simp [h, gluedK5_dist_of_ne (ne_of_lt h)]
      · simp [h]
    _ = 52 := by decide

private theorem gluedK5_edges : gluedK5.edgeFinset.card = 20 := by decide

private theorem dumbbell333_edges : (dumbbell 3 3 3).edgeFinset.card = 10 := by decide

private theorem gluedK5_not_iso : ¬ Nonempty (gluedK5 ≃g balancedDumbbell 9 6) := by
  rintro ⟨iso⟩
  change gluedK5 ≃g dumbbell 3 3 3 at iso
  have h := iso.card_edgeFinset_eq
  rw [gluedK5_edges, dumbbell333_edges] at h
  omega

/-- The three surviving vertices are 1, 0, and 5, in path order. -/
private def pathDeletion : Finset (Fin 9) := {2, 3, 4, 6, 7, 8}

private def pathLabel (i : Fin 3) : Fin 9 :=
  if i = 0 then 1 else if i = 1 then 0 else 5

private def pathVertex (i : Fin 3) : {u : Fin 9 // u ∉ pathDeletion} :=
  ⟨pathLabel i, by revert i; decide⟩

/-- The induced graph obtained by the six deletions is the three-vertex path. -/
private noncomputable def pathDeletionIso :
    pathGraph 3 ≃g deleteVertices gluedK5 pathDeletion where
  toEquiv := Equiv.ofBijective pathVertex (by
    constructor
    · change ∀ i j, pathVertex i = pathVertex j → i = j
      decide
    · let survivorFintype : Fintype {u : Fin 9 // u ∉ pathDeletion} :=
        Fintype.subtype (univ.filter fun u => u ∉ pathDeletion) (fun u => by simp)
      change ∀ u, ∃ i, pathVertex i = u
      decide)
  map_rel_iff' := by
    intro i j
    rw [pathGraph_adj]
    change gluedK5.Adj (pathLabel i) (pathLabel j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
    revert i j
    decide

private theorem pathDeletion_isTree : (deleteVertices gluedK5 pathDeletion).IsTree :=
  pathDeletionIso.isTree_iff.mp (isTree_pathGraph_add_one 2)

private theorem survivor_clique_card_le_two {removed clique : Finset (Fin 9)}
    (hTree : (deleteVertices gluedK5 removed).IsTree)
    (survives : ∀ u ∈ clique, u ∉ removed)
    (adjacent : ∀ u ∈ clique, ∀ v ∈ clique, u ≠ v → gluedK5.Adj u v) :
    clique.card ≤ 2 := by
  by_contra! tooMany
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp tooMany
  let x' : {v // v ∉ removed} := ⟨x, survives x hx⟩
  let y' : {v // v ∉ removed} := ⟨y, survives y hy⟩
  let z' : {v // v ∉ removed} := ⟨z, survives z hz⟩
  classical
  apply hTree.isAcyclic.cliqueFree_three {x', y', z'}
  exact is3Clique_triple_iff.mpr
    ⟨adjacent x hx y hy hxy, adjacent x hx z hz hxz, adjacent y hy z hz hyz⟩

private theorem walk_stays_on_side {removed : Finset (Fin 9)} (hZero : (0 : Fin 9) ∈ removed)
    {u v : {x // x ∉ removed}} (walk : (deleteVertices gluedK5 removed).Walk u v) :
    u.val.val ≤ 4 ↔ v.val.val ≤ 4 := by
  induction walk with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    refine Iff.trans ?_ ih
    change gluedK5.Adj x.val y.val at hxy
    have hx : x.val.val ≠ 0 := fun hx => x.property ((Fin.ext hx : x.val = 0) ▸ hZero)
    have hy : y.val.val ≠ 0 := fun hy => y.property ((Fin.ext hy : y.val = 0) ▸ hZero)
    rcases hxy.2 with (⟨hxl, hyl⟩ | ⟨hxr, hyr⟩)
    · exact iff_of_true hxl hyl
    · rcases hxr with hx0 | hx5
      · exact (hx hx0).elim
      rcases hyr with hy0 | hy5
      · exact (hy hy0).elim
      omega

/-- A tree induced in the glued graph has at most three vertices. -/
private theorem gluedK5_tree_survivors_le_three (removed : Finset (Fin 9))
    (hTree : (deleteVertices gluedK5 removed).IsTree) : removedᶜ.card ≤ 3 := by
  let left := removedᶜ.filter fun u : Fin 9 => u.val ≤ 4
  let right := removedᶜ.filter fun u : Fin 9 => 5 ≤ u.val
  have hLeft (u : Fin 9) : u ∈ left ↔ u ∉ removed ∧ u.val ≤ 4 := by simp [left]
  have hRight (u : Fin 9) : u ∈ right ↔ u ∉ removed ∧ 5 ≤ u.val := by simp [right]
  have hPartition : left.card + right.card = removedᶜ.card := by
    have hFilter : (removedᶜ.filter fun u : Fin 9 => ¬ u.val ≤ 4) = right :=
      filter_congr fun u _ => by omega
    rw [← hFilter]
    exact card_filter_add_card_filter_not (fun u : Fin 9 => u.val ≤ 4)
  have hLeftCard : left.card ≤ 2 :=
    survivor_clique_card_le_two hTree (fun u hu => ((hLeft u).mp hu).1)
      (fun u hu v hv huv => ⟨huv, Or.inl ⟨((hLeft u).mp hu).2, ((hLeft v).mp hv).2⟩⟩)
  have hRightClique (s : Finset (Fin 9))
      (hSide : ∀ u ∈ s, u ∉ removed ∧ (u.val = 0 ∨ 5 ≤ u.val)) : s.card ≤ 2 :=
    survivor_clique_card_le_two hTree (fun u hu => (hSide u hu).1)
      (fun u hu v hv huv => ⟨huv, Or.inr ⟨(hSide u hu).2, (hSide v hv).2⟩⟩)
  by_cases hZero : (0 : Fin 9) ∈ removed
  · have hRightCard : right.card ≤ 2 :=
      hRightClique right fun u hu => ⟨((hRight u).mp hu).1, Or.inr ((hRight u).mp hu).2⟩
    by_contra! tooMany
    have hLeftPos : 0 < left.card := by omega
    have hRightPos : 0 < right.card := by omega
    obtain ⟨u, hu⟩ := card_pos.mp hLeftPos
    obtain ⟨v, hv⟩ := card_pos.mp hRightPos
    obtain ⟨walk⟩ := hTree.connected ⟨u, ((hLeft u).mp hu).1⟩ ⟨v, ((hRight v).mp hv).1⟩
    have hvLeft : v.val ≤ 4 := (walk_stays_on_side hZero walk).mp ((hLeft u).mp hu).2
    have hvRight := ((hRight v).mp hv).2
    omega
  · have hZeroRight : (0 : Fin 9) ∉ right := by
      intro h
      have := ((hRight 0).mp h).2
      exact (by decide : ¬ (5 ≤ (0 : Fin 9).val)) this
    have hRightWithZero : (insert 0 right).card ≤ 2 := by
      apply hRightClique
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hZero, Or.inl rfl⟩
      · exact ⟨((hRight u).mp hu).1, Or.inr ((hRight u).mp hu).2⟩
    rw [card_insert_of_notMem hZeroRight] at hRightWithZero
    omega

private theorem gluedK5_isApexTree : IsApexTree gluedK5 6 := by
  refine ⟨⟨pathDeletion, by decide, pathDeletion_isTree⟩, ?_⟩
  intro removed hSmall hTree
  have hSurvivors := gluedK5_tree_survivors_le_three removed hTree
  have hTotal := card_compl_add_card removed
  rw [Fintype.card_fin] at hTotal
  omega

/-- The order-nine global bound supplies maximality for the counterexample. -/
private theorem refute_of_global_bound
    (bound : ∀ G : SimpleGraph (Fin 9), G.Connected → IsApexTree G 6 → wiener G ≤ 52) :
    ¬ claim := by
  intro h
  apply gluedK5_not_iso
  apply h 9 6 (by decide) (by decide) gluedK5 gluedK5_connected gluedK5_isApexTree
  intro H hConnected hApex
  rw [gluedK5_wiener]
  exact bound H hConnected hApex

/-- An induced tree with four vertices would exhibit a deletion of only five vertices. -/
private theorem no_four_vertex_tree {G : SimpleGraph (Fin 9)} (h : IsApexTree G 6)
    {T : SimpleGraph (Fin 4)} (hT : T.IsTree) (e : T ↪g G) : False := by
  classical
  let survivors : Finset (Fin 9) := Finset.univ.map e.toEmbedding
  have hs : (↑survivors : Set (Fin 9)) = Set.range e := by
    simp [survivors, Finset.coe_map]
  have htree : (deleteVertices G survivorsᶜ).IsTree := by
    have hset : {v | v ∉ survivorsᶜ} = Set.range e := by
      rw [← hs]
      ext v
      simp
    let iso : deleteVertices G survivorsᶜ ≃g G.induce (Set.range e) :=
      { toEquiv := Equiv.subtypeEquivRight (Set.ext_iff.mp hset)
        map_rel_iff' := by intros; rfl }
    exact iso.isTree_iff.mpr (e.isoInduceRange.isTree_iff.mp hT)
  have hc : survivors.card = 4 := by simp [survivors]
  apply h.2 _ _ htree
  rw [Finset.card_compl, Fintype.card_fin, hc]
  decide

/-- The three edges of the four-vertex path, specified using its vertex order. -/
private theorem no_induced_path {G : SimpleGraph (Fin 9)} (h : IsApexTree G 6)
    {a b c d : Fin 9} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) : False := by
  have hac' : a ≠ c := fun he => had (by simpa [he] using hcd)
  have had' : a ≠ d := fun he => hbd (by simpa [he] using hab.symm)
  have hbd' : b ≠ d := fun he => had (by simpa [he] using hab)
  let f : Fin 4 → Fin 9 := ![a, b, c, d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hbc.ne, hcd.ne, Ne.symm]
  apply no_four_vertex_tree h (isTree_pathGraph.mpr (by decide))
  refine { toEmbedding := ⟨f, hf⟩, map_rel_iff' := ?_ }
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [f, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
      hac, show ¬ G.Adj c a from fun h' => hac h'.symm, had, show ¬ G.Adj d a from fun h' => had h'.symm,
      hbd, show ¬ G.Adj d b from fun h' => hbd h'.symm]

/-- The claw has vertex 0 as its center. -/
private def claw : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨fun _ _ ⟨hne, hcenter⟩ => ⟨hne.symm, hcenter.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel claw.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))

private theorem claw_isTree : claw.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · rw [connected_iff_exists_forall_reachable]
    use 0
    intro i
    by_cases hi : i = 0
    · subst i
      exact Reachable.rfl
    · exact (show claw.Adj 0 i from ⟨Ne.symm hi, Or.inl rfl⟩).reachable
  · rw [Nat.card_eq_fintype_card, card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_fin]
    have he := two_mul_card_edgeFinset (G := claw)
    have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 => claw.Adj p.1 p.2).card = 6 := by
      decide
    rw [hc] at he
    omega

/-- A center joined to three pairwise nonadjacent, distinct leaves would induce a claw. -/
private theorem no_induced_claw {G : SimpleGraph (Fin 9)} (h : IsApexTree G 6)
    {o a b c : Fin 9} (hoa : G.Adj o a) (hob : G.Adj o b) (hoc : G.Adj o c)
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c)
    (hab' : a ≠ b) (hac' : a ≠ c) (hbc' : b ≠ c) : False := by
  let f : Fin 4 → Fin 9 := ![o, a, b, c]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hoa.ne, hob.ne, hoc.ne, Ne.symm]
  apply no_four_vertex_tree h claw_isTree
  refine { toEmbedding := ⟨f, hf⟩, map_rel_iff' := ?_ }
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [f, claw, hoa, hoa.symm, hob, hob.symm, hoc, hoc.symm,
      hab, show ¬ G.Adj b a from fun h' => hab h'.symm, hac, show ¬ G.Adj c a from fun h' => hac h'.symm,
      hbc, show ¬ G.Adj c b from fun h' => hbc h'.symm]

open scoped Classical

private theorem walk_preserves {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ ⦃u v⦄, G.Adj u v → P u → P v)
    {a b : V} (p : G.Walk a b) (ha : P a) : P b := by
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (hstep h ha)

private theorem exists_crossing_edge {V : Type*} {G : SimpleGraph V} (hG : G.Preconnected)
    (P : V → Prop) {a b : V} (ha : P a) (hb : ¬ P b) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v := by
  classical
  by_contra h
  obtain ⟨p⟩ := hG a b
  have step ⦃u v : V⦄ (huv : G.Adj u v) (hu : P u) : P v :=
    by_contra fun hv => h ⟨u, v, hu, hv, huv⟩
  exact hb (walk_preserves (P := P) step p ha)

private theorem card_vertex_subset (S : Finset (Fin 9)) :
    Fintype.card (↑S : Set (Fin 9)) = S.card := by
  rw [← Set.toFinset_card, Finset.toFinset_coe]

private theorem exists_nonedge {G : SimpleGraph (Fin 9)} (h : IsApexTree G 6) :
    ∃ a b, a ≠ b ∧ ¬ G.Adj a b := by
  classical
  by_contra hcomplete
  have heq : G = ⊤ := by
    ext a b
    change G.Adj a b ↔ a ≠ b
    exact ⟨Adj.ne, fun hne => by_contra fun hna => hcomplete ⟨a, b, hne, hna⟩⟩
  obtain ⟨removed, hr, htree⟩ := h.1
  have hset : {v | v ∉ removed} = (↑(removedᶜ) : Set (Fin 9)) := by
    ext v
    simp
  have hv : Fintype.card (↑(removedᶜ) : Set (Fin 9)) = 3 := by
    rw [card_vertex_subset, Finset.card_compl, Fintype.card_fin, hr]
  have hedge := (isTree_iff_connected_and_card.mp htree).2
  have htop : deleteVertices G removed = ⊤ := by
    rw [heq]
    ext a b
    change a.val ≠ b.val ↔ a ≠ b
    exact Subtype.coe_injective.ne_iff
  rw [htop, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
    Nat.card_eq_fintype_card] at hedge
  have hc : Fintype.card {v : Fin 9 // v ∉ removed} = 3 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (Set.ext_iff.mp hset))).trans hv
  rw [hc] at hedge
  norm_num at hedge

private theorem pair_disconnected {G : SimpleGraph (Fin 9)} {a b : Fin 9}
    (hne : a ≠ b) (hn : ¬ G.Adj a b) :
    ¬ (G.induce (↑({a, b} : Finset (Fin 9)) : Set (Fin 9))).Preconnected := by
  let S : Finset (Fin 9) := {a, b}
  let x : (↑S : Set (Fin 9)) := ⟨a, by simp [S]⟩
  let y : (↑S : Set (Fin 9)) := ⟨b, by simp [S]⟩
  intro hG
  obtain ⟨u, v, hu, hv, huv⟩ :=
    exists_crossing_edge hG (fun z => z.val = a) (a := x) (b := y) rfl (Ne.symm hne)
  have hvb : v.val = b := by
    have hm : v.val ∈ S := v.property
    simp only [S, mem_insert, mem_singleton] at hm
    exact hm.resolve_left hv
  have huv' : G.Adj u.val v.val := huv
  exact hn (by simpa [hu, hvb] using huv')

/-- A maximum-cardinality disconnected induced set gives a complete join in a
connected, noncomplete graph with no induced four-vertex path. -/
private theorem maximal_disconnected_join {G : SimpleGraph (Fin 9)} (hc : G.Connected)
    (h : IsApexTree G 6) :
    ∃ S : Finset (Fin 9), S.Nonempty ∧ (Sᶜ : Finset (Fin 9)).Nonempty ∧
      ¬ (G.induce (↑S : Set (Fin 9))).Preconnected ∧
      (∀ T : Finset (Fin 9), ¬ (G.induce (↑T : Set (Fin 9))).Preconnected →
        T.card ≤ S.card) ∧
      ∀ x ∈ S, ∀ y ∉ S, G.Adj x y := by
  classical
  obtain ⟨a, b, hab, hn⟩ := exists_nonedge h
  let candidates := (Finset.univ : Finset (Finset (Fin 9))).filter
    (fun S : Finset (Fin 9) => ¬ (G.induce (↑S : Set (Fin 9))).Preconnected)
  have hcand : candidates.Nonempty :=
    ⟨{a, b}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair_disconnected hab hn⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card hcand
  have hdis := (Finset.mem_filter.mp hS).2
  have hmax' (T : Finset (Fin 9)) (ht : ¬ (G.induce (↑T : Set (Fin 9))).Preconnected) :
      T.card ≤ S.card := hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have hproper : (Sᶜ : Finset (Fin 9)).Nonempty := by
    by_contra h'
    have he : S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro z
      by_contra hz
      exact h' ⟨z, Finset.mem_compl.mpr hz⟩
    apply hdis
    rw [he, Finset.coe_univ]
    exact G.induceUnivIso.preconnected_iff.mpr hc.preconnected
  have hnonempty : S.Nonempty := by
    by_contra hnS
    apply hdis
    intro u
    exact (hnS ⟨u.val, u.property⟩).elim
  refine ⟨S, hnonempty, hproper, hdis, hmax', ?_⟩
  intro x hx y hy
  by_contra hxy
  let base : (↑S : Set (Fin 9)) := ⟨x, hx⟩
  obtain ⟨w, hw⟩ : ∃ w, ¬ (G.induce (↑S : Set (Fin 9))).Reachable base w := by
    by_contra he
    have hreach (p : (↑S : Set (Fin 9))) : (G.induce (↑S : Set (Fin 9))).Reachable base p :=
      by_contra fun hr => he ⟨p, hr⟩
    exact hdis (fun s t => (hreach s).symm.trans (hreach t))
  let inComponent (z : Fin 9) : Prop :=
    ∃ hz : z ∈ S, (G.induce (↑S : Set (Fin 9))).Reachable base ⟨z, hz⟩
  have hbase : inComponent x := ⟨hx, Reachable.rfl⟩
  have hw' : ¬ inComponent w.val := fun ⟨_, hr⟩ => hw hr
  have closes {p q : Fin 9} (hpq : G.Adj p q) (hq : q ∈ S) (hp : inComponent p) :
      inComponent q := by
    obtain ⟨hp, hr⟩ := hp
    exact ⟨hq, hr.trans (show (G.induce (↑S : Set (Fin 9))).Adj
      ⟨p, hp⟩ ⟨q, hq⟩ from hpq).reachable⟩
  let T : Finset (Fin 9) := insert y S
  have hT : (G.induce (↑T : Set (Fin 9))).Preconnected := by
    by_contra hnT
    have hb := hmax' T hnT
    rw [show T.card = S.card + 1 from Finset.card_insert_of_notMem hy] at hb
    omega
  have liftS (p : (↑S : Set (Fin 9))) : p.val ∈ T :=
    Finset.mem_insert_of_mem p.property
  let xt : (↑T : Set (Fin 9)) := ⟨x, liftS base⟩
  let wt : (↑T : Set (Fin 9)) := ⟨w.val, liftS w⟩
  let yt : (↑T : Set (Fin 9)) := ⟨y, Finset.mem_insert_self y S⟩
  -- Follow a path in the enlarged set until it exits the nonneighbors in the base component.
  obtain ⟨p, q, ⟨hp, hpyn⟩, hq, hpq⟩ := exists_crossing_edge hT
    (fun z => inComponent z.val ∧ ¬ G.Adj z.val y) (a := xt) (b := wt)
    ⟨hbase, hxy⟩ (fun hz => hw' hz.1)
  have hpq' : G.Adj p.val q.val := hpq
  have hqS : q.val ∈ S := by
    rcases Finset.mem_insert.mp q.property with he | he
    · exact False.elim (hpyn (by simpa only [he] using hpq'))
    · exact he
  have hqc := closes hpq' hqS hp
  have hqy : G.Adj q.val y := by
    by_contra hn
    exact hq ⟨hqc, hn⟩
  -- An edge leaving the other components can only go to the newly added vertex.
  obtain ⟨r, s, ⟨hrS, hr⟩, hs, hrs⟩ := exists_crossing_edge hT
    (fun z => z.val ∈ S ∧ ¬ inComponent z.val) (a := wt) (b := yt)
    ⟨w.property, hw'⟩ (fun hz => hy hz.1)
  have hrs' : G.Adj r.val s.val := hrs
  have hsy : s.val = y := by
    rcases Finset.mem_insert.mp s.property with he | he
    · exact he
    · exfalso
      apply hs
      exact ⟨he, fun hsc => hr (closes hrs'.symm hrS hsc)⟩
  have hry : G.Adj r.val y := by simpa only [hsy] using hrs'
  exact no_induced_path h hpq' hqy hry.symm hpyn
    (fun hpr => hr (closes hpr hrS hp)) (fun hqr => hr (closes hqr hrS hqc))

/-- A set with a common neighbor outside it has triangle-free induced complement. -/
private theorem cliqueFree_compl_induce {G : SimpleGraph (Fin 9)} (h : IsApexTree G 6)
    (S : Set (Fin 9)) {y : Fin 9} (hy : ∀ x ∈ S, G.Adj y x) :
    (Gᶜ.induce S).CliqueFree 3 := by
  classical
  by_contra hn
  let e := (Gᶜ.induce S).topEmbeddingOfNotCliqueFree hn
  have adj {i j : Fin 3} (hij : i ≠ j) : Gᶜ.Adj (e i).val (e j).val :=
    e.map_adj_iff.mpr hij
  have hab := (compl_adj _ _ _).mp (adj (i := 0) (j := 1) (by decide))
  have hac := (compl_adj _ _ _).mp (adj (i := 0) (j := 2) (by decide))
  have hbc := (compl_adj _ _ _).mp (adj (i := 1) (j := 2) (by decide))
  exact no_induced_claw h (hy _ (e 0).property) (hy _ (e 1).property) (hy _ (e 2).property)
    hab.2 hac.2 hbc.2 hab.1 hac.1 hbc.1

private theorem card_increasing_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card =
      G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact mem_edgeFinset.mpr (mem_filter.mp hp).2.2
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2.1
    have hq' := (mem_filter.mp hq).2.1
    rcases Sym2.mk_eq_mk_iff.mp he with he' | he'
    · exact he'
    · rw [he'] at hp'
      exact (lt_asymm hq' hp').elim
  · intro e he
    obtain ⟨u, v⟩ := e
    have huv : G.Adj u v := mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hlt, huv⟩, rfl⟩
    · exact ⟨(v, u), mem_filter.mpr ⟨mem_univ _, hgt, huv.symm⟩, Sym2.eq_swap⟩

private theorem dist_of_complete_join {G : SimpleGraph (Fin 9)} (hc : G.Connected)
    {S : Finset (Fin 9)} (hS : S.Nonempty) (hSc : (Sᶜ : Finset (Fin 9)).Nonempty)
    (hj : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y) {x y : Fin 9} (hne : x ≠ y) :
    G.dist x y = 1 + (if Gᶜ.Adj x y then 1 else 0) := by
  by_cases hadj : G.Adj x y
  · simp [dist_eq_one_iff_adj.mpr hadj, compl_adj, hadj]
  have hx_y : x ∈ S ↔ y ∈ S :=
    ⟨fun hx => by_contra fun hy => hadj (hj x hx y hy),
      fun hy => by_contra fun hx => hadj (hj y hy x hx).symm⟩
  have hcommon : ∃ z, G.Adj x z ∧ G.Adj z y := by
    by_cases hx : x ∈ S
    · obtain ⟨z, hz⟩ := hSc
      have hz' := Finset.mem_compl.mp hz
      exact ⟨z, hj x hx z hz', (hj y (hx_y.mp hx) z hz').symm⟩
    · obtain ⟨z, hz⟩ := hS
      exact ⟨z, (hj z hz x hx).symm, hj z hz y (fun hy => hx (hx_y.mpr hy))⟩
  obtain ⟨z, hxz, hzy⟩ := hcommon
  have hd : G.dist x y ≤ 2 := by
    simpa using dist_le (Walk.cons hxz (Walk.cons hzy Walk.nil))
  have hd0 : G.dist x y ≠ 0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, hc x y⟩
  have hd1 : G.dist x y ≠ 1 := fun he => hadj (dist_eq_one_iff_adj.mp he)
  rw [ite_eq_left ((compl_adj G x y).mpr ⟨hne, hadj⟩)]
  omega

private theorem wiener_of_complete_join {G : SimpleGraph (Fin 9)} (hc : G.Connected)
    {S : Finset (Fin 9)} (hS : S.Nonempty) (hSc : (Sᶜ : Finset (Fin 9)).Nonempty)
    (hj : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y) :
    wiener G = 36 + Gᶜ.edgeFinset.card := by
  let pairs := (univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2)
  have hpair : pairs.card = 36 := by decide
  have hs : (pairs.filter (fun p => Gᶜ.Adj p.1 p.2)).card = Gᶜ.edgeFinset.card := by
    simpa only [pairs, Finset.filter_filter] using card_increasing_adj Gᶜ
  calc
    wiener G = ∑ p ∈ pairs, G.dist p.1 p.2 := by
      unfold wiener
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ p ∈ pairs, (1 + if Gᶜ.Adj p.1 p.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact dist_of_complete_join hc hS hSc hj (ne_of_lt (mem_filter.mp hp).2)
    _ = 36 + Gᶜ.edgeFinset.card := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, hs]
      simp [hpair]

private theorem card_compl_edges_of_complete_join {G : SimpleGraph (Fin 9)}
    {S : Finset (Fin 9)} (hj : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y) :
    Gᶜ.edgeFinset.card =
      (Gᶜ.induce (↑S : Set (Fin 9))).edgeFinset.card +
      (Gᶜ.induce (↑(Sᶜ : Finset (Fin 9)) : Set (Fin 9))).edgeFinset.card := by
  rw [← card_filter_edgeFinset_toFinset_subset (G := Gᶜ) S,
    ← card_filter_edgeFinset_toFinset_subset (G := Gᶜ) Sᶜ]
  have hfilters :
      (Gᶜ.edgeFinset.filter fun e => ¬ e.toFinset ⊆ S) =
      (Gᶜ.edgeFinset.filter fun e => e.toFinset ⊆ Sᶜ) := by
    ext e
    obtain ⟨u, v⟩ := e
    simp only [Finset.mem_filter, mem_edgeFinset, and_congr_right_iff]
    intro he
    have hside : u ∈ S ↔ v ∈ S := by
      exact ⟨fun hu => by_contra fun hv => ((compl_adj _ _ _).mp he).2 (hj u hu v hv),
        fun hv => by_contra fun hu => ((compl_adj _ _ _).mp he).2 (hj v hv u hu).symm⟩
    simp [Finset.subset_iff, Sym2.mem_iff, hside]
  rw [← hfilters, Finset.card_filter_add_card_filter_not]

private theorem four_mul_card_edges_le_sq {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj]
    (h : H.CliqueFree 3) : 4 * H.edgeFinset.card ≤ (Fintype.card V)^2 := by
  have he := CliqueFree.card_edgeFinset_le (r := 2) h
  have hb := mul_turanNumber_le (n := Fintype.card V) (r := 2)
  omega

private theorem split_arithmetic (a b e f : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = 9) (he : 4 * e ≤ a^2) (hf : 4 * f ≤ b^2) : e + f ≤ 16 := by
  have hb' : b = 9 - a := by omega
  have hfinite : ∀ i : Fin 9, 0 < i.val → i.val^2 / 4 + (9 - i.val)^2 / 4 ≤ 16 := by
    decide
  have hbounds := hfinite ⟨a, by omega⟩ ha
  change a^2 / 4 + (9 - a)^2 / 4 ≤ 16 at hbounds
  rw [← hb'] at hbounds
  omega

/-- The complement of every connected nine-vertex graph of exact apex index six
has at most sixteen edges. -/
private theorem card_compl_edges_le_sixteen {G : SimpleGraph (Fin 9)} (hc : G.Connected)
    (h : IsApexTree G 6) : Gᶜ.edgeFinset.card ≤ 16 := by
  obtain ⟨S, hS, hSc, _, _, hj⟩ := maximal_disconnected_join hc h
  let T : Finset (Fin 9) := Sᶜ
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hSc
  have hleft := cliqueFree_compl_induce h (↑S : Set (Fin 9))
    (fun z hz => (hj z hz y (Finset.mem_compl.mp hy)).symm)
  have hright := cliqueFree_compl_induce h (↑T : Set (Fin 9))
    (fun z hz => hj x hx z (Finset.mem_compl.mp hz))
  have hl := four_mul_card_edges_le_sq _ hleft
  have hr := four_mul_card_edges_le_sq _ hright
  rw [card_vertex_subset] at hl hr
  have hcS := Finset.card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
  have hcT := Finset.card_pos.mpr (show T.Nonempty from ⟨y, hy⟩)
  have hsum : S.card + T.card = 9 := by
    have hn : S.card ≤ 9 := by simpa using Finset.card_le_univ S
    have ht : T.card = 9 - S.card := by simp [T, Finset.card_compl]
    omega
  rw [card_compl_edges_of_complete_join hj]
  exact split_arithmetic _ _ _ _ hcS hcT hsum hl hr

/-- Global Wiener-index comparison at order nine and exact apex index six. -/
private theorem wiener_le_52 {G : SimpleGraph (Fin 9)} (hc : G.Connected)
    (h : IsApexTree G 6) : wiener G ≤ 52 := by
  obtain ⟨S, hS, hSc, _, _, hj⟩ := maximal_disconnected_join hc h
  have he := card_compl_edges_le_sixteen hc h
  rw [wiener_of_complete_join hc hS hSc hj]
  omega

/-- The nine-vertex witness attains the global bound and has the wrong edge count. -/
theorem result : ¬ claim :=
  refute_of_global_bound fun _ hc ha => wiener_le_52 hc ha

end D5.S3.Combinatorics.Graph.Distances.ApexWienerRefutation
