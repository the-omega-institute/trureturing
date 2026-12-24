/- GID: D5/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Signed fibres of actual covered successor maps on finite forests. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-!
# Covered successor maps on forests

The fibre consists of actual functions into `Option V`. Opposite arrows are allowed,
indegree is unrestricted, and an unmarked vertex may be a sink. The sign counts
unordered mutual edges once. The source is Ying Cao and Houshan Fu,
*Negative edge correlation in complete bipartite graphs*, arXiv:2610.36749v1,
Lemma 3.2 (CC BY 4.0). Only its fixed-forest fibre is considered here.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {H : SimpleGraph V} {W : Set V}

/-- The three literal conditions on the source-defined successor function. -/
def Lawful (H : SimpleGraph V) (W : Set V) (f : V → Option V) : Prop :=
  (∀ v u, f v = some u → H.Adj v u) ∧
  (∀ v ∈ W, f v = none) ∧
  (∀ u v, H.Adj u v → f u = some v ∨ f v = some u)

/-- Actual lawful functions, with no root data supplied. -/
abbrev Assignment (H : SimpleGraph V) (W : Set V) := {f : V → Option V // Lawful H W f}

/-- The graph of opposite arrows. Its edges are unordered. -/
def mutualGraph (H : SimpleGraph V) (f : Assignment H W) : SimpleGraph V where
  Adj u v := f.val u = some v ∧ f.val v = some u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => H.irrefl (f.property.1 u u h.1)⟩

/-- The number of unordered mutual edges, including zero on the empty carrier. -/
noncomputable def mutualCount [Finite V] (f : Assignment H W) : ℕ :=
  Nat.card (mutualGraph H f).edgeSet

/-- The integer sign of the literal assignment. -/
noncomputable def weight [Finite V] (f : Assignment H W) : ℤ := (-1) ^ mutualCount f

/-- The finite sum over all actual lawful maps. -/
noncomputable def signedMass [Fintype V] (H : SimpleGraph V) (W : Set V) : ℤ := by
  classical
  exact ∑ f : Assignment H W, weight f

/-- Marks are separated exactly when each actual connected component has at most one. -/
def Separated (H : SimpleGraph V) (W : Set V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, H.Reachable u v → u = v

private theorem outgoing_mem_sink_path {f : V → Option V} (hf : Lawful H W f)
    {r x : V} (q : H.Walk x r) (hr : f r = none) (hq : q.IsPath)
    {y : V} (hy : f x = some y) : y ∈ q.support := by
  induction q generalizing y with
  | nil => simp [hr] at hy
  | @cons x z r hxz q ih =>
    have hq' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hq
    have hn : f z ≠ some x := fun hx => hq'.2 (ih hr hq'.1 hx)
    have hx : f x = some z := (hf.2.2 x z hxz).resolve_right hn
    have : y = z := Option.some.inj (hy.symm.trans hx)
    subst y
    exact List.mem_cons_of_mem _ q.start_mem_support

/-- Coverage propagates backwards along a simple path terminating at a sink. -/
private theorem path_to_sink_forces {f : V → Option V} (hf : Lawful H W f)
    {r : V} (hr : f r = none) {u v : V} (h : H.Adj u v) (p : H.Walk v r)
    (hp : (p.cons h).IsPath) : f u = some v := by
  have hp' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
  exact (hf.2.2 u v h).resolve_right
    (fun hv => hp'.2 (outgoing_mem_sink_path hf p hr hp'.1 hv))

/-- Two actual covered maps with a common sink agree on its entire connected component. -/
private theorem eq_of_common_sink {f g : V → Option V} (hf : Lawful H W f)
    (hg : Lawful H W g) {r x : V} (hfr : f r = none) (hgr : g r = none)
    (hx : H.Reachable x r) : f x = g x := by
  obtain ⟨p, hp⟩ := hx.exists_isPath
  cases p with
  | nil => exact hfr.trans hgr.symm
  | cons h p =>
    exact (path_to_sink_forces hf hfr h p hp).trans
      (path_to_sink_forces hg hgr h p hp).symm

/-- A lawful map cannot have two distinct reachable sinks. -/
private theorem sinks_eq_of_reachable {f : V → Option V} (hf : Lawful H W f)
    {r s : V} (hr : f r = none) (hs : f s = none) (hrs : H.Reachable r s) : r = s := by
  obtain ⟨p, hp⟩ := hrs.exists_isPath
  cases p with
  | nil => rfl
  | cons h p =>
    have hh := path_to_sink_forces hf hs h p hp
    rw [hr] at hh
    cases hh

/-- Incompatible marks make the actual fibre empty, without any acyclicity assumption. -/
private theorem assignment_implies_separated (f : Assignment H W) : Separated H W := by
  intro u hu v hv huv
  exact sinks_eq_of_reachable f.property (f.property.2.1 u hu)
    (f.property.2.1 v hv) huv

private theorem no_mutual_of_sink {f : V → Option V} (hf : Lawful H W f)
    {r x y : V} (hr : f r = none) (hx : H.Reachable x r)
    (hxy : f x = some y) (hyx : f y = some x) : False := by
  obtain ⟨p, hp⟩ := hx.exists_isPath
  cases p with
  | nil => simp [hr] at hxy
  | cons h p =>
    have hz : y = _ := Option.some.inj (hxy.symm.trans (path_to_sink_forces hf hr h p hp))
    subst y
    have hp' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    exact hp'.2 (outgoing_mem_sink_path hf p hr hp'.1 hyx)

open scoped Classical in
/-- Removing one arrow of a mutual pair preserves every edge's coverage. -/
private theorem erase_lawful {f : V → Option V} (hf : Lawful H W f)
    {u v : V} (huv : f u = some v) (hvu : f v = some u) :
    Lawful H W (Function.update f u none) := by
  classical
  have hne : u ≠ v := (hf.1 u v huv).ne
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = u
    · simp [hx] at hxy
    · exact hf.1 x y (by simpa [Function.update_of_ne hx] using hxy)
  · intro x hx
    by_cases he : x = u
    · simp [he]
    · simpa [Function.update_of_ne he] using hf.2.1 x hx
  · intro x y hxy
    by_cases hx : x = u
    · subst x
      right
      have hy : y ≠ u := hxy.ne'
      rw [Function.update_of_ne hy]
      rcases hf.2.2 u y hxy with h | h
      · have : y = v := Option.some.inj (h.symm.trans huv)
        simpa [this] using hvu
      · exact h
    · by_cases hy : y = u
      · subst y
        left
        rw [Function.update_of_ne hx]
        rcases hf.2.2 x u hxy with h | h
        · exact h
        · have : x = v := Option.some.inj (h.symm.trans huv)
          simpa [this] using hvu
      · simpa [Function.update_of_ne hx, Function.update_of_ne hy] using hf.2.2 x y hxy

/-- A mutual pair determines a covered map on its component. -/
private theorem eq_of_common_mutual {f g : V → Option V} (hf : Lawful H W f)
    (hg : Lawful H W g) {u v x : V} (hfu : f u = some v) (hfv : f v = some u)
    (hgu : g u = some v) (hgv : g v = some u) (hx : H.Reachable x u) : f x = g x := by
  classical
  by_cases he : x = u
  · subst x
    exact hfu.trans hgu.symm
  · have h := eq_of_common_sink (erase_lawful hf hfu hfv) (erase_lawful hg hgu hgv)
      (r := u) (by simp) (by simp) hx
    simpa [Function.update_of_ne he] using h

/-- The unique simple path towards the selected vertex, constructed from the tree API. -/
noncomputable def rootPath (hT : H.IsTree) (r v : V) : H.Walk v r :=
  Classical.choose (hT.existsUnique_path v r)

private theorem rootPath_isPath (hT : H.IsTree) (r v : V) :
    (rootPath hT r v).IsPath := (Classical.choose_spec (hT.existsUnique_path v r)).1

private theorem rootPath_self (hT : H.IsTree) (r : V) :
    rootPath hT r r = .nil := by
  exact (Classical.choose_spec (hT.existsUnique_path r r)).2 _ .nil |>.symm

/-- The actual Option map directing each vertex towards a selected sink. -/
noncomputable def rootMap (hT : H.IsTree) (r : V) (v : V) : Option V := by
  classical
  exact if v = r then none else some (rootPath hT r v).snd

private theorem rootMap_adj_mem (hT : H.IsTree) (r : V) {u v : V}
    (huv : H.Adj u v) (hv : v ∈ (rootPath hT r u).support) :
    rootMap hT r u = some v := by
  classical
  have hne : u ≠ r := by
    intro he
    subst u
    rw [rootPath_self] at hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact huv.ne hv.symm
  have hs := hT.isAcyclic.eq_snd_of_adj_start (rootPath_isPath hT r u) huv hv
  simp only [rootMap, ite_eq_right hne, hs]

/-- Unique-path construction supplies coverage, including both orientations in its target. -/
private theorem rootMap_lawful (hT : H.IsTree) (r : V) : Lawful H (∅ : Set V) (rootMap hT r) := by
  classical
  refine ⟨?_, by simp, ?_⟩
  · intro v u hv
    by_cases he : v = r
    · simp [rootMap, he] at hv
    · simp only [rootMap, ite_eq_right he, Option.some.injEq] at hv
      subst u
      exact (rootPath hT r v).adj_snd (SimpleGraph.Walk.not_nil_of_ne he)
  · intro u v huv
    by_cases hv : v ∈ (rootPath hT r u).support
    · exact Or.inl (rootMap_adj_mem hT r huv hv)
    · right
      apply rootMap_adj_mem hT r huv.symm
      have hh := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (rootPath_isPath hT r v).reverse (rootPath_isPath hT r u).reverse huv.symm
        (by simpa using hv)
      simpa using hh

/-- Sink reconstruction is equality of actual functions, not a supplied classification. -/
private theorem eq_rootMap_of_sink (hT : H.IsTree) {f : V → Option V} (hf : Lawful H W f)
    {r : V} (hr : f r = none) : f = rootMap hT r := by
  classical
  funext x
  apply eq_of_common_sink hf
    (show Lawful H W (rootMap hT r) from ⟨(rootMap_lawful hT r).1,
      fun v hv => by
        have he : v = r := sinks_eq_of_reachable hf (hf.2.1 v hv) hr (hT.connected v r)
        simp [rootMap, he], (rootMap_lawful hT r).2.2⟩) hr
    (by simp [rootMap]) (hT.connected x r)

private theorem rootMap_none_iff (hT : H.IsTree) (r x : V) :
    rootMap hT r x = none ↔ x = r := by
  classical
  simp [rootMap]

private theorem rootMap_neighbor (hT : H.IsTree) {u v : V} (h : H.Adj u v) :
    rootMap hT u v = some u := by
  rcases (rootMap_lawful hT u).2.2 u v h with hh | hh
  · simp [rootMap] at hh
  · exact hh

private theorem rootMap_no_mutual (hT : H.IsTree) (r x y : V) :
    ¬(rootMap hT r x = some y ∧ rootMap hT r y = some x) := by
  rintro ⟨hxy, hyx⟩
  exact no_mutual_of_sink (rootMap_lawful hT r) (by simp [rootMap])
    (hT.connected x r) hxy hyx

/-- An edge-rooted map adds just the missing arrow at the vertex root. -/
noncomputable def edgeMap (hT : H.IsTree) (u v : V) : V → Option V := by
  classical
  exact Function.update (rootMap hT u) u (some v)

private theorem edgeMap_lawful (hT : H.IsTree) {u v : V} (huv : H.Adj u v) :
    Lawful H (∅ : Set V) (edgeMap hT u v) := by
  classical
  refine ⟨?_, by simp, ?_⟩
  · intro x y hxy
    by_cases hx : x = u
    · subst x
      simp only [edgeMap, Function.update_self, Option.some.injEq] at hxy
      simpa [← hxy] using huv
    · exact (rootMap_lawful hT u).1 x y (by simpa [edgeMap, hx] using hxy)
  · intro x y hxy
    rcases (rootMap_lawful hT u).2.2 x y hxy with h | h
    · left
      have hx : x ≠ u := by intro he; simp [rootMap, he] at h
      simpa [edgeMap, hx] using h
    · right
      have hy : y ≠ u := by intro he; simp [rootMap, he] at h
      simpa [edgeMap, hy] using h

private theorem edgeMap_mutual (hT : H.IsTree) {u v : V} (huv : H.Adj u v) :
    edgeMap hT u v u = some v ∧ edgeMap hT u v v = some u := by
  classical
  exact ⟨by simp [edgeMap], by simpa [edgeMap, huv.ne'] using rootMap_neighbor hT huv⟩

private theorem edgeMap_mutual_iff (hT : H.IsTree) {u v x y : V} (huv : H.Adj u v) :
    (edgeMap hT u v x = some y ∧ edgeMap hT u v y = some x) ↔
      s(x, y) = s(u, v) := by
  classical
  constructor
  · rintro ⟨hxy, hyx⟩
    by_cases hx : x = u
    · subst x
      have : y = v := by simpa [edgeMap] using hxy.symm
      simp [this]
    · by_cases hy : y = u
      · subst y
        have : x = v := by simpa [edgeMap] using hyx.symm
        simp [this, Sym2.eq_swap]
      · exact False.elim (rootMap_no_mutual hT u x y
          ⟨by simpa [edgeMap, hx] using hxy, by simpa [edgeMap, hy] using hyx⟩)
  · intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edgeMap_mutual hT huv
    · exact (edgeMap_mutual hT huv).symm

private theorem exists_sink_or_mutual [Finite V] (hT : H.IsTree)
    (f : Assignment H W) : (∃ r, f.val r = none) ∨
      ∃ u v, f.val u = some v ∧ f.val v = some u := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_contra hh
  have hs : ∀ r, f.val r ≠ none := by
    intro r hr
    exact hh (Or.inl ⟨r, hr⟩)
  have hm : ∀ u v, ¬(f.val u = some v ∧ f.val v = some u) := by
    intro u v huv
    exact hh (Or.inr ⟨u, v, huv⟩)
  have hn : ∀ x, ∃ y, f.val x = some y := by
    intro x
    cases he : f.val x with
    | none => exact False.elim (hs x he)
    | some y => exact ⟨y, rfl⟩
  choose n hn using hn
  let e : V → H.edgeSet := fun x => ⟨s(x, n x), f.property.1 x (n x) (hn x)⟩
  have hi : Function.Injective e := by
    intro x y he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
    · exact h.1
    · exact False.elim (hm x y ⟨by simpa [h.2] using hn x, by simpa [← h.1] using hn y⟩)
  have hc := Fintype.card_le_of_injective e hi
  have ht := hT.card_edgeFinset
  rw [H.edgeFinset_card] at ht
  omega

private theorem edge_out_adj (e : H.edgeSet) : H.Adj e.val.out.1 e.val.out.2 := by
  rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
  exact e.property

/-- Realization uses actual functions; unordered edges use a representative only internally. -/
private noncomputable def treeRealize (hT : H.IsTree) : V ⊕ H.edgeSet → Assignment H (∅ : Set V)
  | .inl r => ⟨rootMap hT r, rootMap_lawful hT r⟩
  | .inr e => ⟨edgeMap hT e.val.out.1 e.val.out.2, edgeMap_lawful hT (edge_out_adj e)⟩

private theorem treeRealize_injective (hT : H.IsTree) : Function.Injective (treeRealize hT) := by
  classical
  intro a b hab
  have hab' := congrArg Subtype.val hab
  cases a with
  | inl r =>
    cases b with
    | inl s =>
      change rootMap hT r = rootMap hT s at hab'
      have hs : rootMap hT s r = none := by
        rw [← hab']
        simp [rootMap]
      exact congrArg Sum.inl ((rootMap_none_iff hT s r).mp hs)
    | inr e =>
      have hm := edgeMap_mutual hT (edge_out_adj e)
      change rootMap hT r = edgeMap hT e.val.out.1 e.val.out.2 at hab'
      rw [← hab'] at hm
      exact False.elim (rootMap_no_mutual hT r _ _ hm)
  | inr e =>
    cases b with
    | inl r =>
      have hm := edgeMap_mutual hT (edge_out_adj e)
      change edgeMap hT e.val.out.1 e.val.out.2 = rootMap hT r at hab'
      rw [hab'] at hm
      exact False.elim (rootMap_no_mutual hT r _ _ hm)
    | inr d =>
      have hm := edgeMap_mutual hT (edge_out_adj e)
      change edgeMap hT e.val.out.1 e.val.out.2 = edgeMap hT d.val.out.1 d.val.out.2 at hab'
      rw [hab'] at hm
      have he := (edgeMap_mutual_iff hT (edge_out_adj d)).mp hm
      rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out] at he
      exact congrArg Sum.inr (Subtype.ext he)

private theorem treeRealize_surjective [Finite V] (hT : H.IsTree) :
    Function.Surjective (treeRealize hT) := by
  classical
  intro f
  rcases exists_sink_or_mutual hT f with ⟨r, hr⟩ | ⟨u, v, huv, hvu⟩
  · refine ⟨.inl r, Subtype.ext ?_⟩
    exact (eq_rootMap_of_sink hT f.property hr).symm
  · let e : H.edgeSet := ⟨s(u, v), f.property.1 u v huv⟩
    refine ⟨.inr e, Subtype.ext ?_⟩
    funext x
    have hm : edgeMap hT e.val.out.1 e.val.out.2 u = some v ∧
        edgeMap hT e.val.out.1 e.val.out.2 v = some u :=
      (edgeMap_mutual_iff hT (edge_out_adj e)).mpr (Sym2.mk_fst_out_snd_out _).symm
    exact eq_of_common_mutual (edgeMap_lawful hT (edge_out_adj e)) f.property
      hm.1 hm.2 huv hvu (hT.connected x u)

/-- The classification is an equivalence with proved inverse laws on raw assignments. -/
private noncomputable def treeEquiv [Fintype V] (hT : H.IsTree) :
    (V ⊕ H.edgeSet) ≃ Assignment H (∅ : Set V) :=
  Equiv.ofBijective (treeRealize hT) ⟨treeRealize_injective hT, treeRealize_surjective hT⟩

private theorem mutualCount_sink [Finite V] (hT : H.IsTree) (f : Assignment H W)
    {r : V} (hr : f.val r = none) : mutualCount f = 0 := by
  have hg : mutualGraph H f = ⊥ := by
    ext x y
    exact ⟨fun h => False.elim (no_mutual_of_sink f.property hr (hT.connected x r) h.1 h.2),
      fun h => False.elim h⟩
  simp [mutualCount, hg, edgeSet_bot]

private theorem mutualCount_edge [Finite V] (hT : H.IsTree) (e : H.edgeSet) :
    mutualCount (treeRealize hT (.inr e)) = 1 := by
  have hg : (mutualGraph H (treeRealize hT (.inr e))).edgeSet = {e.val} := by
    ext z
    induction z using Sym2.ind with
    | h x y =>
      change (edgeMap hT e.val.out.1 e.val.out.2 x = some y ∧
        edgeMap hT e.val.out.1 e.val.out.2 y = some x) ↔ _
      rw [edgeMap_mutual_iff hT (edge_out_adj e), Sym2.mk_fst_out_snd_out]
      rfl
  simp [mutualCount, hg]

/-- The unmarked tree fibre has signed mass its Euler characteristic. -/
private theorem signedMass_tree_empty [Fintype V] (hT : H.IsTree) :
    signedMass H (∅ : Set V) = 1 := by
  classical
  rw [signedMass, ← (treeEquiv hT).sum_comp]
  have hw : ∀ a : V ⊕ H.edgeSet, weight (treeEquiv hT a) =
      Sum.elim (fun _ => (1 : ℤ)) (fun _ => (-1 : ℤ)) a := by
    intro a
    cases a with
    | inl r =>
      rw [weight, mutualCount_sink hT _ (r := r) (by change rootMap hT r r = none; simp [rootMap])]
      rfl
    | inr e =>
      change (-1 : ℤ) ^ mutualCount (treeRealize hT (.inr e)) = -1
      rw [mutualCount_edge]
      simp
  simp_rw [hw]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, mul_neg]
  have hc := hT.card_edgeFinset
  rw [H.edgeFinset_card] at hc
  omega

/-- Bad marks give an empty raw fibre, for any finite graph. -/
private theorem signedMass_of_not_separated [Fintype V] (hW : ¬Separated H W) :
    signedMass H W = 0 := by
  classical
  let : IsEmpty (Assignment H W) := ⟨fun f => hW (assignment_implies_separated f)⟩
  simp [signedMass]

open scoped Classical in
/-- On a tree, a mark forces its actual unique sink; an unmarked tree uses Euler. -/
private theorem signedMass_tree [Fintype V] (hT : H.IsTree) :
    signedMass H W = if Separated H W then 1 else 0 := by
  classical
  by_cases hW : Separated H W
  · rw [ite_eq_left hW]
    by_cases hne : W.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hroot : Lawful H W (rootMap hT r) :=
        ⟨(rootMap_lawful hT r).1, fun x hx => by
          have he := hW x hx r hr (hT.connected x r)
          simp [rootMap, he], (rootMap_lawful hT r).2.2⟩
      let a : Assignment H W := ⟨rootMap hT r, hroot⟩
      have hu : ∀ f : Assignment H W, f = a := by
        intro f
        exact Subtype.ext (eq_rootMap_of_sink hT f.property (f.property.2.1 r hr))
      let : Unique (Assignment H W) := ⟨⟨a⟩, hu⟩
      simp only [signedMass, Fintype.sum_unique]
      change weight a = 1
      rw [weight, mutualCount_sink hT a (r := r) (by simp [a, rootMap])]
      rfl
    · have he : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [he]
      exact signedMass_tree_empty hT
  · rw [ite_eq_right hW]
    exact signedMass_of_not_separated hW

private theorem option_val_injective {α : Type*} {p : α → Prop} :
    Function.Injective (Option.map (Subtype.val : Subtype p → α)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [Subtype.ext_iff]

private def restrictMap (f : Assignment H W) (c : H.ConnectedComponent) (x : c) : Option c :=
  match he : f.val x.val with
  | none => none
  | some y => some ⟨y, c.mem_supp_of_adj_mem_supp x.property (f.property.1 x.val y he)⟩

private theorem restrictMap_val (f : Assignment H W) (c : H.ConnectedComponent) (x : c) :
    Option.map Subtype.val (restrictMap f c x) = f.val x.val := by
  unfold restrictMap
  split <;> simp_all

private theorem restrictMap_some (f : Assignment H W) (c : H.ConnectedComponent) (x y : c) :
    restrictMap f c x = some y ↔ f.val x.val = some y.val := by
  constructor
  · intro hh
    rw [← restrictMap_val f c x, hh]
    rfl
  · intro hh
    apply option_val_injective
    simpa only [restrictMap_val, Option.map_some] using hh

private def restrictAssignment (f : Assignment H W) (c : H.ConnectedComponent) :
    Assignment c.toSimpleGraph (Subtype.val ⁻¹' W) := by
  refine ⟨restrictMap f c, ?_, ?_, ?_⟩
  · intro x y hxy
    exact f.property.1 x.val y.val ((restrictMap_some f c x y).mp hxy)
  · intro x hx
    apply option_val_injective
    simpa only [restrictMap_val, Option.map_none] using f.property.2.1 x.val hx
  · intro x y hxy
    rcases f.property.2.2 x.val y.val hxy with hh | hh
    · exact Or.inl ((restrictMap_some f c x y).mpr hh)
    · exact Or.inr ((restrictMap_some f c y x).mpr hh)

private def glueMap (F : ∀ c : H.ConnectedComponent,
    Assignment c.toSimpleGraph (Subtype.val ⁻¹' W)) (x : V) : Option V :=
  Option.map Subtype.val ((F (H.connectedComponentMk x)).val ⟨x, rfl⟩)

private theorem glueMap_eq (F : ∀ c : H.ConnectedComponent,
    Assignment c.toSimpleGraph (Subtype.val ⁻¹' W)) (c : H.ConnectedComponent) (x : c) :
    glueMap F x.val = Option.map Subtype.val ((F c).val x) := by
  rcases x with ⟨x, hx⟩
  change H.connectedComponentMk x = c at hx
  subst c
  rfl

private def glueAssignment (F : ∀ c : H.ConnectedComponent,
    Assignment c.toSimpleGraph (Subtype.val ⁻¹' W)) : Assignment H W := by
  refine ⟨glueMap F, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases Option.map_eq_some_iff.mp hxy with ⟨z, hz, he⟩
    subst y
    exact (F (H.connectedComponentMk x)).property.1 ⟨x, rfl⟩ z hz
  · intro x hx
    change Option.map Subtype.val ((F (H.connectedComponentMk x)).val ⟨x, rfl⟩) = none
    rw [(F (H.connectedComponentMk x)).property.2.1 ⟨x, rfl⟩ hx]
    rfl
  · intro x y hxy
    let c := H.connectedComponentMk x
    let xx : c := ⟨x, rfl⟩
    let yy : c := ⟨y, (ConnectedComponent.sound hxy.reachable).symm⟩
    rcases (F c).property.2.2 xx yy hxy with h | h
    · left
      rw [show x = xx.val from rfl, glueMap_eq F c xx, h]
      rfl
    · right
      rw [show y = yy.val from rfl, glueMap_eq F c yy, h]
      rfl

/-- Restriction and gluing are inverse on the actual Option-valued maps. -/
private def componentEquiv : Assignment H W ≃
    (∀ c : H.ConnectedComponent, Assignment c.toSimpleGraph (Subtype.val ⁻¹' W)) where
  toFun := restrictAssignment
  invFun := glueAssignment
  left_inv f := by
    apply Subtype.ext
    funext x
    exact restrictMap_val f (H.connectedComponentMk x) ⟨x, rfl⟩
  right_inv F := by
    funext c
    apply Subtype.ext
    funext x
    apply option_val_injective
    exact (restrictMap_val (glueAssignment F) c x).trans (glueMap_eq F c x)

private def mutualEdgeGlue (f : Assignment H W) :
    (Σ c : H.ConnectedComponent, (mutualGraph c.toSimpleGraph (restrictAssignment f c)).edgeSet) →
      (mutualGraph H f).edgeSet := by
  rintro ⟨c, e, he⟩
  refine ⟨e.map Subtype.val, ?_⟩
  induction e using Sym2.ind with
  | h x y =>
    change restrictMap f c x = some y ∧ restrictMap f c y = some x at he
    exact ⟨(restrictMap_some f c x y).mp he.1, (restrictMap_some f c y x).mp he.2⟩

private theorem mutualEdgeGlue_component (f : Assignment H W)
    (a : Σ c : H.ConnectedComponent,
      (mutualGraph c.toSimpleGraph (restrictAssignment f c)).edgeSet) :
    H.connectedComponentMk (mutualEdgeGlue f a).val.out.1 = a.1 := by
  rcases a with ⟨c, e⟩
  have hm := Sym2.out_fst_mem (e.val.map (Subtype.val : c → V))
  obtain ⟨x, hx, he⟩ := Sym2.mem_map.mp hm
  change H.connectedComponentMk (e.val.map Subtype.val).out.1 = c
  rw [← he]
  exact x.property

private theorem mutualEdgeGlue_injective (f : Assignment H W) :
    Function.Injective (mutualEdgeGlue f) := by
  rintro ⟨c, e⟩ ⟨d, g⟩ hab
  have hcd : c = d := (mutualEdgeGlue_component f ⟨c, e⟩).symm.trans
    ((congrArg (fun a : (mutualGraph H f).edgeSet => H.connectedComponentMk a.val.out.1) hab).trans
      (mutualEdgeGlue_component f ⟨d, g⟩))
  subst d
  have heg : e = g := Subtype.ext
    (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab))
  exact congrArg (Sigma.mk c) heg

private theorem mutualEdgeGlue_surjective (f : Assignment H W) :
    Function.Surjective (mutualEdgeGlue f) := by
  intro e
  let u := e.val.out.1
  let v := e.val.out.2
  have hm : f.val u = some v ∧ f.val v = some u := by
    have he := e.property
    rw [← Sym2.mk_fst_out_snd_out e.val] at he
    exact he
  let c := H.connectedComponentMk u
  let x : c := ⟨u, rfl⟩
  let y : c := ⟨v, (ConnectedComponent.sound (f.property.1 u v hm.1).reachable).symm⟩
  refine ⟨⟨c, ⟨s(x, y), ?_⟩⟩, ?_⟩
  · exact ⟨(restrictMap_some f c x y).mpr hm.1, (restrictMap_some f c y x).mpr hm.2⟩
  · apply Subtype.ext
    exact Sym2.mk_fst_out_snd_out e.val

/-- Partition of actual unordered mutual edges, with inverse laws supplied by bijectivity. -/
private noncomputable def mutualEdgeEquiv (f : Assignment H W) :
    (Σ c : H.ConnectedComponent, (mutualGraph c.toSimpleGraph (restrictAssignment f c)).edgeSet) ≃
      (mutualGraph H f).edgeSet :=
  Equiv.ofBijective (mutualEdgeGlue f)
    ⟨mutualEdgeGlue_injective f, mutualEdgeGlue_surjective f⟩

private theorem mutualCount_components [Finite V] [Fintype H.ConnectedComponent]
    (f : Assignment H W) :
    mutualCount f = ∑ c : H.ConnectedComponent, mutualCount (restrictAssignment f c) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  simp only [mutualCount, Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (mutualEdgeEquiv f), Fintype.card_sigma]

private theorem weight_components [Finite V] [Fintype H.ConnectedComponent]
    (f : Assignment H W) :
    weight f = ∏ c : H.ConnectedComponent, weight (restrictAssignment f c) := by
  classical
  simp only [weight, mutualCount_components]
  exact (Finset.prod_pow_eq_pow_sum Finset.univ
    (fun c => mutualCount (restrictAssignment f c)) (-1 : ℤ)).symm

open scoped Classical in
/-- Finite-sum reindexing factors the mass through proved restriction and gluing. -/
private theorem signedMass_components [Fintype V] [Fintype H.ConnectedComponent] :
    signedMass H W = ∏ c : H.ConnectedComponent,
      signedMass c.toSimpleGraph (Subtype.val ⁻¹' W) := by
  classical
  calc
    signedMass H W = ∑ F : ∀ c : H.ConnectedComponent,
        Assignment c.toSimpleGraph (Subtype.val ⁻¹' W), ∏ c, weight (F c) :=
      Fintype.sum_equiv componentEquiv weight (fun F => ∏ c, weight (F c))
        (fun f => weight_components f)
    _ = ∏ c : H.ConnectedComponent,
        ∑ f : Assignment c.toSimpleGraph (Subtype.val ⁻¹' W), weight f :=
      (Fintype.prod_sum (fun (c : H.ConnectedComponent)
        (f : Assignment c.toSimpleGraph (Subtype.val ⁻¹' W)) => weight f)).symm
    _ = ∏ c : H.ConnectedComponent, signedMass c.toSimpleGraph (Subtype.val ⁻¹' W) := by
      apply Finset.prod_congr rfl
      intro c hc
      unfold signedMass
      apply Finset.sum_congr
      · ext f
        simp only [Finset.mem_univ]
      · intro f hf
        rfl

open scoped Classical in
/-- The signed fibre identity for every finite forest, including the empty carrier. -/
theorem signedMass_forest [Fintype V] (hH : H.IsAcyclic) :
    signedMass H W = if Separated H W then 1 else 0 := by
  classical
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  by_cases hW : Separated H W
  · rw [ite_eq_left hW, signedMass_components]
    apply Finset.prod_eq_one
    intro c hc
    rw [signedMass_tree (hH.isTree_connectedComponent c)]
    apply ite_eq_left
    intro u hu v hv huv
    apply Subtype.ext
    exact hW u.val hu v.val hv (c.reachable_of_mem_supp u.property v.property)
  · rw [ite_eq_right hW]
    exact signedMass_of_not_separated hW

end D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
