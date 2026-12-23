/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentModel
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Represents each rooted attachment by a path with leaf bundles at its ends. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

open SimpleGraph
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (cycleVertex cycleVertex_injective mem_cycleSupport_iff residual residual_adj_or_cycle_edge cycleEdge_iff)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath (root_eq_iff_mem_attachment)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (root root_mem_support)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.CyclePieces (cycle_vertex_eq)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

/-- The vertices in one attachment, indexed by distance along its cut path
and by the leaves at each endpoint. -/
abbrev BundleVertex (length rootLeaves farLeaves : ℕ) :=
  Fin (length + 1) ⊕ (Fin rootLeaves ⊕ Fin farLeaves)

def bundleSite {length rootLeaves farLeaves : ℕ} :
    Fin rootLeaves ⊕ Fin farLeaves → Fin (length + 1)
  | .inl _ => 0
  | .inr _ => Fin.last length

def bundleAdj {length rootLeaves farLeaves : ℕ} :
    BundleVertex length rootLeaves farLeaves → BundleVertex length rootLeaves farLeaves → Prop
  | .inl i, .inl j => (pathGraph (length + 1)).Adj i j
  | .inl i, .inr l | .inr l, .inl i => i = bundleSite l
  | .inr _, .inr _ => False

def bundleGraph (length rootLeaves farLeaves : ℕ) :
    SimpleGraph (BundleVertex length rootLeaves farLeaves) where
  Adj := bundleAdj
  symm := ⟨by rintro (i | i) (j | j) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (i | i) h; exacts [h.ne rfl, h]⟩

variable {V : Type*} {G : SimpleGraph V} {a u : V} {cycle : G.Walk a a}

namespace RootedPath

private abbrev RootBundle (length : ℕ) (cycle : G.Walk a a) (u : V) :=
  {v : V // v ∈ cycleAttachment cycle u ∧ v ∉ spine cycle u ∧ (length ≠ 0 ∧ G.Adj v u)}

private abbrev FarBundle (length : ℕ) (cycle : G.Walk a a) (u : V) :=
  {v : V // v ∈ cycleAttachment cycle u ∧ v ∉ spine cycle u ∧ ¬ (length ≠ 0 ∧ G.Adj v u)}

private theorem rootBundle_adj (p : RootedPath cycle u) (l : RootBundle p.length cycle u) (w : V) :
    G.Adj l.val w ↔ w = u := by
  obtain ⟨i, _, hi⟩ := p.leaf_adj l.property.1 l.property.2.1
  have he := (hi u).mp l.property.2.2.2
  exact (hi w).trans ⟨(·.trans he.symm), (·.trans he)⟩

private theorem farBundle_adj (p : RootedPath cycle u) (l : FarBundle p.length cycle u) (w : V) :
    G.Adj l.val w ↔ w = (p.pathIso (Fin.last p.length)).val := by
  obtain ⟨i, hi | hi, hadj⟩ := p.leaf_adj l.property.1 l.property.2.1
  · have hl : p.length = 0 := by
      by_contra h
      exact l.property.2.2 ⟨h, (hadj u).mpr (by rw [hi, p.atRoot])⟩
    have hlast : Fin.last p.length = 0 := Fin.ext hl
    simpa only [hlast, hi] using hadj w
  · simpa only [hi] using hadj w

private def indexVertex (p : RootedPath cycle u) :
    Fin (p.length + 1) ⊕ (RootBundle p.length cycle u ⊕ FarBundle p.length cycle u) → cycleAttachment cycle u
  | .inl i => ⟨(p.pathIso i).val, (p.pathIso i).property.1⟩
  | .inr (.inl v) => ⟨v.val, v.property.1⟩
  | .inr (.inr v) => ⟨v.val, v.property.1⟩

private theorem indexVertex_bijective (p : RootedPath cycle u) :
    Function.Bijective p.indexVertex := by
  constructor
  · have inSpine {i : Fin (p.length + 1)} : (p.indexVertex (.inl i)).val ∈ spine cycle u :=
      (p.pathIso i).property
    have rootAdj {v : RootBundle p.length cycle u} : p.length ≠ 0 ∧ G.Adj (p.indexVertex (.inr (.inl v))).val u :=
      v.property.2.2
    have farNotAdj {v : FarBundle p.length cycle u} : ¬ (p.length ≠ 0 ∧ G.Adj (p.indexVertex (.inr (.inr v))).val u) :=
      v.property.2.2
    intro x y h
    have hv := congrArg Subtype.val h
    rcases x with x | (x | x) <;> rcases y with y | (y | y)
    · exact congrArg Sum.inl (p.pathIso.injective (Subtype.ext hv))
    · exact (y.property.2.1 (hv ▸ inSpine)).elim
    · exact (y.property.2.1 (hv ▸ inSpine)).elim
    · exact (x.property.2.1 (hv.symm ▸ inSpine)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hv)
    · exact (farNotAdj (hv ▸ rootAdj)).elim
    · exact (x.property.2.1 (hv.symm ▸ inSpine)).elim
    · exact (farNotAdj (hv.symm ▸ rootAdj)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hv)
  · classical
    intro v
    by_cases hs : v.val ∈ spine cycle u
    · obtain ⟨i, hi⟩ := p.pathIso.surjective ⟨v.val, hs⟩
      exact ⟨.inl i, Subtype.ext (congrArg (fun x : spine cycle u => x.val) hi)⟩
    · by_cases hr : p.length ≠ 0 ∧ G.Adj v.val u
      · exact ⟨.inr (.inl ⟨v.val, v.property, hs, hr⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨v.val, v.property, hs, hr⟩), rfl⟩

noncomputable def rootLeaves (p : RootedPath cycle u) : ℕ :=
  Nat.card (RootBundle p.length cycle u)
noncomputable def farLeaves (p : RootedPath cycle u) : ℕ :=
  Nat.card (FarBundle p.length cycle u)

theorem rootLeaves_eq_zero_of_length_eq_zero (p : RootedPath cycle u)
    (h : p.length = 0) : p.rootLeaves = 0 := by
  let : IsEmpty (RootBundle p.length cycle u) := ⟨fun v => v.property.2.2.1 h⟩
  exact Nat.card_of_isEmpty

private theorem farBundle_nonempty_of_length_ne_zero (p : RootedPath cycle u)
    (h : p.length ≠ 0) : Nonempty (FarBundle p.length cycle u) := by
  obtain ⟨v, hv, hs, hadj⟩ := p.far_leaf h
  obtain ⟨i, _, hAdj⟩ := p.leaf_adj hv hs
  have he : i = Fin.last p.length :=
    (hAdj _ |>.mp hadj) |> Subtype.ext |> p.pathIso.injective |> Eq.symm
  refine ⟨⟨v, hv, hs, fun hr => h ?_⟩⟩
  have hi : (0 : Fin (p.length + 1)) = Fin.last p.length := p.pathIso.injective
    (Subtype.ext (p.atRoot.trans ((hAdj u).mp hr.2 |>.trans (congrArg (fun j => (p.pathIso j).val) he))))
  exact (congrArg Fin.val hi).symm

variable [Finite V]

theorem eq_zero_of_farLeaves_eq_zero (p : RootedPath cycle u) (h : p.farLeaves = 0) :
    p.length = 0 ∧ p.rootLeaves = 0 := by
  have hl : p.length = 0 := by
    by_contra hn
    have := p.farBundle_nonempty_of_length_ne_zero hn
    exact (Nat.ne_of_gt (Nat.card_pos (α := FarBundle p.length cycle u))) h
  exact ⟨hl, p.rootLeaves_eq_zero_of_length_eq_zero hl⟩

/-- Every attachment is isomorphic to its path and the two disjoint leaf
bundles. When the path has length zero, all leaves belong to the root bundle. -/
noncomputable def bundleIso (p : RootedPath cycle u) :
    bundleGraph p.length p.rootLeaves p.farLeaves ≃g CyclePieces.treeGraph cycle u := by
  let r := (Finite.equivFin (RootBundle p.length cycle u)).symm
  let s := (Finite.equivFin (FarBundle p.length cycle u)).symm
  let e : BundleVertex p.length p.rootLeaves p.farLeaves ≃ cycleAttachment cycle u :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr r s)).trans
      (Equiv.ofBijective p.indexVertex p.indexVertex_bijective)
  refine ⟨e, ?_⟩
  have rootEdge (v : RootBundle p.length cycle u) (i : Fin (p.length + 1)) :
      G.Adj v.val (p.pathIso i).val ↔ i = 0 := by
    rw [p.rootBundle_adj]
    suffices h : (p.pathIso i).val = (p.pathIso 0).val ↔ i = 0 by
      simpa only [p.atRoot] using h
    exact ⟨fun h => p.pathIso.injective (Subtype.ext h), congrArg (fun j => (p.pathIso j).val)⟩
  have farEdge (v : FarBundle p.length cycle u) (i : Fin (p.length + 1)) :
      G.Adj v.val (p.pathIso i).val ↔ i = Fin.last p.length := by
    rw [p.farBundle_adj]
    exact ⟨fun h => p.pathIso.injective (Subtype.ext h), congrArg (fun j => (p.pathIso j).val)⟩
  have rootSpine : u ∈ spine cycle u := by
    simpa only [p.atRoot] using (p.pathIso 0).property
  rintro (i | (l | l)) (j | (k | k))
  · exact p.pathIso.map_rel_iff
  · exact (G.adj_comm _ _).trans (rootEdge (r k) i)
  · exact (G.adj_comm _ _).trans (farEdge (s k) i)
  · exact rootEdge (r l) j
  · refine iff_false_intro fun h => (r k).property.2.1 ?_
    have he : (r k).val = u := (p.rootBundle_adj (r l) _).mp h
    exact he.symm ▸ rootSpine
  · refine iff_false_intro fun h => (s k).property.2.1 ?_
    have he : (s k).val = u := (p.rootBundle_adj (r l) _).mp h
    exact he.symm ▸ rootSpine
  · exact farEdge (s l) j
  · refine iff_false_intro fun h => (r k).property.2.1 ?_
    have he : (r k).val = (p.pathIso (Fin.last p.length)).val :=
      (p.farBundle_adj (s l) _).mp h
    exact he.symm ▸ (p.pathIso (Fin.last p.length)).property
  · refine iff_false_intro fun h => (s k).property.2.1 ?_
    have he : (s k).val = (p.pathIso (Fin.last p.length)).val :=
      (p.farBundle_adj (s l) _).mp h
    exact he.symm ▸ (p.pathIso (Fin.last p.length)).property

@[simp] theorem bundleIso_root (p : RootedPath cycle u) :
    (p.bundleIso (.inl 0)).val = u := p.atRoot

end RootedPath
end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

open SimpleGraph

/-- A cycle with a rooted cut path and two leaf bundles at each vertex. -/
abbrev CycleBundleVertex {I : Type*} (x p q : I → ℕ) :=
  Σ i : I, BundleVertex (x i) (p i) (q i)

/-- The attachment edges and the original cycle edges on the zero vertices. -/
def cycleBundles {I : Type*} (C : SimpleGraph I) (x p q : I → ℕ) :
    SimpleGraph (CycleBundleVertex x p q) where
  Adj v w :=
    (∃ (i : I) (s t : BundleVertex (x i) (p i) (q i)),
      v = ⟨i, s⟩ ∧ w = ⟨i, t⟩ ∧ (bundleGraph (x i) (p i) (q i)).Adj s t) ∨
    (v.2 = .inl 0 ∧ w.2 = .inl 0 ∧ C.Adj v.1 w.1)
  symm := ⟨by
    rintro v w (⟨i, s, t, hv, hw, h⟩ | ⟨hv, hw, h⟩)
    · exact Or.inl ⟨i, t, s, hw, hv, h.symm⟩
    · exact Or.inr ⟨hw, hv, h.symm⟩⟩
  loopless := ⟨by
    rintro v (⟨i, s, t, hv, hw, h⟩ | ⟨_, _, h⟩)
    · have he : s = t := eq_of_heq (Sigma.mk.inj_iff.mp (hv.symm.trans hw)).2
      exact h.ne he
    · exact h.ne rfl⟩

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} {cycle : G.Walk a a}

/-- Full graph representation in the native cyclic order. Every old vertex
and edge is accounted for by the exact isomorphism. -/
theorem exists_cycleBundles (hG : IsUnicyclic G) (hmin : IsMinimizer G)
    (hc : UniqueCycle cycle) {m : ℕ} (hlen : cycle.length = m + 3) :
    ∃ x p q : Fin (m + 3) → ℕ, (∀ i, q i = 0 → x i = 0 ∧ p i = 0) ∧
      ∃ e : cycleBundles (cycleGraph (m + 3)) x p q ≃g G,
        ∀ i, e ⟨i, .inl 0⟩ = cycle.getVert i.val := by
  classical
  let r : Fin (m + 3) → V := cycleVertex cycle
  have hr (i : Fin (m + 3)) : r i ∈ cycle.support := cycle.getVert_mem_support i.val
  have rootsInjective : Function.Injective r := cycleVertex_injective hc.1 hlen
  let paths (i : Fin (m + 3)) := (exists_rootedPath hG hc (hr i) hmin).some
  let x (i : Fin (m + 3)) := (paths i).length
  let p (i : Fin (m + 3)) := (paths i).rootLeaves
  let q (i : Fin (m + 3)) := (paths i).farLeaves
  refine ⟨x, p, q, fun i => (paths i).eq_zero_of_farLeaves_eq_zero, ?_⟩
  let bundle (i : Fin (m + 3)) := (paths i).bundleIso
  let f (v : CycleBundleVertex x p q) : V := (bundle v.1 v.2).val
  have memAt (v : CycleBundleVertex x p q) : f v ∈ cycleAttachment cycle (r v.1) :=
    (bundle v.1 v.2).property
  have rootAt (v : CycleBundleVertex x p q) : root cycle hG.1 (f v) = r v.1 :=
    (root_eq_iff_mem_attachment hG hc (hr v.1)).mpr (memAt v)
  have froot (i : Fin (m + 3)) : f ⟨i, .inl 0⟩ = r i := (paths i).bundleIso_root
  have fInj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ he
    have hij : i = j := rootsInjective ((rootAt ⟨i, s⟩).symm.trans (he ▸ rootAt ⟨j, t⟩))
    subst j
    exact congrArg (Sigma.mk i) ((bundle i).injective (Subtype.ext he))
  have fSurj : Function.Surjective f := by
    intro v
    obtain ⟨i, hi⟩ := (mem_cycleSupport_iff hlen _).mp (root_mem_support hG.1 v)
    have hv := (root_eq_iff_mem_attachment hG hc (hr i)).mp hi.symm
    obtain ⟨s, hs⟩ := (bundle i).surjective ⟨v, hv⟩
    exact ⟨⟨i, s⟩, congrArg Subtype.val hs⟩
  refine ⟨⟨Equiv.ofBijective f ⟨fInj, fSurj⟩, ?_⟩, froot⟩
  intro v w
  change G.Adj (f v) (f w) ↔ (cycleBundles (cycleGraph (m + 3)) x p q).Adj v w
  constructor
  · intro h
    rcases residual_adj_or_cycle_edge.mp h with hres | hcycle
    · have he := ((residual cycle).connectedComponentMk (r v.1)).mem_supp_congr_adj hres
      have hw := (root_eq_iff_mem_attachment hG hc (hr v.1)).mpr (he.mp (memAt v))
      have hi := rootsInjective (hw.symm.trans (rootAt w))
      rcases v with ⟨i, s⟩
      rcases w with ⟨j, t⟩
      change i = j at hi
      subst j
      exact Or.inl ⟨i, s, t, rfl, rfl, (bundle i).map_rel_iff.mp h⟩
    · have end_eq (z : CycleBundleVertex x p q) (hz : f z ∈ cycle.support) :
          z = ⟨z.1, .inl 0⟩ :=
        fInj ((cycle_vertex_eq hc (hr z.1) hz (memAt z)).trans (froot z.1).symm)
      have hv := end_eq v (cycle.fst_mem_support_of_mem_edges hcycle)
      have hw := end_eq w (cycle.snd_mem_support_of_mem_edges hcycle)
      refine Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp hv).2, eq_of_heq (Sigma.mk.inj_iff.mp hw).2, ?_⟩
      apply (cycleEdge_iff hc.1 hlen v.1 w.1).mp
      have hv' : f v = r v.1 := (congrArg f hv).trans (froot v.1)
      have hw' : f w = r w.1 := (congrArg f hw).trans (froot w.1)
      simpa only [hv', hw'] using hcycle
  · rintro (⟨i, s, t, rfl, rfl, h⟩ | ⟨hv, hw, h⟩)
    · exact (bundle i).map_rel_iff.mpr h
    · rcases v with ⟨i, s⟩
      rcases w with ⟨j, t⟩
      change s = .inl 0 at hv
      change t = .inl 0 at hw
      subst s t
      rw [froot, froot]
      exact cycle.adj_of_mem_edges ((cycleEdge_iff hc.1 hlen i j).mpr h)

/-- Every fixed-order, fixed-cut-count unicyclic minimizer has the indexed
cycle and path-bundle representation. -/
theorem minimizer_cycleBundles (hG : IsUnicyclic G) (hmin : IsMinimizer G) :
    ∃ (m : ℕ) (x p q : Fin (m + 3) → ℕ), (∀ i, q i = 0 → x i = 0 ∧ p i = 0) ∧
      Nonempty (cycleBundles (cycleGraph (m + 3)) x p q ≃g G) := by
  obtain ⟨a, cycle, hc, hu⟩ := exists_uniqueCycle_of_isUnicyclic hG
  have hlen : cycle.length = (cycle.length - 3) + 3 := by
    have := hc.isCircuit.three_le_length
    omega
  obtain ⟨x, p, q, hq, e, _⟩ := exists_cycleBundles hG hmin ⟨hc, hu⟩ hlen
  exact ⟨_, x, p, q, hq, ⟨e⟩⟩

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
