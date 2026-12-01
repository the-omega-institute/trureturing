/- GID: D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star]
   utility: none
   digest: The sharp spanning-tree cycle intersection bound and comparison at fixed order and size. -/

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Dubinsky–Chao–Massri–Taubin spanning-tree comparison

*Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*,
arXiv:2404.17428v1, Definitions 14–15 and Conjecture 17.
Dubinsky–Massri–Taubin, *Three aspects of the MSTCI problem*,
arXiv:2301.07643v2, Definitions 19–20 and Conjecture 22.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace DubinskyChaoMassriTaubin

variable {V W : Type*} {G T : SimpleGraph V}

/-- The trees on the full vertex type whose edges belong to the ambient graph. -/
def SpanningTree (G : SimpleGraph V) := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- The ambient edges outside the tree. -/
noncomputable def chords [Fintype V] (G T : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset \ T.edgeFinset

private noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).exists.choose

private theorem treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).exists.choose_spec

private theorem treePath_eq (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    treePath hT u v = p :=
  (hT.existsUnique_path u v).unique (treePath_isPath hT u v) hp

private noncomputable def chordPath (hT : T.IsTree) (c : Sym2 V) :
    T.Walk c.out.1 c.out.2 :=
  treePath hT c.out.1 c.out.2

/-- The edges of the fundamental cycle formed by adding a chord to its tree path. -/
noncomputable def fundamentalCycle (hT : T.IsTree) (c : Sym2 V) : Finset (Sym2 V) :=
  insert c (chordPath hT c).edges.toFinset

/-- The unordered pair of first and last edges of the tree path of a chord. -/
noncomputable def terminalPair (hT : T.IsTree) (c : Sym2 V) : Finset (Sym2 V) :=
  let p := chordPath hT c
  {s(c.out.1, p.snd), s(p.penultimate, c.out.2)}

private theorem first_ne_last {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) : s(u, p.snd) ≠ s(p.penultimate, v) := by
  cases p with
  | nil => simp at hlen
  | cons h p =>
    have hp' : ¬ p.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      simp only [Walk.length_cons] at hlen
      omega
    have hn := List.nodup_cons.mp hp.isTrail.edges_nodup
    intro he
    rw [Walk.snd_cons, Walk.penultimate_cons_of_not_nil h p hp'] at he
    apply hn.1
    change s(u, _) ∈ p.edges
    rw [he]
    exact p.mk_penultimate_end_mem_edges hp'

private theorem tail_reachable {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hn : ¬ p.Nil) {x : V} (hx : x ∈ p.tail.support) :
    (T.deleteEdges {s(u, p.snd)}).Reachable p.snd x := by
  cases p with
  | nil => exact (hn Walk.Nil.nil).elim
  | cons h p =>
    rw [Walk.tail_cons] at hx
    have hx' : x ∈ p.support := by simpa using hx
    rw [Walk.snd_cons]
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.takeUntil x hx', ?_⟩
    exact fun he => (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      (p.edges_takeUntil_subset_edges hx' he)

private theorem same_start_of_terminal_edge {u v u' v' : V}
    (p : T.Walk u v) (p' : T.Walk u' v')
    (hT : T.IsAcyclic) (hp : p.IsPath) (hp' : p'.IsPath)
    (hn : ¬ p.Nil) (hn' : ¬ p'.Nil)
    (hfirst : s(u, p.snd) = s(u', p'.snd))
    {b : Sym2 V} (hb : b ≠ s(u, p.snd))
    (hbp : b ∈ p.edges) (hbp' : b ∈ p'.edges) : u = u' := by
  rcases Sym2.eq_iff.mp hfirst with h | ⟨hu, hv⟩
  · exact h.1
  have mem_tail {a z : V} (w : T.Walk a z) (hne : b ≠ s(a, w.snd))
      (hmem : b ∈ w.edges) : b ∈ w.tail.edges := by
    cases w with
    | nil => simp at hmem
    | cons h w =>
      rw [Walk.edges_tail, Walk.edges_cons, List.tail_cons]
      rw [Walk.edges_cons, List.mem_cons] at hmem
      exact hmem.resolve_left (by rwa [Walk.snd_cons] at hne)
  have hr := tail_reachable p hp hn
    (Walk.mem_support_of_mem_edges (mem_tail p hb hbp) (Sym2.out_fst_mem b))
  have hr' := tail_reachable p' hp' hn'
    (Walk.mem_support_of_mem_edges (mem_tail p' (hfirst ▸ hb) hbp') (Sym2.out_fst_mem b))
  have hbridge := isAcyclic_iff_forall_isBridge.mp hT
    (p.edges_subset_edgeSet (p.mk_start_snd_mem_edges hn))
  rw [isBridge_iff] at hbridge
  rw [← hfirst, ← hu] at hr'
  exact (hbridge (hr'.trans hr.symm)).elim

private theorem terminal_edges_determine_endpoints {u v u' v' : V}
    (p : T.Walk u v) (p' : T.Walk u' v') (hT : T.IsAcyclic)
    (hp : p.IsPath) (hp' : p'.IsPath) (hlen : 2 ≤ p.length) (hlen' : 2 ≤ p'.length)
    (hs : ({s(u, p.snd), s(p.penultimate, v)} : Finset (Sym2 V)) =
          {s(u', p'.snd), s(p'.penultimate, v')}) : s(u, v) = s(u', v') := by
  have oriented {a b : V} (q : T.Walk a b) (hq : q.IsPath) (hlq : 2 ≤ q.length)
      (hf : s(u, p.snd) = s(a, q.snd))
      (hl : s(p.penultimate, v) = s(q.penultimate, b)) : u = a ∧ v = b := by
    have hn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hnq : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    refine ⟨same_start_of_terminal_edge p q hT hp hq hn hnq hf
      (first_ne_last p hp hlen).symm (p.mk_penultimate_end_mem_edges hn)
      (hl ▸ q.mk_penultimate_end_mem_edges hnq), ?_⟩
    apply same_start_of_terminal_edge p.reverse q.reverse hT
      ((p.isPath_reverse_iff).mpr hp) ((q.isPath_reverse_iff).mpr hq)
      (by simp [hn]) (by simp [hnq])
    · rw [Walk.snd_reverse, Walk.snd_reverse, Sym2.eq_swap (a := v), Sym2.eq_swap (a := b)]
      exact hl
    · rw [Walk.snd_reverse, Sym2.eq_swap (a := v)]
      exact first_ne_last p hp hlen
    · simpa [Walk.edges_reverse] using p.mk_start_snd_mem_edges hn
    · simpa [Walk.edges_reverse, hf] using q.mk_start_snd_mem_edges hnq
  have hpne := first_ne_last p hp hlen
  have he₁ : s(u, p.snd) = s(u', p'.snd) ∨ s(u, p.snd) = s(p'.penultimate, v') := by
    have hm := Finset.mem_insert_self s(u, p.snd) {s(p.penultimate, v)}
    rw [hs] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have he₂ : s(p.penultimate, v) = s(u', p'.snd) ∨
      s(p.penultimate, v) = s(p'.penultimate, v') := by
    have hm : s(p.penultimate, v) ∈ ({s(u, p.snd), s(p.penultimate, v)} : Finset _) := by simp
    rw [hs] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases he₁ with hf | hl
  · exact Sym2.eq_iff.mpr (.inl (oriented p' hp' hlen' hf
      (he₂.resolve_left fun he => hpne (hf.trans he.symm))))
  · refine Sym2.eq_iff.mpr (.inr (oriented p'.reverse
      (p'.isPath_reverse_iff.mpr hp') (by simpa) ?_ ?_))
    · rwa [Walk.snd_reverse, Sym2.eq_swap (a := v')]

    · rw [Walk.penultimate_reverse, Sym2.eq_swap (a := p'.snd)]
      exact he₂.resolve_right fun he => hpne (hl.trans he.symm)

private theorem chordPath_length [Fintype V] (hT : T.IsTree) {c : Sym2 V}
    (hc : c ∈ chords G T) : 2 ≤ (chordPath hT c).length := by
  have hmem := Finset.mem_sdiff.mp hc
  have hG : G.Adj c.out.1 c.out.2 := by
    have := SimpleGraph.mem_edgeFinset.mp hmem.1
    rwa [← Sym2.mk_fst_out_snd_out c, mem_edgeSet] at this
  have hn := Walk.not_nil_iff_lt_length.mp
    (Walk.not_nil_of_ne (p := chordPath hT c) hG.ne)
  by_contra! h
  have ht := Walk.adj_of_length_eq_one (p := chordPath hT c) (by omega)
  exact hmem.2 (SimpleGraph.mem_edgeFinset.mpr (by simpa only
    [Sym2.mk_fst_out_snd_out] using (show s(c.out.1, c.out.2) ∈ T.edgeSet from ht)))

private theorem terminalPair_injOn [Fintype V] (hT : T.IsTree) :
    Set.InjOn (terminalPair hT) (chords G T : Set (Sym2 V)) := by
  intro c hc d hd h
  simpa only [Sym2.mk_fst_out_snd_out] using
    terminal_edges_determine_endpoints (chordPath hT c) (chordPath hT d) hT.isAcyclic
      (treePath_isPath hT _ _) (treePath_isPath hT _ _)
      (chordPath_length hT hc) (chordPath_length hT hd) h

end DubinskyChaoMassriTaubin
