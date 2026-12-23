/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentPath
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Shows that the cut vertices in a minimizing attachment form a rooted path. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPathCore

open SimpleGraph
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (IsCut)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (residual residual_adj_or_cycle_edge root root_eq_of_reachable depth Child depth_eq_zero_iff residual_adj_iff_child child_has_parent)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.CyclePieces (cycle_vertex_eq)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath (root_eq_iff_mem_attachment
  child_off_cycle cut_of_child leaf_of_no_child cut_iff_child cut_child_unique no_leaf_at_internal)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a u : V}
variable {cycle : G.Walk a a}

/-- The cycle root together with the ambient cut vertices of its attachment.
The root is retained even when the attachment is a singleton. -/
def spine (cycle : G.Walk a a) (u : V) : Set V :=
  {v | v ∈ cycleAttachment cycle u ∧ (v = u ∨ IsCut G v)}

variable (hG : IsUnicyclic G) (hc : UniqueCycle cycle) (hu : u ∈ cycle.support)

include hc hu

omit [Finite V] hc hu in
private theorem spine_root : u ∈ spine cycle u :=
  ⟨ConnectedComponent.connectedComponentMk_mem, Or.inl rfl⟩

private theorem parent_mem_spine {p v : V} (h : Child cycle hG.1 p v)
    (hv : v ∈ cycleAttachment cycle u) : p ∈ spine cycle u := by
  rw [← root_eq_iff_mem_attachment hG hc hu] at hv
  exact ⟨(root_eq_iff_mem_attachment hG hc hu).mp
    ((root_eq_of_reachable hc hG.1 h.1.reachable).trans hv), Or.inr (cut_of_child hG hc h)⟩

set_option linter.unusedSectionVars false in
private theorem eq_root_of_depth_zero {v : V} (hv : v ∈ cycleAttachment cycle u)
    (hd : depth cycle hG.1 v = 0) : v = u :=
  cycle_vertex_eq hc hu ((depth_eq_zero_iff hc v).mp hd) hv

private theorem parent_of_spine_positive {v : V} (hv : v ∈ spine cycle u)
    (hd : 0 < depth cycle hG.1 v) :
    ∃ p ∈ spine cycle u, Child cycle hG.1 p v := by
  obtain ⟨p, hp, _⟩ := child_has_parent (hG := hG.1) hc (fun hv =>
    (Nat.ne_of_gt hd) ((depth_eq_zero_iff hc v).mpr hv))
  exact ⟨p, parent_mem_spine hG hc hu hp hv.1, hp⟩

private theorem spine_depth_injective (hmin : IsMinimizer G) :
    Function.Injective (fun v : spine cycle u => depth cycle hG.1 v.val) := by
  rintro ⟨v, hv⟩ ⟨w, hw⟩ (he : depth cycle hG.1 v = depth cycle hG.1 w)
  apply Subtype.ext
  generalize hn : depth cycle hG.1 v = n at he ⊢
  induction n generalizing v w with
  | zero =>
    exact (eq_root_of_depth_zero hG hc hu hv.1 hn).trans
      (eq_root_of_depth_zero hG hc hu hw.1 he.symm).symm
  | succ n ih =>
    have hdv : 0 < depth cycle hG.1 v := by omega
    have hdw : 0 < depth cycle hG.1 w := by omega
    obtain ⟨p, hp, hpv⟩ := parent_of_spine_positive hG hc hu hv hdv
    obtain ⟨q, hq, hqw⟩ := parent_of_spine_positive hG hc hu hw hdw
    have hp' := hpv.2
    have hq' := hqw.2
    have hEq : p = q := ih p hp q hq (by omega) (by omega)
    subst q
    exact cut_child_unique hG hc hmin hpv hqw
      (hv.2.resolve_left (fun e => child_off_cycle hG hc hpv (e.symm ▸ hu)))
      (hw.2.resolve_left (fun e => child_off_cycle hG hc hqw (e.symm ▸ hu)))

private theorem spine_depth_exists {v : V} (hv : v ∈ spine cycle u)
    {d : ℕ} (hd : d ≤ depth cycle hG.1 v) :
    ∃ w : spine cycle u, depth cycle hG.1 w.val = d := by
  generalize hn : depth cycle hG.1 v = n at hd
  induction n generalizing v with
  | zero => exact ⟨⟨v, hv⟩, hn.trans (Nat.eq_zero_of_le_zero hd).symm⟩
  | succ n ih =>
    by_cases he : d = n + 1
    · exact ⟨⟨v, hv⟩, hn.trans he.symm⟩
    · obtain ⟨p, hp, hpv⟩ := parent_of_spine_positive hG hc hu hv (by omega)
      have hp' := hpv.2
      exact ih hp (by omega) (by omega)

private theorem spine_adj_iff (hmin : IsMinimizer G) (x y : spine cycle u) :
    G.Adj x.val y.val ↔
      depth cycle hG.1 x.val + 1 = depth cycle hG.1 y.val ∨
      depth cycle hG.1 y.val + 1 = depth cycle hG.1 x.val := by
  constructor
  · intro hxy
    rcases residual_adj_or_cycle_edge.mp hxy with h | h
    · rcases (residual_adj_iff_child (hG := hG.1) hc).mp h with h | h
      · exact Or.inl h.2.symm
      · exact Or.inr h.2.symm
    · exact (hxy.ne ((cycle_vertex_eq hc hu (cycle.fst_mem_support_of_mem_edges h) x.property.1).trans
        (cycle_vertex_eq hc hu (cycle.snd_mem_support_of_mem_edges h) y.property.1).symm)).elim
  · have step (v w : spine cycle u)
        (h : depth cycle hG.1 v.val + 1 = depth cycle hG.1 w.val) : G.Adj v.val w.val := by
      obtain ⟨p, hp, hpw⟩ := parent_of_spine_positive hG hc hu w.property (by omega)
      have he := spine_depth_injective hG hc hu hmin
        (a₁ := v) (a₂ := ⟨p, hp⟩) (Nat.add_right_cancel (h.trans hpw.2))
      exact (congrArg Subtype.val he).symm ▸ (deleteEdges_adj.mp hpw.1).1
    exact fun h => h.elim (step x y) (fun h => (step y x h).symm)

/-- A vertex outside the spine is a leaf, attached to the root or the last
spine vertex. For a path of length zero, the two endpoints coincide. -/
structure RootedPath (cycle : G.Walk a a) (u : V) where
  length : ℕ
  pathIso : pathGraph (length + 1) ≃g G.induce (spine cycle u)
  atRoot : (pathIso 0).val = u
  leaf_adj : ∀ {v}, v ∈ cycleAttachment cycle u → v ∉ spine cycle u →
    ∃ i : Fin (length + 1), (i = 0 ∨ i = Fin.last length) ∧
      ∀ w, G.Adj v w ↔ w = (pathIso i).val
  far_leaf : length ≠ 0 → ∃ v ∈ cycleAttachment cycle u,
    v ∉ spine cycle u ∧ G.Adj v (pathIso (Fin.last length)).val

include hG in
/-- The root and cut vertices of every attachment, including singleton
attachments, have an exact path-graph isomorphism and the endpoint leaf bundles. -/
theorem exists_rootedPath (hmin : IsMinimizer G) : Nonempty (RootedPath cycle u) := by
  classical
  let := Fintype.ofFinite (spine cycle u)
  obtain ⟨top, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (spine cycle u))
    (fun v => depth cycle hG.1 v.val) ⟨⟨u, spine_root⟩, Finset.mem_univ _⟩
  let k := depth cycle hG.1 top.val
  let e : spine cycle u ≃ Fin (k + 1) := Equiv.ofBijective
    (fun v => ⟨depth cycle hG.1 v.val, Nat.lt_succ_of_le (hmax v (Finset.mem_univ _))⟩)
    ⟨fun _ _ he => spine_depth_injective hG hc hu hmin (congrArg Fin.val he), by
      intro i
      obtain ⟨w, hw⟩ := spine_depth_exists hG hc hu top.property (Nat.le_of_lt_succ i.isLt)
      exact ⟨w, Fin.ext hw⟩⟩
  let iso : pathGraph (k + 1) ≃g G.induce (spine cycle u) :=
    ⟨e.symm, by
      intro i j
      change G.Adj (e.symm i).val (e.symm j).val ↔ (pathGraph (k + 1)).Adj i j
      rw [spine_adj_iff hG hc hu hmin, pathGraph_adj]
      change (e (e.symm i)).val + 1 = (e (e.symm j)).val ∨
        (e (e.symm j)).val + 1 = (e (e.symm i)).val ↔ _
      rw [e.apply_symm_apply, e.apply_symm_apply]⟩
  have atDepth (i : Fin (k + 1)) : depth cycle hG.1 (iso i).val = i.val :=
    congrArg Fin.val (e.apply_symm_apply i)
  have top_at : iso (Fin.last k) = top :=
    e.injective (by change e (e.symm _) = e top; rw [e.apply_symm_apply]; rfl)
  refine ⟨⟨k, iso, eq_root_of_depth_zero hG hc hu (iso 0).property.1 (atDepth 0), ?_, ?_⟩⟩
  · intro v hv hn
    have hvRoot : v ≠ u := fun he => hn ⟨hv, Or.inl he⟩
    have hvCut : ¬ IsCut G v := fun h => hn ⟨hv, Or.inr h⟩
    have hvOff : v ∉ cycle.support := fun h => hvRoot (cycle_vertex_eq hc hu h hv)
    obtain ⟨p, hp, _⟩ := child_has_parent (hG := hG.1) hc hvOff
    let p' : spine cycle u := ⟨p, parent_mem_spine hG hc hu hp hv⟩
    let i := e p'
    have hi : (iso i).val = p := congrArg Subtype.val (e.symm_apply_apply p')
    refine ⟨i, ?_, fun w => ?_⟩
    · by_contra! h
      have hi0 : i.val ≠ 0 := fun he => h.1 (Fin.ext he)
      have hilt : i.val < k := by
        have hle := Nat.le_of_lt_succ i.isLt
        have hne : i.val ≠ k := fun he => h.2 (Fin.ext he)
        omega
      let j : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      let q := iso j
      have hdP : depth cycle hG.1 p = i.val := rfl
      have hdQ : depth cycle hG.1 q.val = i.val + 1 := atDepth j
      have ha : G.Adj (iso i).val q.val :=
        iso.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rw [hi] at ha
      have hP : p ∉ cycle.support := fun hp =>
        hi0 (hdP.symm.trans ((depth_eq_zero_iff hc p).mpr hp))
      have hQCut : IsCut G q.val := q.property.2.resolve_left (fun he => by
        have hz := (depth_eq_zero_iff (hG := hG.1) hc q.val).mpr (he.symm ▸ hu)
        omega)
      rcases residual_adj_or_cycle_edge.mp ha with hr | hr
      · rcases (residual_adj_iff_child (hG := hG.1) hc).mp hr with hr | hr
        · exact no_leaf_at_internal hG hc hmin hP hr hQCut hp hvCut
        · have hd := hr.2
          omega
      · exact hP (cycle.fst_mem_support_of_mem_edges hr)
    · rw [hi]
      refine ⟨leaf_of_no_child hG hc hp (fun w hw => hvCut (cut_of_child hG hc hw)) w, ?_⟩
      rintro rfl
      exact (deleteEdges_adj.mp hp.1).1.symm
  · intro hk
    rw [top_at]
    have htop : top.val ≠ u := fun he => hk ((depth_eq_zero_iff hc top.val).mpr (he.symm ▸ hu))
    have htopCut := top.property.2.resolve_left htop
    obtain ⟨w, hw⟩ := (cut_iff_child hG hc top.val).mp htopCut
    have hwA : w ∈ cycleAttachment cycle u :=
      ((residual cycle).connectedComponentMk u).mem_supp_of_adj_mem_supp top.property.1 hw.1
    refine ⟨w, hwA, ?_, (deleteEdges_adj.mp hw.1).1.symm⟩
    intro hwS
    have hle := hmax ⟨w, hwS⟩ (Finset.mem_univ _)
    change depth cycle hG.1 w ≤ k at hle
    have hd := hw.2
    omega

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
