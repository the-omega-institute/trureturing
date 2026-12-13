/- GID: D5/S3/Combinatorics/Graph/Distances/TreeContact
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/TreeContact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tree path distances and eccentricity at a diametral pair. -/

import D5.S3.Combinatorics.Graph.Distances.TreeTransmission
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Dist

/-! # The path metric and first contact in a tree -/

set_option autoImplicit false

namespace SimpleGraph.TreeContact

open D5.S3.Combinatorics.Graph.Distances.Transmission
  (treePath treePath_isPath edge_distance_of_notMem)

variable {V : Type*} {G : SimpleGraph V} {a b : V}

private theorem dist_eq_length_of_isPath (ht : G.IsTree) {x y : V}
    (q : G.Walk x y) (hq : q.IsPath) : G.dist x y = q.length := by
  induction q with
  | nil => simp
  | @cons u v w huv q ih =>
    obtain ⟨hq', hnotmem⟩ := (Walk.cons_isPath_iff huv q).mp hq
    have hpath : treePath ht v w = q :=
      (ht.existsUnique_path v w).unique (treePath_isPath ht v w) hq'
    have hfresh : u ∉ (treePath ht v w).support := by
      rw [hpath]
      exact hnotmem
    rw [edge_distance_of_notMem ht huv.symm hfresh, ih hq', Walk.length_cons]

/-- A segment between indexed positions of a path is itself a path within its support. -/
private theorem exists_path_segment (p : G.Walk a b) (hp : p.IsPath)
    (i j : Fin (p.length + 1)) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = Nat.dist i j ∧ q.support ⊆ p.support := by
  have ordered (i j : Fin (p.length + 1)) (hij : i.val ≤ j.val) :
      ∃ q : G.Walk (p.getVert i) (p.getVert j),
        q.IsPath ∧ q.length = Nat.dist i j ∧ q.support ⊆ p.support := by
    let q := (p.drop i).take (j.val - i.val)
    have hend : (p.drop i).getVert (j.val - i.val) = p.getVert j := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
    have hlen : q.length = j.val - i.val := by
      simp only [q, Walk.take_length, Walk.drop_length]
      exact min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt_succ j.isLt) i.val)
    have hsub : q.IsSubwalk p :=
      ((p.drop i).isSubwalk_take _).trans (p.isSubwalk_drop i)
    refine ⟨q.copy rfl hend, ?_, ?_, ?_⟩
    · exact (q.isPath_copy rfl hend).2 (Walk.isPath_of_isSubwalk hsub hp)
    · simpa only [Walk.length_copy, Nat.dist_eq_sub_of_le hij] using hlen
    · simpa only [Walk.support_copy] using hsub.support_subset
  rcases le_total i.val j.val with hij | hji
  · exact ordered i j hij
  · obtain ⟨q, hq, hlen, hsub⟩ := ordered j i hji
    refine ⟨q.reverse, hq.reverse, ?_, ?_⟩
    · simpa [Nat.dist_comm i.val j.val] using hlen
    · intro z hz
      exact hsub (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)

/-- Indexing a tree path by edge count gives the natural-number path metric. -/
theorem dist_getVert_eq_natDist (ht : G.IsTree) (p : G.Walk a b) (hp : p.IsPath)
    (i j : Fin (p.length + 1)) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  obtain ⟨q, hq, hlen, _⟩ := exists_path_segment p hp i j
  exact (dist_eq_length_of_isPath ht q hq).trans hlen

/-- The first vertex on the path from `x` to `a` that meets `p` is a contact for every
position of `p`. The index `k` measures the prefix from `x` to this contact. -/
theorem exists_first_contact (ht : G.IsTree) (p : G.Walk a b) (hp : p.IsPath) (x : V) :
    ∃ (i : Fin (p.length + 1)) (k : ℕ),
      k ≤ (treePath ht x a).length ∧ (treePath ht x a).getVert k = p.getVert i ∧
      (∀ l < k, (treePath ht x a).getVert l ∉ p.support) ∧
      ∀ j : Fin (p.length + 1),
        G.dist x (p.getVert j) = G.dist x (p.getVert i) + Nat.dist i j := by
  classical
  let q := treePath ht x a
  have hq : q.IsPath := treePath_isPath ht x a
  have hex : ∃ k, q.getVert k ∈ p.support :=
    ⟨q.length, q.getVert_length.symm ▸ p.start_mem_support⟩
  let k := Nat.find hex
  have hk : k ≤ q.length := Nat.find_min' hex (q.getVert_length.symm ▸ p.start_mem_support)
  have hbefore (l : ℕ) (hl : l < k) : q.getVert l ∉ p.support := Nat.find_min hex hl
  obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (Nat.find_spec hex)
  let i : Fin (p.length + 1) := ⟨n, Nat.lt_succ_of_le hnle⟩
  have hi : q.getVert k = p.getVert i := hn.symm
  refine ⟨i, k, hk, hi, hbefore, ?_⟩
  intro j
  let r := (q.take k).copy rfl hi
  have hr : r.IsPath := ((q.take k).isPath_copy rfl hi).2 (hq.take k)
  obtain ⟨s, hs, hlen, hsub⟩ := exists_path_segment p hp i j
  have hdisjoint : r.support.Disjoint s.support.tail := by
    intro y hyr hys
    obtain ⟨l, hly, hl⟩ := Walk.mem_support_iff_exists_getVert.mp
      (show y ∈ (q.take k).support by simpa only [r, Walk.support_copy] using hyr)
    have hlk : l ≤ k := by simpa [Walk.take_length, min_eq_left hk] using hl
    have hy : q.getVert l = y := by simpa [Walk.take_getVert, min_eq_right hlk] using hly
    have hyspine : y ∈ p.support := hsub (List.mem_of_mem_tail hys)
    have hkl : k ≤ l := Nat.le_of_not_gt fun hlt => hbefore l hlt (hy ▸ hyspine)
    have hey : p.getVert i = y :=
      hi.symm.trans ((congrArg q.getVert (le_antisymm hkl hlk)).trans hy)
    have hfresh : p.getVert i ∉ s.support.tail := by
      have hnodup := hs.support_nodup
      rw [← s.cons_tail_support] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    exact hfresh (hey ▸ hys)
  have hrs : (r.append s).IsPath := (Walk.isPath_append r s).2 ⟨hr, hs.tail, hdisjoint⟩
  rw [dist_eq_length_of_isPath ht _ hrs, dist_eq_length_of_isPath ht r hr,
    Walk.length_append, hlen]

/-- An injective path-graph homomorphism gives a simple walk in the same index order. -/
private theorem exists_path_of_pathGraphHom {D : ℕ} (P : pathGraph (D + 1) →g G)
    (hP : Function.Injective P) :
    ∃ p : G.Walk (P 0) (P (Fin.last D)),
      p.IsPath ∧ p.length = D ∧ ∀ i : Fin (D + 1), p.getVert i = P i := by
  let vertices := List.ofFn P
  have hne : vertices ≠ [] :=
    mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero D)
  have hchain : vertices.IsChain G.Adj := List.isChain_ofFn.mpr fun i hi =>
    P.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  let q := Walk.ofSupport vertices hne hchain
  have hfirst : vertices.head hne = P 0 := by simp [vertices]
  have hlast : vertices.getLast hne = P (Fin.last D) := List.getLast_ofFn_succ P
  let p := q.copy hfirst hlast
  have hs : p.support = vertices := by simp [p, q]
  have hlen : p.length = D := by simp [p, q, vertices]
  refine ⟨p, Walk.IsPath.mk' (by rw [hs]; exact List.nodup_ofFn.mpr hP), hlen, ?_⟩
  intro i
  have hi : i.val ≤ p.length := by
    rw [hlen]
    exact Nat.le_of_lt_succ i.isLt
  rw [p.getVert_eq_support_getElem hi]
  simp only [hs, vertices, List.getElem_ofFn, Fin.eta]

/-- Contact distances for a spine specified by an injective path-graph homomorphism. -/
theorem exists_contact_of_pathGraphHom {D : ℕ} (ht : G.IsTree)
    (P : pathGraph (D + 1) →g G) (hP : Function.Injective P) (x : V) :
    ∃ i : Fin (D + 1), ∀ j : Fin (D + 1),
      G.dist x (P j) = G.dist x (P i) + Nat.dist i j := by
  obtain ⟨p, hp, hlen, hpos⟩ := exists_path_of_pathGraphHom P hP
  obtain ⟨i, _, _, _, _, hcontact⟩ := exists_first_contact ht p hp x
  let i' : Fin (D + 1) := ⟨i.val, by simpa [hlen] using i.isLt⟩
  refine ⟨i', fun j => ?_⟩
  let j' : Fin (p.length + 1) := ⟨j.val, by simpa [hlen] using j.isLt⟩
  simpa only [← hpos i', ← hpos j] using hcontact j'

/-- A finite tree's eccentricity is the larger distance to the endpoints of any
diametral path. -/
theorem eccent_eq_max_edist_of_diametral [Finite V] (ht : G.IsTree)
    (hab : G.dist a b = G.diam) (v : V) :
    G.eccent v = max (G.edist v a) (G.edist v b) := by
  classical
  let : Nonempty V := ⟨a⟩
  have htop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp ht.connected
  obtain ⟨p, hp, hpdist⟩ := ht.connected.exists_path_of_dist a b
  have hpdiam : p.length = G.diam := hpdist.trans hab
  let first : Fin (p.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let last : Fin (p.length + 1) := ⟨p.length, Nat.lt_succ_self _⟩
  have at_first (x : V) (i : Fin (p.length + 1))
      (h : ∀ j : Fin (p.length + 1),
        G.dist x (p.getVert j) = G.dist x (p.getVert i) + Nat.dist i j) :
      G.dist x a = G.dist x (p.getVert i) + i.val := by
    simpa [first, Nat.dist_eq_sub_of_le_right (Nat.zero_le i.val)] using h first
  have at_last (x : V) (i : Fin (p.length + 1))
      (h : ∀ j : Fin (p.length + 1),
        G.dist x (p.getVert j) = G.dist x (p.getVert i) + Nat.dist i j) :
      G.dist x b = G.dist x (p.getVert i) + (p.length - i.val) := by
    simpa [last, Nat.dist_eq_sub_of_le (Nat.le_of_lt_succ i.isLt)] using h last
  obtain ⟨i, _, _, _, _, hv⟩ := exists_first_contact ht p hp v
  apply le_antisymm
  · refine (eccent_le_iff _ _).2 fun w => ?_
    obtain ⟨j, _, _, _, _, hw⟩ := exists_first_contact ht p hp w
    have hj : j.val ≤ p.length := Nat.le_of_lt_succ j.isLt
    have hwa := at_first w j hw
    have hwb := at_last w j hw
    have hwa_le : G.dist w a ≤ p.length := hpdiam ▸ dist_le_diam htop
    have hwb_le : G.dist w b ≤ p.length := hpdiam ▸ dist_le_diam htop
    have htriangle := ht.connected.dist_triangle (u := v) (v := p.getVert j) (w := w)
    rw [hv j, dist_comm (u := p.getVert j)] at htriangle
    rw [← (ht.connected v w).coe_dist_eq_edist,
      ← (ht.connected v a).coe_dist_eq_edist, ← (ht.connected v b).coe_dist_eq_edist]
    rcases le_total j.val i.val with hji | hij
    · rw [Nat.dist_eq_sub_of_le_right hji] at htriangle
      have hle : G.dist v w ≤ G.dist v a := by
        have := at_first v i hv
        omega
      exact (show (G.dist v w : ℕ∞) ≤ G.dist v a by exact_mod_cast hle).trans (le_max_left ..)
    · rw [Nat.dist_eq_sub_of_le hij] at htriangle
      have hle : G.dist v w ≤ G.dist v b := by
        have := at_last v i hv
        omega
      exact (show (G.dist v w : ℕ∞) ≤ G.dist v b by exact_mod_cast hle).trans (le_max_right ..)
  · exact max_le edist_le_eccent edist_le_eccent

end SimpleGraph.TreeContact
