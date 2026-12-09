/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/Geometry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Geometry. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
namespace PinedaGeometry

variable {V : Type*} {G : SimpleGraph V} {a b r u v : V}

/-- The unique simple walk between two actual vertices of a tree. -/
noncomputable def treeWalk (ht : G.IsTree) (u v : V) : G.Walk u v :=
  (ht.existsUnique_path u v).exists.choose

theorem treeWalk_isPath (ht : G.IsTree) (u v : V) : (treeWalk ht u v).IsPath :=
  (ht.existsUnique_path u v).exists.choose_spec

theorem treeWalk_eq (ht : G.IsTree) {p : G.Walk u v} (hp : p.IsPath) :
    treeWalk ht u v = p :=
  (ht.existsUnique_path u v).unique (treeWalk_isPath ht u v) hp

/-- Real arc length of a walk, counting each traversal of an edge. -/
def walkLength (w : Sym2 V → ℝ) (p : G.Walk u v) : ℝ :=
  (p.edges.map w).sum

@[simp] theorem walkLength_nil (w : Sym2 V → ℝ) :
    walkLength w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem walkLength_cons (w : Sym2 V → ℝ) {z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    walkLength w (p.cons h) = w s(u,v) + walkLength w p := rfl

@[simp] theorem walkLength_append (w : Sym2 V → ℝ) {z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkLength w (p.append q) = walkLength w p + walkLength w q := by
  simp [walkLength, Walk.edges_append]

@[simp] theorem walkLength_reverse (w : Sym2 V → ℝ) (p : G.Walk u v) :
    walkLength w p.reverse = walkLength w p := by
  simp [walkLength, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem walkLength_nonneg (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (p : G.Walk u v) : 0 ≤ walkLength w p := by
  induction p with
  | nil => simp
  | cons h _ ih => exact add_nonneg (hw _ h).le ih

theorem walkLength_pos (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (p : G.Walk u v) (h : ¬p.Nil) : 0 < walkLength w p := by
  cases p with
  | nil => simp at h
  | cons e p => exact add_pos_of_pos_of_nonneg (hw _ e) (walkLength_nonneg w hw p)

/-- Weighted distance on vertices, extracted from the actual tree. -/
noncomputable def treeDist (ht : G.IsTree) (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  walkLength w (treeWalk ht u v)

theorem treeDist_eq (ht : G.IsTree) (w : Sym2 V → ℝ)
    {p : G.Walk u v} (hp : p.IsPath) : treeDist ht w u v = walkLength w p :=
  congrArg (walkLength w) (treeWalk_eq ht hp)

theorem treeDist_symm (ht : G.IsTree) (w : Sym2 V → ℝ) (u v : V) :
    treeDist ht w v u = treeDist ht w u v := by
  rw [treeDist_eq ht w (treeWalk_isPath ht u v).reverse, walkLength_reverse]
  rfl

/-- A walk from a spine vertex with all subsequent vertices outside the spine. -/
def LeavesSpine (s : G.Walk a b) (p : G.Walk r v) : Prop :=
  r ∈ s.support ∧ ∀ z ∈ p.support.tail, z ∉ s.support

theorem support_tail_of_ne {p : G.Walk u v} {z : V}
    (h : z ∈ p.support) (hne : z ≠ u) : z ∈ p.support.tail :=
  ((p.mem_support_iff).mp h).resolve_left hne

theorem path_append_of_leavesSpine {s : G.Walk a b} {p : G.Walk u r}
    {q : G.Walk r v} (hp : p.IsPath) (hq : q.IsPath) (hs : p.support ⊆ s.support)
    (hleave : LeavesSpine s q) : (p.append q).IsPath := by
  exact (p.isPath_append q).2 ⟨hp, hq.tail, fun _ hx hy => hleave.2 _ hy (hs hx)⟩

theorem exists_path_inside_spine (s : G.Walk a b)
    {x y : V} (hx : x ∈ s.support) (hy : y ∈ s.support) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support ⊆ s.support := by
  classical
  let p := (s.takeUntil x hx).reverse.append (s.takeUntil y hy)
  refine ⟨p.toPath, p.toPath.isPath, ?_⟩
  intro z hz
  have hm := p.support_toPath_subset_support hz
  rcases ((Walk.mem_support_append_iff _ _).mp hm) with hl | hr
  · exact s.support_takeUntil_subset_support hx (by simpa [Walk.support_reverse] using hl)
  · exact s.support_takeUntil_subset_support hy hr

private theorem exists_exit_prefix (s : G.Walk a b) {z t : V}
    (p : G.Walk z t) (hp : p.IsPath) (ht : t ∈ s.support) :
    ∃ (r : V) (q : G.Walk r z), q.IsPath ∧ LeavesSpine s q ∧ q.support ⊆ p.support := by
  classical
  induction p with
  | nil => exact ⟨_, .nil, Walk.IsPath.nil, ⟨ht, by simp⟩, by simp⟩
  | @cons z y t h p ih =>
    by_cases hz : z ∈ s.support
    · exact ⟨z, .nil, Walk.IsPath.nil, ⟨hz, by simp⟩, by simp⟩
    · obtain ⟨r, q, hq, hr, hsub⟩ := ih hp.of_cons ht
      have hn : z ∉ q.support := fun hm => ((Walk.cons_isPath_iff h p).mp hp).2 (hsub hm)
      refine ⟨r, q.concat h.symm, hq.concat hn _, ⟨hr.1, ?_⟩, ?_⟩
      · intro x hx
        rcases (Walk.mem_tail_support_append_iff _ _).mp hx with hqx | hex
        · exact hr.2 x hqx
        · have he : x = z := by simpa using hex
          exact he ▸ hz
      · intro x hx
        rcases (Walk.mem_support_append_iff _ _).mp hx with hqx | hex
        · exact List.mem_cons_of_mem _ (hsub hqx)
        · have he : x = y ∨ x = z := by simpa using hex
          rcases he with rfl | rfl
          · exact List.mem_cons_of_mem _ p.start_mem_support
          · exact List.mem_cons_self

/-- Each vertex outside the spine can be reached by a path leaving the spine once. -/
theorem exists_pendant_prefix (ht : G.IsTree) (s : G.Walk a b) (v : V) :
    ∃ (r : V) (q : G.Walk r v), q.IsPath ∧ LeavesSpine s q := by
  obtain ⟨r, q, hq, hs, _⟩ := exists_exit_prefix s (treeWalk ht v a)
    (treeWalk_isPath ht v a) s.start_mem_support
  exact ⟨r, q, hq, hs⟩

/-- The spine vertex from which a path leaves is unique. -/
theorem attachment_unique (ht : G.IsTree) {s : G.Walk a b} {r' : V}
    {p : G.Walk r v} {q : G.Walk r' v} (hp : p.IsPath) (hq : q.IsPath)
    (hps : LeavesSpine s p) (hqs : LeavesSpine s q) : r = r' := by
  obtain ⟨k, hk, hks⟩ := exists_path_inside_spine s hps.1 hqs.1
  have h := (ht.existsUnique_path r v).unique hp (path_append_of_leavesSpine hk hq hks hqs)
  by_contra hne
  have hmem : r' ∈ p.support := h ▸ ((Walk.mem_support_append_iff _ _).mpr (Or.inl k.end_mem_support))
  exact hps.2 _ (support_tail_of_ne hmem (Ne.symm hne)) hqs.1

/-- The weighted diameter bound uses both actual paths from the spine endpoints. -/
theorem pendant_distance_bound [DecidableEq V] (ht : G.IsTree) (w : Sym2 V → ℝ)
    {s : G.Walk a b} (hs : s.IsPath)
    (hdiam : ∀ y z, treeDist ht w y z ≤ walkLength w s)
    {q : G.Walk r v} (hq : q.IsPath) (hleave : LeavesSpine s q) :
    let x := walkLength w (s.takeUntil r hleave.1)
    let D := walkLength w s
    let l := walkLength w q
    treeDist ht w a v = x + l ∧ treeDist ht w b v = D - x + l ∧
      l ≤ min x (D - x) := by
  classical
  dsimp only
  let p := s.takeUntil r hleave.1
  let k := s.dropUntil r hleave.1
  have ha := path_append_of_leavesSpine (hs.takeUntil hleave.1) hq
    (s.support_takeUntil_subset_support hleave.1) hleave
  have hb := path_append_of_leavesSpine (hs.dropUntil hleave.1).reverse hq
    (fun z hz => s.support_dropUntil_subset_support hleave.1
      (by simpa [Walk.support_reverse] using hz)) hleave
  have h₁ : treeDist ht w a v = walkLength w p + walkLength w q := by
    rw [treeDist_eq ht w ha, walkLength_append]
  have h₂ : treeDist ht w b v = walkLength w k + walkLength w q := by
    rw [treeDist_eq ht w hb, walkLength_append, walkLength_reverse]
  have h₃ : walkLength w p + walkLength w k = walkLength w s := by
    rw [← walkLength_append, Walk.take_spec]
  have h₄ := hdiam a v
  have h₅ := hdiam b v
  rw [h₁] at h₄
  rw [h₂] at h₅
  change _ = walkLength w p + _ ∧ _ = walkLength w s - walkLength w p + _ ∧
    _ ≤ min (walkLength w p) (walkLength w s - walkLength w p)
  exact ⟨h₁, by linarith, le_min (by linarith) (by linarith)⟩

/-- Vertices of the induced graph left after removing the spine. -/
def offSpine (s : G.Walk a b) : Set V := {z | z ∉ s.support}

private theorem mapped_support_off {s : G.Walk a b} {x y : offSpine s}
    (p : (G.induce (offSpine s)).Walk x y) :
    ∀ z ∈ (p.map (Embedding.induce (offSpine s)).toHom).support, z ∉ s.support := by
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  exact j.property

private theorem component_prefix (s : G.Walk a b)
    (C : (G.induce (offSpine s)).ConnectedComponent)
    {x y : offSpine s} (hx : x ∈ C.supp) (hy : y ∈ C.supp)
    (hr : r ∈ s.support) (he : G.Adj r x.val) :
    ∃ q : G.Walk r y.val, q.IsPath ∧ LeavesSpine s q ∧ q.snd = x.val := by
  classical
  let p := (C.reachable_of_mem_supp hx hy).some.toPath
  let k : G.Walk x.val y.val := p.val.map (Embedding.induce (offSpine s)).toHom
  have hk : k.IsPath := p.property.map Subtype.val_injective
  exact ⟨k.cons he, hk.cons (fun h => mapped_support_off p.val r h hr),
    ⟨hr, mapped_support_off p.val⟩, k.snd_cons he⟩

/-- An off-spine component has exactly one edge to the spine, including its endpoint in the component. -/
theorem component_boundary (ht : G.IsTree) (s : G.Walk a b)
    (C : (G.induce (offSpine s)).ConnectedComponent) :
    ∃ (r : V) (x : offSpine s), r ∈ s.support ∧ x ∈ C.supp ∧ G.Adj r x.val ∧
      ∀ {r' : V} {x' : offSpine s}, r' ∈ s.support → x' ∈ C.supp → G.Adj r' x'.val →
        r' = r ∧ x' = x := by
  classical
  obtain ⟨y, hy⟩ := C.nonempty_supp
  obtain ⟨r, q, hq, hr, _⟩ := exists_exit_prefix s (treeWalk ht y.val a)
    (treeWalk_isPath ht y.val a) s.start_mem_support
  cases q with
  | nil => exact (y.property hr.1).elim
  | @cons _ c _ he p =>
    let x : offSpine s := ⟨c, hr.2 c p.start_mem_support⟩
    have hsubset : ∀ z ∈ p.support, z ∈ offSpine s := hr.2
    have hxy : (G.induce (offSpine s)).Reachable x y :=
      (p.induce (offSpine s) hsubset).reachable
    have hx : x ∈ C.supp := (ConnectedComponent.sound hxy).trans hy
    refine ⟨r, x, hr.1, hx, he, ?_⟩
    intro r' x' hr' hx' he'
    obtain ⟨k, hk, hl, hfirst⟩ := component_prefix s C hx' hy hr' he'
    have hroot := attachment_unique ht hk hq hl hr
    subst r'
    have hpaths := (ht.existsUnique_path r y.val).unique hk hq
    exact ⟨rfl, Subtype.ext (by simpa [x] using hfirst.symm.trans (congrArg Walk.snd hpaths))⟩

private theorem three_le_degree [Fintype V] [DecidableRel G.Adj]
    {z x y t : V} (hx : G.Adj z x) (hy : G.Adj z y) (ht : G.Adj z t)
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) : 3 ≤ G.degree z := by
  classical
  have hsub : ({x,y,t} : Finset V) ⊆ G.neighborFinset z := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact (G.mem_neighborFinset z _).mpr hx
    · exact (G.mem_neighborFinset z _).mpr hy
    · exact (G.mem_neighborFinset z _).mpr ht
  simpa [hxy, hxt, hyt] using Finset.card_le_card hsub

private theorem interior_no_new_neighbor [Fintype V] [DecidableRel G.Adj]
    {t : V} {p : G.Walk r t} (hp : p.IsPath) {i : ℕ} (hi : 0 < i)
    (hit : i < p.length) {z : V} (hz : G.Adj (p.getVert i) z)
    (hdegree : G.degree (p.getVert i) ≤ 2) : z ∈ p.support := by
  have hprev : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have h := (p.adj_getVert_succ (i := i-1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega] at h
  have hnext := p.adj_getVert_succ hit
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro h
    have he := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) h
    omega
  by_contra hn
  have h₁ : p.getVert (i - 1) ≠ z := fun h => hn (h ▸ p.getVert_mem_support _)
  have h₂ : p.getVert (i + 1) ≠ z := fun h => hn (h ▸ p.getVert_mem_support _)
  have := three_le_degree hprev hnext hz hne h₁ h₂
  omega

private theorem tail_in_component {s : G.Walk a b}
    {C : (G.induce (offSpine s)).ConnectedComponent}
    {x : offSpine s} (hx : x ∈ C.supp) {t : V} {q : G.Walk r t}
    (hl : LeavesSpine s q) (hfirst : q.snd = x.val) :
    ∀ (z : offSpine s), z.val ∈ q.support.tail → z ∈ C.supp := by
  cases q with
  | nil => simp
  | @cons _ c _ he p =>
    have hsub : ∀ z ∈ p.support, z ∈ offSpine s := hl.2
    intro z hz
    change z.val ∈ p.support at hz
    have hc : (⟨c, hsub c p.start_mem_support⟩ : offSpine s) = x := Subtype.ext (by simpa using hfirst)
    classical
    have hreach := ((p.takeUntil z.val hz).induce (offSpine s)
      (fun j hj => hsub j (p.support_takeUntil_subset_support hz hj))).reachable
    exact (ConnectedComponent.sound hreach.symm).trans (hc.symm ▸ hx)

/-- The entire off-spine component is the tail of one actual path, starting with its unique
boundary edge. The terminal vertex has degree one in the original tree. -/
theorem component_is_pendant [Fintype V] [DecidableRel G.Adj]
    (ht : G.IsTree) (s : G.Walk a b)
    (hbranch : ∀ z, 3 ≤ G.degree z → z ∈ s.support)
    (C : (G.induce (offSpine s)).ConnectedComponent) :
    ∃ (r t : V) (p : G.Walk r t), p.IsPath ∧ LeavesSpine s p ∧ ¬p.Nil ∧ G.degree t = 1 ∧
      (∀ z : offSpine s, z ∈ C.supp ↔ z.val ∈ p.support.tail) ∧
      (∀ {r' : V} {z : offSpine s}, r' ∈ s.support → z ∈ C.supp → G.Adj r' z.val →
        r' = r ∧ z.val = p.snd) := by
  classical
  obtain ⟨r, x, hr, hx, he, huniq⟩ := component_boundary ht s C
  let : Fintype C.supp := Fintype.ofFinite _
  let X : C.supp := ⟨x, hx⟩
  let len (y : C.supp) := (treeWalk ht r y.val.val).length
  obtain ⟨T, _, hmax⟩ := Finset.exists_max_image Finset.univ len
    (Finset.univ_nonempty_iff.mpr ⟨X⟩)
  let t := T.val
  obtain ⟨p, hp, hleave, hfirst⟩ := component_prefix s C hx T.property hr he
  have hn : ¬p.Nil := fun h => t.property (h.eq ▸ hr)
  have hclosed : ∀ (y : offSpine s), y.val ∈ p.support.tail →
      ∀ (z : offSpine s), G.Adj y.val z.val → z.val ∈ p.support.tail := by
    intro y hy z hz
    have hzr : z.val ≠ r := fun h => z.property (h ▸ hr)
    apply support_tail_of_ne _ hzr
    by_contra hnew
    by_cases hyt : y = t
    · subst y
      have hzc : z ∈ C.supp := C.mem_supp_of_adj_mem_supp T.property hz
      have hlong := hmax (⟨z, hzc⟩ : C.supp) (Finset.mem_univ _)
      change (treeWalk ht r z.val).length ≤ (treeWalk ht r t.val).length at hlong
      rw [treeWalk_eq ht (hp.concat hnew hz), treeWalk_eq ht hp, Walk.length_concat] at hlong
      omega
    · obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp
        (List.mem_of_mem_tail hy)
      have hi₀ : 0 < i := by
        by_contra hn₀
        have : i = 0 := by omega
        exact y.property ((by simpa [this] using hi : r = y.val) ▸ hr)
      have hi₁ : i < p.length := by
        by_contra hn₁
        have : i = p.length := by omega
        exact hyt (Subtype.ext (by simpa [this] using hi.symm))
      have hd : G.degree y.val ≤ 2 := by
        by_contra hc
        exact y.property (hbranch _ (by omega))
      exact hnew (interior_no_new_neighbor hp hi₀ hi₁ (hi ▸ hz) (hi ▸ hd))
  have hcover : ∀ z : offSpine s, z ∈ C.supp ↔ z.val ∈ p.support.tail := by
    intro z
    refine ⟨?_, tail_in_component hx hleave hfirst z⟩
    intro hz
    obtain ⟨k⟩ := C.reachable_of_mem_supp hx hz
    have hstart : x.val ∈ p.support.tail := hfirst ▸ Walk.snd_mem_tail_support hn
    have propagate {j l : offSpine s} (q : (G.induce (offSpine s)).Walk j l) :
        j.val ∈ p.support.tail → l.val ∈ p.support.tail := by
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun hj => ih (hclosed _ hj _ h)
    exact propagate k hstart
  have hleaf : G.degree t.val = 1 := by
    rw [G.degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.penultimate, (p.adj_penultimate hn).symm, ?_⟩
    intro z hz
    apply ht.isAcyclic.eq_penultimate_of_adj_end hp hz
    by_contra hnew
    by_cases hzs : z ∈ s.support
    · have h := huniq hzs T.property hz.symm
      exact hnew (h.1 ▸ p.start_mem_support)
    · have hc := hclosed t (Walk.end_mem_tail_support hn) ⟨z, hzs⟩ hz
      exact hnew (List.mem_of_mem_tail hc)
  refine ⟨r, t.val, p, hp, hleave, hn, hleaf, hcover, ?_⟩
  intro r' z hr' hz he'
  obtain ⟨h₁, h₂⟩ := huniq hr' hz he'
  exact ⟨h₁, (congrArg Subtype.val h₂).trans hfirst.symm⟩

/-- The weighted path distance minimizes length over all graph walks. -/
theorem treeDist_le_walk (ht : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (p : G.Walk u v) :
    treeDist ht w u v ≤ walkLength w p := by
  classical
  rw [treeDist_eq ht w p.bypass_isPath]
  unfold walkLength
  refine (p.edges_bypass_sublist_edges.map w).sum_le_sum ?_
  intro l hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  exact (hw e (p.edges_subset_edgeSet he)).le

theorem treeDist_triangle (ht : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (x y z : V) :
    treeDist ht w x z ≤ treeDist ht w x y + treeDist ht w y z := by
  simpa only [walkLength_append, treeDist] using
    treeDist_le_walk ht w hw ((treeWalk ht x y).append (treeWalk ht y z))

theorem treeDist_eq_zero_iff (ht : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : treeDist ht w u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have hpos := walkLength_pos w hw (treeWalk ht u v) (fun hnil => hne hnil.eq)
    exact hpos.ne' h
  · rintro rfl
    rw [treeDist_eq ht w (Walk.IsPath.nil (G := G)), walkLength_nil]

/-- In a tree an edge between vertices of a walk is already used by that walk. -/
theorem adj_on_walk_mem_edges (ht : G.IsTree) {p : G.Walk a b}
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (he : G.Adj x y) :
    s(x,y) ∈ p.edges := by
  classical
  have hb := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) he
  have hm := ((p.takeUntil x hx).reverse.append (p.takeUntil y hy)).mem_edges_of_not_reachable_deleteEdges
    (isBridge_iff.mp hb)
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hm
  exact hm.elim (fun h => p.edges_takeUntil_subset_edges hx h) (fun h => p.edges_takeUntil_subset_edges hy h)

/-- The endpoints of a positive-length, weighted diametral path are leaves. -/
theorem diameter_endpoint_degree [Fintype V] [DecidableRel G.Adj]
    (ht : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {s : G.Walk a b} (hs : s.IsPath) (hn : ¬s.Nil)
    (hdiam : ∀ x y, treeDist ht w x y ≤ walkLength w s) :
    G.degree a = 1 ∧ G.degree b = 1 := by
  have left {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hnp : ¬p.Nil)
      (hm : ∀ j k, treeDist ht w j k ≤ walkLength w p) : G.degree x = 1 := by
    rw [G.degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.snd, p.adj_snd hnp, ?_⟩
    intro z hz
    apply ht.isAcyclic.eq_snd_of_adj_start hp hz
    by_contra hnew
    have hbound := hm z y
    rw [treeDist_eq ht w (hp.cons (h := hz.symm) hnew), walkLength_cons] at hbound
    have hpos := hw s(z,x) hz.symm
    linarith
  exact ⟨left s hs hn hdiam, left s.reverse hs.reverse (by simpa) (by simpa)⟩

/-- The edge set is covered by the spine and the actual component paths. -/
theorem edge_on_spine_or_pendant [Fintype V] [DecidableRel G.Adj]
    (ht : G.IsTree) (s : G.Walk a b) (hbranch : ∀ z, 3 ≤ G.degree z → z ∈ s.support)
    {x y : V} (hxy : G.Adj x y) :
    s(x,y) ∈ s.edges ∨
      ∃ (C : (G.induce (offSpine s)).ConnectedComponent) (r t : V) (p : G.Walk r t),
        p.IsPath ∧ LeavesSpine s p ∧ ¬p.Nil ∧ G.degree t = 1 ∧
        (∀ z : offSpine s, z ∈ C.supp ↔ z.val ∈ p.support.tail) ∧ s(x,y) ∈ p.edges := by
  classical
  have directed {x y : V} (hxy : G.Adj x y) (hy : y ∉ s.support) :
      ∃ (C : (G.induce (offSpine s)).ConnectedComponent) (r t : V) (p : G.Walk r t),
        p.IsPath ∧ LeavesSpine s p ∧ ¬p.Nil ∧ G.degree t = 1 ∧
        (∀ z : offSpine s, z ∈ C.supp ↔ z.val ∈ p.support.tail) ∧ s(x,y) ∈ p.edges := by
    let Y : offSpine s := ⟨y, hy⟩
    let C := (G.induce (offSpine s)).connectedComponentMk Y
    obtain ⟨r, t, p, hp, hl, hn, hleaf, hc, hb⟩ := component_is_pendant ht s hbranch C
    have hyc : Y ∈ C.supp := rfl
    have hyp : y ∈ p.support := List.mem_of_mem_tail ((hc Y).mp hyc)
    have hxp : x ∈ p.support := by
      by_cases hx : x ∈ s.support
      · exact (hb hx hyc hxy).1.symm ▸ p.start_mem_support
      · let X : offSpine s := ⟨x, hx⟩
        have hadj : (G.induce (offSpine s)).Adj Y X := hxy.symm
        exact List.mem_of_mem_tail ((hc X).mp (C.mem_supp_of_adj_mem_supp hyc hadj))
    exact ⟨C, r, t, p, hp, hl, hn, hleaf, hc, adj_on_walk_mem_edges ht hxp hyp hxy⟩
  by_cases hy : y ∈ s.support
  · by_cases hx : x ∈ s.support
    · exact Or.inl (adj_on_walk_mem_edges ht hx hy hxy)
    · exact Or.inr (by simpa only [Sym2.eq_swap] using directed hxy.symm hx)
  · exact Or.inr (directed hxy hy)

/-- Distance along a simple path is the absolute difference of arc-length coordinates at its vertices. -/
theorem path_vertex_coordinates [DecidableEq V] (ht : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {p : G.Walk a b} (hp : p.IsPath)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    treeDist ht w x y = |walkLength w (p.takeUntil y hy) - walkLength w (p.takeUntil x hx)| := by
  have ordered {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support)
      (hxy : p.support.idxOf x ≤ p.support.idxOf y) :
      treeDist ht w x y = walkLength w (p.takeUntil y hy) - walkLength w (p.takeUntil x hx) := by
    let k := p.takeUntil y hy
    have hmem : x ∈ k.support := by
      apply ((p.support_takeUntil_prefix_support hy).mem_iff_idxOf_lt_length x).mpr
      simpa [k, Walk.length_support, Walk.length_takeUntil] using Nat.lt_succ_of_le hxy
    have hsplit := congrArg (walkLength w) (k.take_spec hmem)
    rw [walkLength_append, Walk.takeUntil_takeUntil] at hsplit
    have hlen := treeDist_eq ht w ((hp.takeUntil hy).dropUntil hmem)
    linarith
  rcases le_total (p.support.idxOf x) (p.support.idxOf y) with h | h
  · rw [← ordered hx hy h]
    exact (abs_of_nonneg (walkLength_nonneg w hw (treeWalk ht x y))).symm
  · have h' := ordered hy hx h
    rw [treeDist_symm ht w y x, h']
    have hd : 0 ≤ walkLength w (p.takeUntil x hx) - walkLength w (p.takeUntil y hy) := by
      rw [← h']
      exact walkLength_nonneg w hw _
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The real arclength obtained by concatenating positive intervals covers the full interval.
This uses the ordinary left-to-right coordinate on each constituent interval. -/
theorem interval_of_interval_chain (ls : List ℝ) (hpos : ∀ l ∈ ls, 0 < l)
    (hne : ls ≠ []) (x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ ls.sum) :
    ∃ (i : ℕ) (hi : i < ls.length) (t : ℝ),
      0 ≤ t ∧ t ≤ ls[i] ∧ x = (ls.take i).sum + t := by
  induction ls generalizing x with
  | nil => exact (hne rfl).elim
  | cons l ls ih =>
    have hl := hpos l List.mem_cons_self
    by_cases hxl : x ≤ l
    · exact ⟨0, by simp, x, hx, hxl, by simp⟩
    · have hsum : x - l ≤ ls.sum := by simp only [List.sum_cons] at hxs; linarith
      have hn : ls ≠ [] := by
        intro he
        have : x - l ≤ 0 := by simpa [he] using hsum
        linarith
      obtain ⟨i, hi, t, ht, htl, he⟩ := ih
        (fun j hj => hpos j (List.mem_cons_of_mem _ hj)) hn (x - l) (by linarith) hsum
      exact ⟨i + 1, by simpa using hi, t, ht, htl, by simp; linarith⟩

/-- Every arclength along a nonempty actual graph path has an edge-local representative. -/
theorem walk_interval_coverage (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (p : G.Walk u v) (hn : ¬p.Nil) (x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ walkLength w p) :
    ∃ (i : ℕ) (hi : i < p.edges.length) (t : ℝ),
      0 ≤ t ∧ t ≤ w p.edges[i] ∧ x = ((p.edges.take i).map w).sum + t := by
  obtain ⟨i, hi, t, h0, hl, he⟩ := interval_of_interval_chain (p.edges.map w)
    (by
      intro l hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      exact hw e (p.edges_subset_edgeSet he))
    (by simpa using hn) x hx hxs
  exact ⟨i, by simpa using hi, t, h0, by simpa using hl, by simpa [List.map_take] using he⟩

/-- Reversing orientation on a subdivided edge preserves both local endpoint distances. -/
theorem subdivision_lengths {L t : ℝ} (h₀ : 0 < t) (h₁ : t < L) :
    0 < L - t ∧ 0 < t ∧ t + (L - t) = L ∧ L - (L - t) = t := by
  exact ⟨sub_pos.mpr h₁, h₀, by linarith, by linarith⟩

/-- Join two pendant prefixes with disjoint off-spine tails by the actual intervening spine path. -/
theorem distance_across_pendants [DecidableEq V] (ht : G.IsTree)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {s : G.Walk a b} (hs : s.IsPath) {r' : V}
    {p : G.Walk r u} {q : G.Walk r' v}
    (hp : p.IsPath) (hq : q.IsPath) (hl : LeavesSpine s p) (hr : LeavesSpine s q)
    (hdis : p.support.tail.Disjoint q.support.tail) :
    treeDist ht w u v = walkLength w p +
      |walkLength w (s.takeUntil r' hr.1) - walkLength w (s.takeUntil r hl.1)| +
      walkLength w q := by
  obtain ⟨k, hk, hsub⟩ := exists_path_inside_spine s hl.1 hr.1
  have hpk : (p.reverse.append k).IsPath := by
    refine (p.reverse.isPath_append k).mpr ⟨hp.reverse, hk.tail, ?_⟩
    intro z hz hzt
    have hsp := hsub (List.mem_of_mem_tail hzt)
    have hz' : z ∈ p.support := by simpa [Walk.support_reverse] using hz
    have hzr : z = r := ((p.mem_support_iff).mp hz').resolve_right (fun h => hl.2 _ h hsp)
    subst z
    exact (List.nodup_cons.mp (k.cons_tail_support ▸ hk.support_nodup)).1 hzt
  have hpq : ((p.reverse.append k).append q).IsPath := by
    refine ((p.reverse.append k).isPath_append q).mpr ⟨hpk, hq.tail, ?_⟩
    intro z hz hzt
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · have hz' : z ∈ p.support := by simpa [Walk.support_reverse] using h
      rcases (p.mem_support_iff).mp hz' with hzr | htail
      · exact hr.2 _ hzt (hzr.symm ▸ hl.1)
      · exact hdis htail hzt
    · exact hr.2 _ hzt (hsub h)
  have hmid := path_vertex_coordinates ht w hw hs hl.1 hr.1
  rw [treeDist_eq ht w hk] at hmid
  rw [treeDist_eq ht w hpq, walkLength_append, walkLength_append, walkLength_reverse, hmid]

/-- A diametral path with all branch vertices gives positive pendant lengths, interior
attachments, and the registered upper bound for every induced component. -/
theorem diametral_component_coordinates [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ht : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {s : G.Walk a b} (hs : s.IsPath)
    (hdiam : ∀ y z, treeDist ht w y z ≤ walkLength w s)
    (hbranch : ∀ z, 3 ≤ G.degree z → z ∈ s.support)
    (C : (G.induce (offSpine s)).ConnectedComponent) :
    ∃ (r t : V) (p : G.Walk r t) (hl : LeavesSpine s p),
      p.IsPath ∧ G.degree t = 1 ∧
      (∀ z : offSpine s, z ∈ C.supp ↔ z.val ∈ p.support.tail) ∧
      (∀ {r' : V} {z : offSpine s}, r' ∈ s.support → z ∈ C.supp → G.Adj r' z.val →
        r' = r ∧ z.val = p.snd) ∧
      let D := walkLength w s
      let x := walkLength w (s.takeUntil r hl.1)
      let l := walkLength w p
      0 < x ∧ x < D ∧ 0 < l ∧ l ≤ min x (D - x) ∧
      treeDist ht w a t = x + l ∧ treeDist ht w b t = D - x + l := by
  obtain ⟨r, t, p, hp, hl, hn, hleaf, hc, hb⟩ := component_is_pendant ht s hbranch C
  obtain ⟨h₁, h₂, hbound⟩ := pendant_distance_bound ht w hs hdiam hp hl
  have hpos := walkLength_pos w hw p hn
  have hx := hbound.trans (min_le_left _ _)
  have hD := hbound.trans (min_le_right _ _)
  exact ⟨r, t, p, hl, hp, hleaf, hc, hb, by linarith, by linarith, hpos, hbound, h₁, h₂⟩

/-- An oriented edge position represented on a walk, allowing the walk to traverse the edge
in either direction. The coordinate is cumulative arclength from the start of the walk. -/
def OnWalkAt (w : Sym2 V → ℝ) (p : G.Walk a b) (x y : V) (t c : ℝ) : Prop :=
  ∃ (i : ℕ) (hi : i < p.edges.length),
    (p.getVert i = x ∧ p.getVert (i + 1) = y ∧ c = ((p.edges.take i).map w).sum + t) ∨
    (p.getVert i = y ∧ p.getVert (i + 1) = x ∧
      c = ((p.edges.take i).map w).sum + (w p.edges[i] - t))

theorem edge_position_on_walk (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {p : G.Walk a b} {x y : V} (he : s(x,y) ∈ p.edges)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ w s(x,y)) :
    ∃ c, 0 ≤ c ∧ c ≤ walkLength w p ∧ OnWalkAt w p x y t c := by
  obtain ⟨i, hi, ho⟩ := (p.mk_mem_edges_iff_exists).mp he
  have hi' : i < p.edges.length := by simpa
  have he' : p.edges[i] = s(x,y) := (Walk.getElem_edges hi').trans ho
  have nonneg (l : List (Sym2 V)) (hl : l ⊆ p.edges) : 0 ≤ (l.map w).sum := by
    apply List.sum_nonneg
    intro j hj
    obtain ⟨e, hz, rfl⟩ := List.mem_map.mp hj
    exact (hw _ (p.edges_subset_edgeSet (hl hz))).le
  have hpre := nonneg (p.edges.take i) (List.take_sublist _ _).subset
  have hpost := nonneg (p.edges.drop (i + 1)) (List.drop_sublist _ _).subset
  have hsplit : walkLength w p =
      ((p.edges.take i).map w).sum + w s(x,y) + ((p.edges.drop (i + 1)).map w).sum := by
    have hh := congrArg (fun l : List (Sym2 V) => (l.map w).sum)
      (List.take_append_drop i p.edges)
    rw [List.drop_eq_getElem_cons hi', List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, he'] at hh
    exact hh.symm.trans (add_assoc _ _ _).symm
  rcases Sym2.eq_iff.mp ho with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨_, add_nonneg hpre h₀, by linarith, i, hi', Or.inl ⟨hx, hy, rfl⟩⟩
  · refine ⟨((p.edges.take i).map w).sum + (w p.edges[i] - t), ?_, ?_,
      i, hi', Or.inr ⟨hx, hy, rfl⟩⟩ <;> rw [he'] <;> linarith

/-- Every edge-local point of the tree lies on the spine or one of the pendant paths
of an actual component. This is a coverage statement for oriented representatives. -/
theorem edge_position_on_spine_or_pendant [Fintype V] [DecidableRel G.Adj]
    (ht : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (s : G.Walk a b) (hbranch : ∀ z, 3 ≤ G.degree z → z ∈ s.support)
    {x y : V} (hxy : G.Adj x y) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ w s(x,y)) :
    (∃ c, 0 ≤ c ∧ c ≤ walkLength w s ∧ OnWalkAt w s x y t c) ∨
      ∃ (C : (G.induce (offSpine s)).ConnectedComponent) (r z : V) (p : G.Walk r z),
        p.IsPath ∧ LeavesSpine s p ∧ G.degree z = 1 ∧
        (∀ j : offSpine s, j ∈ C.supp ↔ j.val ∈ p.support.tail) ∧
        ∃ c, 0 ≤ c ∧ c ≤ walkLength w p ∧ OnWalkAt w p x y t c := by
  rcases edge_on_spine_or_pendant ht s hbranch hxy with he | ⟨C, r, z, p, hp, hl, _, hd, hc, he⟩
  · exact Or.inl (edge_position_on_walk w hw he h₀ h₁)
  · exact Or.inr ⟨C, r, z, p, hp, hl, hd, hc, edge_position_on_walk w hw he h₀ h₁⟩

end PinedaGeometry

#print axioms PinedaGeometry.diametral_component_coordinates
#print axioms PinedaGeometry.diameter_endpoint_degree
#print axioms PinedaGeometry.treeDist_triangle
#print axioms PinedaGeometry.treeDist_eq_zero_iff
#print axioms PinedaGeometry.distance_across_pendants
#print axioms PinedaGeometry.walk_interval_coverage
#print axioms PinedaGeometry.edge_position_on_spine_or_pendant
#print axioms PinedaGeometry.subdivision_lengths
