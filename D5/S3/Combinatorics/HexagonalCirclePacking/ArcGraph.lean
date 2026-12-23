/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/ArcGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/ArcGraph
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Valid translated circular arcs form a continuous graph in the quarter plane. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.LatticeDisks
import Mathlib.Topology.Piecewise

/-! Valid translated circular arcs form a continuous graph in the quarter plane. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

def upperArc : Arc → Bool
  | .u | .f | .d => true
  | .barU | .barF | .barD => false

noncomputable def cap (c : PackingPoint) (x : ℝ) : ℝ :=
  Real.sqrt (4 - (x - (locate c).1) ^ 2)

/-- Upper or lower radius - two semicircle, restricted to the translated
    interval of the chosen arc by arcGraph. -/
noncomputable def arcY (c : PackingPoint) (a : Arc) (x : ℝ) : ℝ :=
  if upperArc a then (locate c).2 + cap c x else (locate c).2 - cap c x

def arcBegin (c : PackingPoint) (a : Arc) : PackingPoint :=
  offsetPoint c (paperStartOffset a)

def arcEnd (c : PackingPoint) (a : Arc) : PackingPoint :=
  offsetPoint c (paperFinishOffset a)

def arcGraph (c : PackingPoint) (a : Arc) (p : Plane) : Prop :=
  (arcBegin c a).1 ≤ p.1 ∧ p.1 ≤ (arcEnd c a).1 ∧ p.2 = arcY c a p.1

/-- The graph formed by starting at the real - plane image of the first point
    and following the actual translated arcs. -/
def traceGraph : PackingPoint → List Arc → Plane → Prop
  | s, [], p => p = locate s
  | s, a :: w, p =>
    let c := (s.1 - (paperStartOffset a).1, s.2 - (paperStartOffset a).2)
    arcGraph c a p ∨ traceGraph (arcEnd c a) w p

private theorem arc_range {c : PackingPoint} {a : Arc} {x : ℝ}
    (hl : (arcBegin c a).1 ≤ x) (hr : x ≤ (arcEnd c a).1) :
    -(2 : ℝ) ≤ x - (locate c).1 ∧ x - (locate c).1 ≤ 2 := by
  cases a <;>
    push_cast [arcBegin, arcEnd, offsetPoint, paperStartOffset, paperFinishOffset] at hl hr <;>
    simp only [locate] <;> constructor <;> linarith

theorem cap_sq (c : PackingPoint) {x : ℝ}
    (hl : -(2 : ℝ) ≤ x - (locate c).1) (hr : x - (locate c).1 ≤ 2) :
    (cap c x) ^ 2 = 4 - (x - (locate c).1) ^ 2 := by
  apply Real.sq_sqrt
  nlinarith only [mul_nonneg (show 0 ≤ 2 + (x - (locate c).1) by linarith)
    (show 0 ≤ 2 - (x - (locate c).1) by linarith)]

theorem cap_pos (c : PackingPoint) {x : ℝ}
    (hl : -(2 : ℝ) < x - (locate c).1) (hr : x - (locate c).1 < 2) :
    0 < cap c x := by
  apply Real.sqrt_pos.2
  nlinarith only [mul_pos (show 0 < 2 + (x - (locate c).1) by linarith)
    (show 0 < 2 - (x - (locate c).1) by linarith)]

theorem arc_strict_range {c : PackingPoint} {a : Arc} {x : ℝ}
    (hl : (arcBegin c a).1 < x) (hr : x < (arcEnd c a).1) :
    -(2 : ℝ) < x - (locate c).1 ∧ x - (locate c).1 < 2 := by
  cases a <;>
    push_cast [arcBegin, arcEnd, offsetPoint, paperStartOffset, paperFinishOffset] at hl hr <;>
    simp only [locate] <;> constructor <;> linarith

theorem arcGraph_onCircle {c : PackingPoint} {a : Arc} {p : Plane}
    (hp : arcGraph c a p) : distSq p (locate c) = 4 := by
  obtain ⟨hl, hr, he⟩ := hp
  obtain ⟨hl', hr'⟩ := arc_range hl hr
  have hs := cap_sq c hl' hr'
  unfold distSq
  rw [he]
  unfold arcY
  split <;> nlinarith only [hs]

private theorem arcY_continuous (c : PackingPoint) (a : Arc) : Continuous (arcY c a) := by
  have hc : Continuous (cap c) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt
  unfold arcY
  split
  · exact continuous_const.add hc
  · exact continuous_const.sub hc

private theorem arcY_begin (c : PackingPoint) (a : Arc) :
    arcY c a (locate (arcBegin c a)).1 = (locate (arcBegin c a)).2 := by
  cases a <;>
    push_cast [arcY, cap, upperArc, locate, arcBegin, offsetPoint, paperStartOffset] <;>
    ring_nf <;> norm_num

private theorem arcY_end (c : PackingPoint) (a : Arc) :
    arcY c a (locate (arcEnd c a)).1 = (locate (arcEnd c a)).2 := by
  cases a <;>
    push_cast [arcY, cap, upperArc, locate, arcEnd, offsetPoint, paperFinishOffset] <;>
    ring_nf <;> norm_num

theorem edge_data {v z : Vertex} {a : Arc} (e : ArcEdge v a z) (hv : PaperPort v) :
    PaperCenter (paperArcOwner v a) ∧ arcBegin (paperArcOwner v a) a = v.point ∧
      arcEnd (paperArcOwner v a) a = z.point := by
  have hz : 0 ≤ z.point.2 := Int.natCast_nonneg z.height
  obtain ⟨c, hc, hs, ht⟩ := (arcEdge_iff_paperArcEndpoints hv hz).1 ⟨_, e, rfl⟩
  have he : paperArcOwner v a = c := by
    apply Prod.ext
    · have hx := congrArg Prod.fst hs
      dsimp [paperArcOwner, Vertex.point, offsetPoint] at hx ⊢
      omega
    · have hy := congrArg Prod.snd hs
      dsimp [paperArcOwner, Vertex.point, offsetPoint] at hy ⊢
      omega
  rw [he]
  exact ⟨hc, hs.symm, ht.symm⟩

theorem traceGraph_cons {v z : Vertex} {a : Arc} {w : List Arc} {p : Plane}
    (e : ArcEdge v a z) (hv : PaperPort v) :
    traceGraph v.point (a :: w) p ↔
      arcGraph (paperArcOwner v a) a p ∨ traceGraph z.point w p := by
  change (arcGraph (paperArcOwner v a) a p ∨ traceGraph (arcEnd (paperArcOwner v a) a) w p) ↔ _
  rw [(edge_data e hv).2.2]

theorem real_circle_iff {c q : PackingPoint} :
    distSq (locate q) (locate c) = 4 ↔ paperOnCircle c q := by
  have he : distSq (locate q) (locate c) =
      (((c.1 - q.1) ^ 2 + 3 * (c.2 - q.2) ^ 2 : Int) : ℝ) := by
    push_cast [distSq, locate]
    linear_combination ((c.2 : ℝ) - (q.2 : ℝ)) ^ 2 * sqrtThree_sq
  rw [he]
  exact_mod_cast (Iff.rfl : ((c.1 - q.1) ^ 2 + 3 * (c.2 - q.2) ^ 2 : Int) = 4 ↔ paperOnCircle c q)

theorem locate_vert (v : Vertex) : locate v.point = ((v.x : ℝ), Real.sqrt 3 * v.height) := by
  simp [locate, Vertex.point]

theorem arcGraph_begin {v z : Vertex} {a : Arc} (e : ArcEdge v a z) (hv : PaperPort v) :
    arcGraph (paperArcOwner v a) a (locate v.point) := by
  obtain ⟨_, hb, he⟩ := edge_data e hv
  have hy := arcY_begin (paperArcOwner v a) a
  rw [hb] at hy
  unfold arcGraph
  rw [hb, he, locate_vert]
  simp only [Vertex.point]
  exact ⟨le_rfl, by exact_mod_cast (ArcEdge.increases_x e).le, (locate_vert v ▸ hy).symm⟩

theorem arcGraph_end {v z : Vertex} {a : Arc} (e : ArcEdge v a z) (hv : PaperPort v) :
    arcGraph (paperArcOwner v a) a (locate z.point) := by
  obtain ⟨_, hb, he⟩ := edge_data e hv
  have hy := arcY_end (paperArcOwner v a) a
  rw [he] at hy
  unfold arcGraph
  rw [hb, he, locate_vert]
  simp only [Vertex.point]
  exact ⟨by exact_mod_cast (ArcEdge.increases_x e).le, le_rfl, (locate_vert z ▸ hy).symm⟩

/-- The concatenation is the graph of a continuous height function on its
    closed horizontal domain. -/
theorem traceGraph_continuous {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      f (v.x : ℝ) = (locate v.point).2 ∧ f (z.x : ℝ) = (locate z.point).2 ∧
      ∀ p : Plane, traceGraph v.point w p ↔
        (v.x : ℝ) ≤ p.1 ∧ p.1 ≤ (z.x : ℝ) ∧ p.2 = f p.1 := by
  induction ht with
  | nil v =>
    use fun _ => (locate v.point).2
    refine ⟨continuous_const, rfl, rfl, ?_⟩
    rintro ⟨x, y⟩
    simp [traceGraph, locate_vert, le_antisymm_iff]
    tauto
  | @cons a v u z w vs e tail ih =>
    obtain ⟨g, hgc, hgu, hgz, hg⟩ := ih (e.paperPort hv)
    let c := paperArcOwner v a
    obtain ⟨_, hb, he⟩ := edge_data e hv
    have hae : arcY c a (u.x : ℝ) = (locate u.point).2 := (arcGraph_end e hv).2.2.symm
    have hab : arcY c a (v.x : ℝ) = (locate v.point).2 := (arcGraph_begin e hv).2.2.symm
    have hvu : (v.x : ℝ) ≤ u.x := by exact_mod_cast (ArcEdge.increases_x e).le
    have huz : (u.x : ℝ) ≤ z.x := by exact_mod_cast ArcTrace.x_le tail
    have hc : Continuous (fun x : ℝ => if x ≤ (u.x : ℝ) then arcY c a x else g x) := by
      apply Continuous.piecewise (s := Set.Iic (u.x : ℝ)) _ (arcY_continuous c a) hgc
      intro x hx
      have heq : x = (u.x : ℝ) := Set.mem_singleton_iff.mp (frontier_Iic_subset _ hx)
      rw [heq, hae, hgu]
    refine ⟨_, hc, by rw [ite_eq_left hvu, hab], ?_, ?_⟩
    · by_cases hz : (z.x : ℝ) ≤ u.x
      · rw [ite_eq_left hz, le_antisymm hz huz, hae, ← hgu, ← le_antisymm hz huz, hgz]
      · rwa [ite_eq_right hz]
    · intro p
      rw [traceGraph_cons e hv, hg]
      unfold arcGraph
      rw [hb, he]
      change (((v.x : ℝ) ≤ p.1 ∧ p.1 ≤ (u.x : ℝ) ∧ p.2 = arcY c a p.1) ∨
        ((u.x : ℝ) ≤ p.1 ∧ p.1 ≤ (z.x : ℝ) ∧ p.2 = g p.1)) ↔ _
      by_cases hx : p.1 ≤ (u.x : ℝ)
      · rw [ite_eq_left hx]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, hx.trans huz, h3⟩
          · have hpx := le_antisymm hx h1
            exact ⟨hvu.trans h1, h2, by rwa [hpx, hae, ← hgu, ← hpx]⟩
        · rintro ⟨h1, _, h3⟩
          exact Or.inl ⟨h1, hx, h3⟩
      · rw [ite_eq_right hx]
        constructor
        · rintro (⟨_, h2, _⟩ | ⟨h1, h2, h3⟩)
          · exact False.elim (hx h2)
          · exact ⟨hvu.trans h1, h2, h3⟩
        · rintro ⟨_, h2, h3⟩
          exact Or.inr ⟨(le_of_not_ge hx), h2, h3⟩

theorem traceGraph_vertex {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) {q : Vertex} (hq : q ∈ vs ++ [z]) :
    traceGraph v.point w (locate q.point) := by
  induction ht with
  | nil v =>
    have he : q = v := by simpa using hq
    exact congrArg (fun a : Vertex => locate a.point) he
  | cons e _ ih =>
    rw [traceGraph_cons e hv]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (arcGraph_begin e hv)
    · exact Or.inr (ih (e.paperPort hv) hq)

private theorem midpoint_x_cases {c d : PackingPoint} (h : Neighbors c d) :
    let dx := (midpoint (locate c) (locate d)).1 - (locate c).1
    dx = -2 ∨ dx = -1 ∨ dx = 1 ∨ dx = 2 := by
  have he : (midpoint (locate c) (locate d)).1 - (locate c).1 =
      ((d.1 - c.1 : Int) : ℝ)/2 := by
    push_cast [midpoint, locate]
    ring
  dsimp only
  rw [he]
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    rw [hx] <;> norm_num

/-- A point of a paper arc can lie on the circle of a distinct lattice
    center only at one of the arc's two endpoints. -/
theorem arcGraph_nonowner_endpoint {c d : PackingPoint} {a : Arc} {p : Plane}
    (hc : PaperCenter c) (hd : PaperCenter d) (hne : c ≠ d)
    (hp : arcGraph c a p) (hq : distSq p (locate d) = 4) :
    p = locate (arcBegin c a) ∨ p = locate (arcEnd c a) := by
  obtain ⟨hn, hm, _, _⟩ := lattice_disks_intersection hc hd hne (arcGraph_onCircle hp).le hq.le
  have hx := midpoint_x_cases hn
  rw [← hm] at hx
  have hends : p.1 = (locate (arcBegin c a)).1 ∨ p.1 = (locate (arcEnd c a)).1 := by
    have ⟨hl, hr, _⟩ := hp
    cases a <;>
      push_cast [arcBegin, arcEnd, offsetPoint, paperStartOffset, paperFinishOffset, locate]
        at hl hr ⊢ <;>
      simp only [locate] at hx <;> rcases hx with hm | hm | hm | hm <;>
      first | (exfalso; linarith) | (left; linarith) | (right; linarith)
  obtain he | he := hends
  · exact Or.inl (Prod.ext he (by rw [hp.2.2, he, arcY_begin]))
  · exact Or.inr (Prod.ext he (by rw [hp.2.2, he, arcY_end]))

private theorem arcGraph_exterior {c d : PackingPoint} {a : Arc} {p : Plane}
    (hc : PaperCenter c) (hd : PaperCenter d) (hp : arcGraph c a p) :
    4 ≤ distSq p (locate d) := by
  by_cases h : c = d
  · subst d
    exact (arcGraph_onCircle hp).ge
  · by_contra! hn
    exact
      (not_lt_of_ge
        (lattice_disks_intersection hc hd h (arcGraph_onCircle hp).le hn.le).2.2.2.ge) hn

/-- A trace never enters the interior of a lattice disk. The nonempty
    hypothesis accounts for the final vertex via its incident arc. -/
theorem traceGraph_exterior {v z : Vertex} {w : List Arc} {vs : List Vertex} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hw : w ≠ []) (hc : PaperCenter c)
    {p : Plane} (hp : traceGraph v.point w p) : 4 ≤ distSq p (locate c) := by
  induction ht with
  | nil => exact False.elim (hw rfl)
  | @cons a v u z w vs e tail ih =>
    rw [traceGraph_cons e hv] at hp
    rcases hp with hp | hp
    · exact arcGraph_exterior (edge_data e hv).1 hc hp
    · cases tail with
      | nil =>
        change p = locate u.point at hp
        rw [hp]
        exact arcGraph_exterior (edge_data e hv).1 hc (arcGraph_end e hv)
      | cons e' tail' =>
        exact ih (e.paperPort hv) (by simp) hp

private theorem arc_owner_height {v u : Vertex} {a : Arc}
    (e : ArcEdge v a u) (hc : PaperCenter (paperArcOwner v a)) :
    0 ≤ (paperArcOwner v a).2 ∧ (upperArc a = false → 2 ≤ (paperArcOwner v a).2) := by
  cases e <;>
    simp [PaperCenter, paperArcOwner, paperStartOffset, upperArc] at hc ⊢ <;> omega

theorem arcGraph_nonnegative {v u : Vertex} {a : Arc} {p : Plane}
    (e : ArcEdge v a u) (hv : PaperPort v) (hp : arcGraph (paperArcOwner v a) a p) :
    0 ≤ p.2 := by
  let c := paperArcOwner v a
  obtain ⟨hc₀, hc₂⟩ := arc_owner_height e (edge_data e hv).1
  obtain ⟨hlo, hhi⟩ := arc_range hp.1 hp.2.1
  have hsq := cap_sq c hlo hhi
  have hnon : 0 ≤ cap c p.1 := Real.sqrt_nonneg _
  have hlim : cap c p.1 ≤ 2 := by
    by_contra! hn
    have hp' : 0 < cap c p.1 + 2 := by linarith
    nlinarith only [hsq, sq_nonneg (p.1 - (locate c).1), mul_pos (sub_pos.2 hn) hp']
  have hscale : (1 : ℝ) ≤ Real.sqrt 3 := by
    by_contra! hn
    nlinarith only [sqrtThree_sq, mul_pos (sub_pos.2 hn) (show 0 < 1 + Real.sqrt 3 by positivity)]
  rw [hp.2.2]
  cases h : upperArc a
  · have hlow : (2 : ℝ) ≤ (c.2 : ℝ) := by exact_mod_cast hc₂ h
    have hcy : 2 ≤ (locate c).2 := by
      change 2 ≤ Real.sqrt 3 * (c.2 : ℝ)
      nlinarith only [hlow, hscale,
        mul_nonneg (sub_nonneg.2 hscale) (show 0 ≤ (c.2 : ℝ) by linarith)]
    change 0 ≤ arcY c a p.1
    simp only [arcY, h, Bool.false_eq_true, ite_false]
    linarith
  · have hcy : 0 ≤ (locate c).2 := mul_nonneg sqrtThree_pos.le (Int.cast_nonneg hc₀)
    change 0 ≤ arcY c a p.1
    simp only [arcY, h, ite_true]
    linarith

/-- Nonnegative endpoint heights in the translated - arc walk put the entire
    continuous graph in the quarter plane when the start abscissa is nonnegative. -/
theorem traceGraph_quarter_plane {v z : Vertex} {w : List Arc} {vs : List Vertex} {p : Plane}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hx : 0 ≤ v.x)
    (hp : traceGraph v.point w p) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  induction ht with
  | nil v =>
    change p = locate v.point at hp
    rw [hp, locate_vert]
    exact ⟨by change (0 : ℝ) ≤ (v.x : ℝ); exact_mod_cast hx, by positivity⟩
  | @cons a v u z w vs e tail ih =>
    rw [traceGraph_cons e hv] at hp
    rcases hp with hp | hp
    · have hl := hp.1
      rw [(edge_data e hv).2.1] at hl
      exact ⟨le_trans (show (0 : ℝ) ≤ (v.x : ℝ) by exact_mod_cast hx) hl,
        arcGraph_nonnegative e hv hp⟩
    · exact ih (e.paperPort hv) (hx.trans e.increases_x.le) hp

theorem traceGraph_nonowner_touch_vertex {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {p : Plane} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hc : PaperCenter c)
    (hn : c ∉ List.zipWith paperArcOwner vs w)
    (hp : traceGraph v.point w p) (hr : distSq p (locate c) = 4) :
    ∃ q ∈ vs ++ [z], p = locate q.point := by
  induction ht with
  | nil v => exact ⟨v, by simp, hp⟩
  | @cons a v u z w vs e tail ih =>
    change c ∉ paperArcOwner v a :: List.zipWith paperArcOwner vs w at hn
    rw [List.mem_cons, not_or] at hn
    rw [traceGraph_cons e hv] at hp
    rcases hp with hp | hp
    · obtain ⟨hown, hbegin, hend⟩ := edge_data e hv
      have h := arcGraph_nonowner_endpoint hown hc (Ne.symm hn.1) hp hr
      rw [hbegin, hend] at h
      rcases h with h | h
      · exact ⟨v, List.mem_cons_self, h⟩
      · exact ⟨u, List.mem_cons_of_mem _ (trace_first_vertex tail), h⟩
    · obtain ⟨q, hq, he⟩ := ih (e.paperPort hv) hn.2 hp
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

end D5.S3.Combinatorics.HexagonalCirclePacking
