/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The disks touching from below the arc graph are its distinct lower centres. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.ArcGraph
import D5.S3.Combinatorics.HexagonalCirclePacking.TraceGrade
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
The disks touching from below the real-plane arc graph are exactly its distinct lower centres.
-/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

/-- The entire closed disk fits in the horizontal strip of the path, and
    each of its vertical slices is weakly below the graph. The common
    boundary point is allowed anywhere on the closed graph. -/
def diskBelowTouching (s z : PackingPoint) (w : List Arc) (center : Plane) : Prop :=
  (s.1 : ℝ) ≤ center.1 - 2 ∧ center.1 + 2 ≤ (z.1 : ℝ) ∧
    (∀ p, traceGraph s w p → ∀ y, distSq (p.1, y) center ≤ 4 → y ≤ p.2) ∧
    ∃ p, traceGraph s w p ∧ distSq p center = 4

def belowTouching (s z : PackingPoint) (w : List Arc) (c : PackingPoint) : Prop :=
  PaperCenter c ∧ diskBelowTouching s z w (locate c)

private def aboveCenter (s : PackingPoint) (w : List Arc) (c : PackingPoint) : Prop :=
  ∀ p : Plane, traceGraph s w p →
    (locate c).1 - 2 ≤ p.1 → p.1 ≤ (locate c).1 + 2 → (locate c).2 ≤ p.2

private theorem aboveCenter_of_slices {s c : PackingPoint} {w : List Arc}
    (h : ∀ p, traceGraph s w p → ∀ y, distSq (p.1, y) (locate c) ≤ 4 → y ≤ p.2) :
    aboveCenter s w c := by
  intro p hp hl hr
  apply h p hp
  simp only [distSq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  nlinarith only [mul_nonneg (show 0 ≤ p.1 - (locate c).1 + 2 by linarith)
    (show 0 ≤ (locate c).1 + 2 - p.1 by linarith)]

private theorem disk_x_range {c : PackingPoint} {p : Plane}
    (h : distSq p (locate c) ≤ 4) :
    (locate c).1 - 2 ≤ p.1 ∧ p.1 ≤ (locate c).1 + 2 := by
  unfold distSq at h
  constructor
  · by_contra! hh
    nlinarith only [h, sq_nonneg (p.2 - (locate c).2),
      mul_pos (show 0 < (locate c).1 - 2 - p.1 by linarith)
        (show 0 < (locate c).1 + 2 - p.1 by linarith)]
  · by_contra! hh
    nlinarith only [h, sq_nonneg (p.2 - (locate c).2),
      mul_pos (show 0 < p.1 - ((locate c).1 - 2) by linarith)
        (show 0 < p.1 - ((locate c).1 + 2) by linarith)]

private theorem contact_x_open {c : PackingPoint} {p : Plane}
    (h : distSq p (locate c) = 4) (hy : (locate c).2 < p.2) :
    (locate c).1 - 2 < p.1 ∧ p.1 < (locate c).1 + 2 := by
  obtain ⟨hl, hr⟩ := disk_x_range h.le
  have hs : 0 < (p.2 - (locate c).2) ^ 2 := by positivity
  unfold distSq at h
  constructor
  · rcases hl.eq_or_lt with he | he
    · rw [← he] at h
      norm_num at h
      linarith
    · exact he
  · rcases hr.eq_or_lt with he | he
    · rw [he] at h
      ring_nf at h
      nlinarith
    · exact he

private theorem slice_below {c : PackingPoint} {p : Plane} {y : ℝ}
    (hout : 4 ≤ distSq p (locate c)) (hy : (locate c).2 ≤ p.2)
    (hin : distSq (p.1, y) (locate c) ≤ 4) : y ≤ p.2 := by
  by_contra! hh
  have h1 : 0 < y - p.2 := by linarith
  have h2 : 0 < y + p.2 - 2 * (locate c).2 := by linarith
  unfold distSq at hout hin
  nlinarith only [hout, hin, mul_pos h1 h2]

/-- A continuous graph avoiding the interior of a disk cannot change sides
    while its abscissa is strictly between the two horizontal extremes. -/
private theorem no_sign_change {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} {c : PackingPoint}
    (havoid : ∀ x ∈ Set.Icc a b, 4 ≤ distSq (x, f x) (locate c))
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hlo₀ : (locate c).1 - 2 < x₀) (hhi₀ : x₀ < (locate c).1 + 2)
    (hlo : (locate c).1 - 2 ≤ x) (hhi : x ≤ (locate c).1 + 2)
    (hpos : (locate c).2 < f x₀) : (locate c).2 ≤ f x := by
  by_contra! hneg
  have hroot : ∃ u ∈ Set.uIcc x x₀, f u = (locate c).2 := by
    apply intermediate_value_uIcc hf.continuousOn
    exact Set.mem_uIcc_of_le hneg.le hpos.le
  obtain ⟨u, hu, he⟩ := hroot
  have hune : u ≠ x := by rintro rfl; exact hneg.ne he
  have hub : u ∈ Set.Icc a b := by
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hx.1.trans h1, h2.trans hx₀.2⟩
    · exact ⟨hx₀.1.trans h1, h2.trans hx.2⟩
  have hab : (locate c).1 - 2 < u ∧ u < (locate c).1 + 2 := by
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hlo.trans_lt (lt_of_le_of_ne h1 hune.symm), h2.trans_lt hhi₀⟩
    · exact ⟨hlo₀.trans_le h1, (lt_of_le_of_ne h2 hune).trans_le hhi⟩
  have hout := havoid u hub
  change 4 ≤ (u - (locate c).1) ^ 2 + (f u - (locate c).2) ^ 2 at hout
  rw [he] at hout
  have h1 : 0 < u - (locate c).1 + 2 := by linarith [hab.1]
  have h2 : 0 < (locate c).1 + 2 - u := by linarith [hab.2]
  nlinarith only [hout, mul_pos h1 h2]

/-- A contact above the center of a lattice disk puts the disk below an
    axis - to - axis trace, provided the center itself is on or above the axis. -/
theorem belowTouching_of_higher_contact {v z : Vertex} {w : List Arc} {vs : List Vertex}
    {c : PackingPoint} {p : Plane}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hw : w ≠ [])
    (hstart : v.height = 0) (hfinish : z.height = 0) (hc : PaperCenter c)
    (hcy : 0 ≤ (locate c).2)
    (hp : traceGraph v.point w p) (hr : distSq p (locate c) = 4)
    (hy : (locate c).2 < p.2) : belowTouching v.point z.point w c := by
  obtain ⟨f, hf, hfv, hfz, hgraph⟩ := traceGraph_continuous ht hv
  have hf0 : f (v.x : ℝ) = 0 := by simpa [locate_vert, hstart] using hfv
  have hf1 : f (z.x : ℝ) = 0 := by simpa [locate_vert, hfinish] using hfz
  have hp' := (hgraph p).1 hp
  obtain ⟨hl, hh⟩ := contact_x_open hr hy
  have havoid : ∀ x ∈ Set.Icc (v.x : ℝ) (z.x : ℝ), 4 ≤ distSq (x, f x) (locate c) := by
    intro x hx
    exact traceGraph_exterior ht hv hw hc ((hgraph (x, f x)).2 ⟨hx.1, hx.2, rfl⟩)
  have hside (x : ℝ) (hx : x ∈ Set.Icc (v.x : ℝ) (z.x : ℝ))
      (hxl : (locate c).1 - 2 ≤ x) (hxh : x ≤ (locate c).1 + 2) : (locate c).2 ≤ f x :=
    no_sign_change hf havoid ⟨hp'.1, hp'.2.1⟩ hx hl hh hxl hxh (hp'.2.2 ▸ hy)
  have hstrict (x : ℝ) (hx : x ∈ Set.Icc (v.x : ℝ) (z.x : ℝ))
      (hxl : (locate c).1 - 2 < x) (hxh : x < (locate c).1 + 2) : (locate c).2 < f x := by
    refine (hside x hx hxl.le hxh.le).lt_of_ne ?_
    intro he
    have hd := havoid x hx
    change 4 ≤ (x - (locate c).1) ^ 2 + (f x - (locate c).2) ^ 2 at hd
    rw [← he] at hd
    nlinarith only [hd, mul_pos (show 0 < x - (locate c).1 + 2 by linarith)
      (show 0 < (locate c).1 + 2 - x by linarith)]
  have hvz : (v.x : ℝ) ≤ z.x := hp'.1.trans hp'.2.1
  refine ⟨hc, ?_, ?_, ?_, p, hp, hr⟩
  · change (v.x : ℝ) ≤ _
    by_contra! hn
    have hh' := hstrict v.x ⟨le_rfl, hvz⟩ hn (hp'.1.trans_lt hh)
    linarith only [hf0, hcy, hh']
  · change _ ≤ (z.x : ℝ)
    by_contra! hn
    have hh' := hstrict z.x ⟨hvz, le_rfl⟩ (hl.trans_le hp'.2.1) hn
    linarith only [hf1, hcy, hh']
  · intro q hq y hyq
    have hq' := (hgraph q).1 hq
    obtain ⟨hql, hqh⟩ := disk_x_range hyq
    apply slice_below (traceGraph_exterior ht hv hw hc hq) _ hyq
    rw [hq'.2.2]
    exact hside q.1 ⟨hq'.1, hq'.2.1⟩ hql hqh

private theorem lowerCenters_mem_iff {c : PackingPoint} {vs : List Vertex} :
    c ∈ lowerCenters vs ↔ ∃ q ∈ vs, c ∈ lowerCenters [q] := by
  induction vs with
  | nil => simp [lowerCenters]
  | cons v vs ih =>
    rw [show v :: vs = [v] ++ vs from rfl, lowerCenters_append, Finset.mem_union, ih]
    simp only [List.singleton_append, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨v, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, (rfl | hq), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

private theorem lowerCenters_tail {c : PackingPoint} {v : Vertex} {vs : List Vertex}
    (h : c ∈ lowerCenters vs) : c ∈ lowerCenters (v :: vs) := by
  rw [show v :: vs = [v] ++ vs from rfl, lowerCenters_append]
  exact Finset.mem_union.mpr (Or.inr h)

private def leftCenter (v : Vertex) : PackingPoint := (v.x - 2, v.height)
private def rightCenter (v : Vertex) : PackingPoint := (v.x + 2, v.height)

private theorem owner_at_start_X {v z : Vertex} {a : Arc} (e : ArcEdge v a z)
    (hx : v.port = .X) : paperArcOwner v a = rightCenter v := by
  cases e <;> simp_all [paperArcOwner, paperStartOffset, rightCenter, sub_neg_eq_add]

private theorem owner_at_end_X {v z : Vertex} {a : Arc} (e : ArcEdge v a z)
    (hx : z.port = .X) : paperArcOwner v a = leftCenter z := by
  cases e <;> simp_all [paperArcOwner, paperStartOffset, leftCenter]
  all_goals omega

private theorem owner_lower_vertex {v z : Vertex} {a : Arc} (e : ArcEdge v a z)
    (ha : upperArc a = true) :
    paperArcOwner v a ∈ lowerCenters [v] ∨ paperArcOwner v a ∈ lowerCenters [z] := by
  cases e <;> simp_all [paperArcOwner, paperStartOffset, lowerCenters, upperArc]
  all_goals omega

private theorem arc_owner_upper {v u : Vertex} {a : Arc} (e : ArcEdge v a u)
    (hv : PaperPort v) (hside : ∀ p : Plane, arcGraph (paperArcOwner v a) a p →
      (locate (paperArcOwner v a)).1 - 2 ≤ p.1 → p.1 ≤ (locate (paperArcOwner v a)).1 + 2 →
      (locate (paperArcOwner v a)).2 ≤ p.2) : upperArc a = true := by
  let c := paperArcOwner v a
  obtain ⟨_, hb, he⟩ := edge_data e hv
  let x : ℝ := ((v.x : ℝ) + (u.x : ℝ))/2
  have hlt : (v.x : ℝ) < u.x := by exact_mod_cast e.increases_x
  have hl : (arcBegin c a).1 < x := by
    rw [show arcBegin c a = v.point from hb]
    change (v.x : ℝ) < x
    dsimp [x]
    linarith
  have hr : x < (arcEnd c a).1 := by
    rw [show arcEnd c a = u.point from he]
    change x < (u.x : ℝ)
    dsimp [x]
    linarith
  obtain ⟨hxl, hxr⟩ := arc_strict_range hl hr
  have hs := hside (x, arcY c a x) ⟨hl.le, hr.le, rfl⟩ (by dsimp; linarith) (by dsimp; linarith)
  change (locate c).2 ≤ arcY c a x at hs
  by_contra! ha
  rw [arcY, ite_eq_right ha] at hs
  have hp := cap_pos c hxl hxr
  linarith

private theorem owner_mem_at_cons {v u z : Vertex} {a : Arc} {w : List Arc}
    {vs : List Vertex} (e : ArcEdge v a u) (tail : ArcTrace u w vs z) (hv : PaperPort v)
    (hside : aboveCenter v.point (a :: w) (paperArcOwner v a)) :
    paperArcOwner v a ∈ lowerCenters (v :: (vs ++ [z])) := by
  have ha := arc_owner_upper e hv (fun p hp => hside p ((traceGraph_cons e hv).2 (Or.inl hp)))
  apply lowerCenters_mem_iff.2
  rcases owner_lower_vertex e ha with h | h
  · exact ⟨v, List.mem_cons_self, h⟩
  · exact ⟨u, List.mem_cons_of_mem _ (trace_first_vertex tail), h⟩

private theorem vertex_below_cases {q : Vertex} {c : PackingPoint} (hv : PaperPort q)
    (hc : PaperCenter c) (hr : distSq (locate q.point) (locate c) = 4)
    (hside : (locate c).2 ≤ (locate q.point).2) :
    c ∈ lowerCenters [q] ∨
      (q.port = .X ∧ (c = leftCenter q ∨ c = rightCenter q)) := by
  have hmem := (paperVertexCircles_exact hv).2 ⟨hc, real_circle_iff.1 hr⟩
  obtain ⟨x, h, p⟩ := q
  cases p
  · right
    exact ⟨rfl, by simpa [paperVertexCircles, leftCenter, rightCenter] using hmem⟩
  · simp only [paperVertexCircles, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp [lowerCenters]
    · exfalso
      push_cast [locate, Vertex.point] at hside
      nlinarith only [hside, sqrtThree_pos]
  · simp only [paperVertexCircles, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp [lowerCenters]
    · exfalso
      push_cast [locate, Vertex.point] at hside
      nlinarith only [hside, sqrtThree_pos]

private theorem traceGraph_vertex_contact_cases {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {q : Vertex} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v)
    (hside : aboveCenter v.point w c) (hc : PaperCenter c)
    (hq : q ∈ vs ++ [z]) (hr : distSq (locate q.point) (locate c) = 4) :
    c ∈ lowerCenters (vs ++ [z]) ∨
      (q = v ∧ v.port = .X ∧ c = leftCenter v) ∨
      (q = z ∧ z.port = .X ∧ c = rightCenter z) := by
  induction ht with
  | nil v =>
    have he : q = v := by simpa using hq
    subst q
    obtain ⟨hl, hh⟩ := disk_x_range hr.le
    obtain h | ⟨hx, h | h⟩ := vertex_below_cases hv hc hr (hside _ rfl hl hh)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, hx, h⟩)
    · exact Or.inr (Or.inr ⟨rfl, hx, h⟩)
  | @cons a v u z w vs e tail ih =>
    have hsub : aboveCenter u.point w c :=
      fun p hp => hside p ((traceGraph_cons e hv).2 (Or.inr hp))
    rcases List.mem_cons.mp hq with he | hq
    · subst q
      obtain ⟨hl, hh⟩ := disk_x_range hr.le
      have hg := (traceGraph_cons (w := w) e hv).2 (Or.inl (arcGraph_begin e hv))
      obtain h | ⟨hx, h | h⟩ := vertex_below_cases hv hc hr (hside _ hg hl hh)
      · exact Or.inl (lowerCenters_mem_iff.2 ⟨v, List.mem_cons_self, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, hx, h⟩)
      · rw [← owner_at_start_X e hx] at h
        subst c
        exact Or.inl (owner_mem_at_cons e tail hv hside)
    · rcases ih (e.paperPort hv) hsub hq with h | ⟨_, hx, h⟩ | h
      · exact Or.inl (lowerCenters_tail h)
      · rw [← owner_at_end_X e hx] at h
        subst c
        exact Or.inl (owner_mem_at_cons e tail hv hside)
      · exact Or.inr (Or.inr h)

private theorem traceGraph_contact_cases {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {p : Plane} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hc : PaperCenter c)
    (hside : aboveCenter v.point w c)
    (hp : traceGraph v.point w p) (hr : distSq p (locate c) = 4) :
    c ∈ lowerCenters (vs ++ [z]) ∨
      ∃ q ∈ vs ++ [z], distSq (locate q.point) (locate c) = 4 := by
  induction ht with
  | nil v =>
    change p = locate v.point at hp
    exact Or.inr ⟨v, by simp, hp ▸ hr⟩
  | @cons a v u z w vs e tail ih =>
    rw [traceGraph_cons e hv] at hp
    rcases hp with hp | hp
    · by_cases he : paperArcOwner v a = c
      · subst c
        exact Or.inl (owner_mem_at_cons e tail hv hside)
      · obtain ⟨hown, hbegin, hend⟩ := edge_data e hv
        have h := arcGraph_nonowner_endpoint hown hc he hp hr
        rw [hbegin, hend] at h
        rcases h with rfl | rfl
        · exact Or.inr ⟨v, List.mem_cons_self, hr⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ (trace_first_vertex tail), hr⟩
    · have hsub : aboveCenter u.point w c :=
        fun q hq => hside q ((traceGraph_cons e hv).2 (Or.inr hq))
      rcases ih (e.paperPort hv) hsub hp with h | ⟨q, hq, hq'⟩
      · exact Or.inl (lowerCenters_tail h)
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

private theorem lower_vertex_geometry {q : Vertex} {c : PackingPoint} (hq : PaperPort q)
    (hm : c ∈ lowerCenters [q]) :
    PaperCenter c ∧ distSq (locate q.point) (locate c) = 4 ∧
      0 ≤ (locate c).2 ∧ (locate c).2 < (locate q.point).2 := by
  have hmem : c ∈ paperVertexCircles q := by
    cases q with
    | mk x h p => cases p <;> simp_all [lowerCenters, paperVertexCircles]
  obtain ⟨hc, hr⟩ := (paperVertexCircles_exact hq).1 hmem
  refine ⟨hc, real_circle_iff.2 hr, ?_, ?_⟩
  · have hc₂ : 0 ≤ c.2 := by
      cases q with
      | mk x h p =>
        cases p <;> simp_all [lowerCenters, PaperPort] <;> omega
    exact mul_nonneg sqrtThree_pos.le (by exact_mod_cast hc₂)
  · have hlt : c.2 < q.point.2 := by
      cases q with
      | mk x h p =>
        cases p <;> simp_all [lowerCenters, Vertex.point]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) sqrtThree_pos

private theorem contact_mem_lowerCenters {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hc : PaperCenter c)
    (hl : (v.x : ℝ) < (locate c).1 + 2) (hr : (locate c).1 - 2 < (z.x : ℝ))
    (hs : aboveCenter v.point w c)
    (hcontact : ∃ p, traceGraph v.point w p ∧ distSq p (locate c) = 4) :
    c ∈ lowerCenters (vs ++ [z]) := by
  obtain ⟨p, hp, hpr⟩ := hcontact
  rcases traceGraph_contact_cases ht hv hc hs hp hpr with hmem | ⟨q, hq, hqr⟩
  · exact hmem
  · rcases traceGraph_vertex_contact_cases ht hv hs hc hq hqr with hmem | ⟨_, _, hx⟩ | ⟨_, _, hx⟩
    · exact hmem
    · rw [hx] at hl
      push_cast [locate, leftCenter] at hl
      linarith
    · rw [hx] at hr
      push_cast [locate, rightCenter] at hr
      linarith

/-- The integer IDs of the radius - two disks below a nonempty axis - to - axis
    arc graph are exactly the deduplicated lower centers of its trace. -/
theorem belowTouching_iff_mem_lowerCenters {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hw : w ≠ [])
    (hstart : v.height = 0) (hfinish : z.height = 0) :
    belowTouching v.point z.point w c ↔ c ∈ lowerCenters (vs ++ [z]) := by
  constructor
  · rintro ⟨hc, hl, hr, hs, hcontact⟩
    change (v.x : ℝ) ≤ _ at hl
    change _ ≤ (z.x : ℝ) at hr
    exact contact_mem_lowerCenters ht hv hc (by linarith) (by linarith)
      (aboveCenter_of_slices hs) hcontact
  · intro h
    obtain ⟨q, hq, hm⟩ := lowerCenters_mem_iff.1 h
    obtain ⟨hc, hr, hcy, hy⟩ := lower_vertex_geometry (ht.vertex_paperPort hv q hq) hm
    exact belowTouching_of_higher_contact ht hv hw hstart hfinish hc hcy
      (traceGraph_vertex ht hv hq) hr hy

/-- For the paper's paths, positive horizontal overlap suffices in the
    definition of a disk below the graph. Its entire projection then fits.
    This excludes pure endpoint contacts with disks outside the path. -/
theorem belowTouching_iff_overlap {v z : Vertex} {w : List Arc}
    {vs : List Vertex} {c : PackingPoint}
    (ht : ArcTrace v w vs z) (hv : PaperPort v) (hw : w ≠ [])
    (hstart : v.height = 0) (hfinish : z.height = 0) :
    belowTouching v.point z.point w c ↔
      PaperCenter c ∧ (v.x : ℝ) < (locate c).1 + 2 ∧ (locate c).1 - 2 < (z.x : ℝ) ∧
        (∀ p, traceGraph v.point w p → ∀ y, distSq (p.1, y) (locate c) ≤ 4 → y ≤ p.2) ∧
        ∃ p, traceGraph v.point w p ∧ distSq p (locate c) = 4 := by
  constructor
  · rintro ⟨hc, hl, hr, hs, hcontact⟩
    change (v.x : ℝ) ≤ _ at hl
    change _ ≤ (z.x : ℝ) at hr
    exact ⟨hc, by linarith, by linarith, hs, hcontact⟩
  · rintro ⟨hc, hl, hr, hs, hcontact⟩
    exact (belowTouching_iff_mem_lowerCenters ht hv hw hstart hfinish).2
      (contact_mem_lowerCenters ht hv hc hl hr (aboveCenter_of_slices hs) hcontact)

/-- The real - plane bridge for the paper's origin and horizontal - axis finish. -/
theorem paper_geometric_contacts {x : Int} {w : List Arc} {vs : List Vertex}
    (hw : w ≠ []) (ht : ArcTrace origin w vs ⟨x, 0, .X⟩) :
    {c | belowTouching (0, 0) (x, 0) w c} =
      (↑(lowerCenters (vs ++ [⟨x, 0, .X⟩])) : Set PackingPoint) := by
  ext c
  exact belowTouching_iff_mem_lowerCenters ht origin_paperPort hw rfl rfl

/-- Real centers of the radius - two lattice disks below the arc graph
    that touch it at at least one point. -/
def geometricContacts (x : Int) (w : List Arc) : Set Plane :=
  {center | (∃ m k : Int, center = locate (2 + 4 * m + 2 * k, 2 * k)) ∧
    diskBelowTouching (0, 0) (x, 0) w center}

theorem geometricContacts_eq_image {x : Int} {w : List Arc} {vs : List Vertex}
    (hw : w ≠ []) (ht : ArcTrace origin w vs ⟨x, 0, .X⟩) :
    geometricContacts x w =
      locate '' (↑(lowerCenters (vs ++ [⟨x, 0, .X⟩])) : Set PackingPoint) := by
  rw [← paper_geometric_contacts hw ht]
  ext p
  constructor
  · rintro ⟨⟨m, k, rfl⟩, h⟩
    have hc : PaperCenter (2 + 4 * m + 2 * k, 2 * k) := (paperCenter_iff _).2 ⟨m, k, rfl⟩
    exact ⟨_, ⟨hc, h⟩, rfl⟩
  · rintro ⟨c, hm, rfl⟩
    obtain ⟨hc, h⟩ := hm
    obtain ⟨m, k, rfl⟩ := (paperCenter_iff _).1 hc
    exact ⟨⟨m, k, rfl⟩, h⟩

theorem locate_injective : Function.Injective locate := by
  intro p q h
  apply Prod.ext
  · have hx : (p.1 : ℝ) = q.1 := congrArg Prod.fst h
    exact_mod_cast hx
  · have hy : Real.sqrt 3 * (p.2 : ℝ) = Real.sqrt 3 * (q.2 : ℝ) := congrArg Prod.snd h
    have eq := mul_left_cancel₀ sqrtThree_pos.ne' hy
    exact_mod_cast eq

theorem geometricContacts_ncard {x : Int} {w : List Arc} {vs : List Vertex}
    (hw : w ≠ []) (ht : ArcTrace origin w vs ⟨x, 0, .X⟩) :
    (geometricContacts x w).ncard = traceKiss vs ⟨x, 0, .X⟩ := by
  rw [geometricContacts_eq_image hw ht, Set.ncard_image_of_injective _ locate_injective,
    Set.ncard_coe_finset, traceKiss]

end D5.S3.Combinatorics.HexagonalCirclePacking
