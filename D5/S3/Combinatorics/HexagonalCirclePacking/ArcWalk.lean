/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk
   generality: I
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/ArcWalk
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Six oriented circle offsets define the translated packing walks and their tangency ports.
-/

import D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration

/-! Six oriented circle offsets define the translated packing walks and their tangency ports. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

inductive Arc where
  | u | f | d | barU | barF | barD
  deriving DecidableEq

inductive Port where
  | X | L | R

/-- Height is measured in units of the square root of three. -/
structure Vertex where
  x : Int
  height : Nat
  port : Port

/-- Directed endpoint incidence in the six - arc walk. -/
inductive ArcEdge : Vertex → Arc → Vertex → Prop where
  | u (x : Int) (h : Nat) : ArcEdge ⟨x, h, .X⟩ .u ⟨x + 1, h + 1, .L⟩
  | d (x : Int) (h : Nat) : ArcEdge ⟨x, h + 1, .R⟩ .d ⟨x + 1, h, .X⟩
  | f (x : Int) (h : Nat) : ArcEdge ⟨x, h, .L⟩ .f ⟨x + 2, h, .R⟩
  | barU (x : Int) (h : Nat) : ArcEdge ⟨x, h, .L⟩ .barU ⟨x + 1, h + 1, .X⟩
  | barD (x : Int) (h : Nat) : ArcEdge ⟨x, h + 1, .X⟩ .barD ⟨x + 1, h, .R⟩
  | barF (x : Int) (h : Nat) : ArcEdge ⟨x, h, .R⟩ .barF ⟨x + 2, h, .L⟩

/-- The trace lists every vertex except the final one. -/
inductive ArcTrace : Vertex → List Arc → List Vertex → Vertex → Prop where
  | nil (v : Vertex) : ArcTrace v [] [] v
  | cons {a : Arc} {v w z : Vertex} {word : List Arc} {vs : List Vertex} :
      ArcEdge v a w → ArcTrace w word vs z → ArcTrace v (a :: word) (v :: vs) z

theorem ArcTrace.append {v w z : Vertex} {u t : List Arc} {xs ys : List Vertex}
    (h : ArcTrace v u xs w) (k : ArcTrace w t ys z) :
    ArcTrace v (u ++ t) (xs ++ ys) z := by
  induction h with
  | nil => exact k
  | cons edge _ ih => exact .cons edge (ih k)

def origin : Vertex := ⟨0, 0, .X⟩

def ArcValid (w : List Arc) : Prop :=
  w ≠ [] ∧ ∃ y : Int, ∃ vs, ArcTrace origin w vs ⟨y, 0, .X⟩

def Arc.source : Arc → Port
  | .u | .barD => .X
  | .f | .barU => .L
  | .d | .barF => .R

def Arc.target : Arc → Port
  | .u | .barF => .L
  | .f | .barD => .R
  | .d | .barU => .X

private theorem ArcEdge.finish_unique {v z z' : Vertex} {a : Arc}
    (h : ArcEdge v a z) (h' : ArcEdge v a z') : z = z' := by
  cases h <;> cases h' <;> rfl

theorem ArcTrace.trace_unique {v z z' : Vertex} {w : List Arc} {vs vs' : List Vertex}
    (h : ArcTrace v w vs z) (h' : ArcTrace v w vs' z') : vs = vs' ∧ z = z' := by
  induction h generalizing vs' z' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons edge _ ih =>
    cases h' with
    | cons edge' tail' =>
      cases edge.finish_unique edge'
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

theorem ArcEdge.increases_x {v z : Vertex} {a : Arc} (h : ArcEdge v a z) : v.x < z.x := by
  cases h <;> dsimp <;> omega

theorem ArcTrace.x_le {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) : v.x ≤ z.x := by
  induction h with
  | nil => exact le_rfl
  | cons edge _ ih => exact (le_of_lt edge.increases_x).trans ih

theorem ArcTrace.x_lt {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) (ne : w ≠ []) : v.x < z.x := by
  cases h with
  | nil => exact False.elim (ne rfl)
  | cons edge tail => exact edge.increases_x.trans_le tail.x_le

abbrev PackingPoint := Int × Int

def Vertex.point (v : Vertex) : PackingPoint := (v.x, v.height)

/-- Height is in units of √3. The origin is the tangency between the
    centers (-2, 0) and (2, 0). -/
def PaperCenter (c : PackingPoint) : Prop :=
  c.2 % 2 = 0 ∧ (c.1 - c.2) % 4 = 2

theorem paperCenter_iff (c : PackingPoint) :
    PaperCenter c ↔ ∃ m k : Int, c = (2 + 4 * m + 2 * k, 2 * k) := by
  rcases c with ⟨x, h⟩
  simp only [PaperCenter, Prod.mk.injEq]
  constructor
  · rintro ⟨hh, hx⟩
    exact ⟨(x - h)/4, h/2, by omega, by omega⟩
  · rintro ⟨m, k, rfl, rfl⟩
    omega

/-- Endpoint offsets from the owning circle's center, in the order drawn
    in Baril–Ramírez, p. 2 (both versions). -/
def paperStartOffset : Arc → PackingPoint
  | .u => (-2, 0)
  | .f => (-1, 1)
  | .d => (1, 1)
  | .barU => (1, -1)
  | .barF => (-1, -1)
  | .barD => (-2, 0)

def paperFinishOffset : Arc → PackingPoint
  | .u => (-1, 1)
  | .f => (1, 1)
  | .d => (2, 0)
  | .barU => (2, 0)
  | .barF => (1, -1)
  | .barD => (-1, -1)

def offsetPoint (c a : PackingPoint) : PackingPoint := (c.1 + a.1, c.2 + a.2)

def PaperArcEndpoints (p : PackingPoint) (a : Arc) (q : PackingPoint) : Prop :=
  ∃ c, PaperCenter c ∧ p = offsetPoint c (paperStartOffset a) ∧
    q = offsetPoint c (paperFinishOffset a)

/-- The three congruence classes of tangencies. -/
def PaperPort (v : Vertex) : Prop :=
  match v.port with
  | .X => (v.height : Int) % 2 = 0 ∧ (v.x - v.height) % 4 = 0
  | .L => (v.height : Int) % 2 = 1 ∧ (v.x - v.height) % 4 = 0
  | .R => (v.height : Int) % 2 = 1 ∧ (v.x - v.height) % 4 = 2

theorem ArcEdge.paperPort {v w : Vertex} {a : Arc} (e : ArcEdge v a w) (hv : PaperPort v) :
    PaperPort w := by
  cases e <;> simp [PaperPort] at hv ⊢ <;> omega

private def paperDisplacement (a : Arc) : PackingPoint :=
  ((paperFinishOffset a).1 - (paperStartOffset a).1,
   (paperFinishOffset a).2 - (paperStartOffset a).2)

private theorem paperArcEndpoints_at_port {v : Vertex} {a : Arc} {q : PackingPoint}
    (hv : PaperPort v) :
    PaperArcEndpoints v.point a q ↔
      v.port = a.source ∧ q = offsetPoint v.point (paperDisplacement a) := by
  obtain ⟨x, h, p⟩ := v
  obtain ⟨y, k⟩ := q
  let center := (x - (paperStartOffset a).1, (h : Int) - (paperStartOffset a).2)
  cases a <;> cases p <;> constructor
  all_goals
    first
    | rintro ⟨⟨cx, ch⟩, hc, hs, ht⟩
      simp only [PaperCenter, PaperPort, Arc.source, Vertex.point, offsetPoint,
        paperStartOffset, paperFinishOffset, paperDisplacement, Prod.mk.injEq,
        reduceCtorEq, true_and, false_and] at *
      omega
    | rintro ⟨hp, ht⟩
      first
      | exact Port.noConfusion hp
      | refine ⟨center, ?_, ?_, ?_⟩ <;>
          simp only [center, PaperCenter, PaperPort, Arc.source, Vertex.point, offsetPoint,
            paperStartOffset, paperFinishOffset, paperDisplacement, Prod.mk.injEq] at * <;>
          omega

/-- The original edges are exactly the paper's endpoint offsets at reachable ports,
    provided the target endpoint is in the nonnegative half - plane. -/
theorem arcEdge_iff_paperArcEndpoints {v : Vertex} {a : Arc} {q : PackingPoint}
    (hv : PaperPort v) (hq : 0 ≤ q.2) :
    (∃ w, ArcEdge v a w ∧ w.point = q) ↔ PaperArcEndpoints v.point a q := by
  rw [paperArcEndpoints_at_port hv]
  constructor
  · rintro ⟨w, he, rfl⟩
    cases he <;>
      simp [Vertex.point, Arc.source, offsetPoint, paperDisplacement,
        paperStartOffset, paperFinishOffset]
  · rintro ⟨hp, rfl⟩
    obtain ⟨x, h, p⟩ := v
    cases a <;> simp only [Arc.source] at hp <;> subst p
    · exact ⟨_, .u x h, by simp [Vertex.point, offsetPoint, paperDisplacement,
        paperStartOffset, paperFinishOffset]⟩
    · exact ⟨_, .f x h, rfl⟩
    · cases h with
      | zero => norm_num [Vertex.point, offsetPoint, paperDisplacement,
          paperStartOffset, paperFinishOffset] at hq
      | succ h =>
        exact ⟨_, .d x h, by simp [Vertex.point, offsetPoint, paperDisplacement,
          paperStartOffset, paperFinishOffset]⟩
    · exact ⟨_, .barU x h, by simp [Vertex.point, offsetPoint, paperDisplacement,
        paperStartOffset, paperFinishOffset]⟩
    · exact ⟨_, .barF x h, rfl⟩
    · cases h with
      | zero => norm_num [Vertex.point, offsetPoint, paperDisplacement,
          paperStartOffset, paperFinishOffset] at hq
      | succ h =>
        exact ⟨_, .barD x h, by simp [Vertex.point, offsetPoint, paperDisplacement,
          paperStartOffset, paperFinishOffset]⟩

theorem ArcTrace.vertex_paperPort {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (h : ArcTrace v w vs z) (hv : PaperPort v) : ∀ q ∈ vs ++ [z], PaperPort q := by
  induction h with
  | nil v => simpa using hv
  | cons edge _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hv
    · exact ih (edge.paperPort hv) q hq


/-- Circle membership at an integer - coordinate point, using physical
    vertical scale √3 and radius 2. -/
def paperOnCircle (c v : PackingPoint) : Prop :=
  (c.1 - v.1) ^ 2 + 3 * (c.2 - v.2) ^ 2 = 4

private theorem paper_radius_offsets (a b : Int) (h : a ^ 2 + 3 * b ^ 2 = 4) :
    (a = -2 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨
    (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = -1) ∨
    (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
  have hal : -2 ≤ a := by
    by_contra! hn
    have hnon : 0 ≤ -a - 3 := by omega
    nlinarith [sq_nonneg b, mul_nonneg hnon hnon]
  have hah : a ≤ 2 := by
    by_contra! hn
    have hnon : 0 ≤ a - 3 := by omega
    nlinarith [sq_nonneg b, mul_nonneg hnon hnon]
  have hbl : -1 ≤ b := by
    by_contra! hn
    have hnon : 0 ≤ -b - 2 := by omega
    nlinarith [sq_nonneg a, mul_nonneg hnon hnon]
  have hbh : b ≤ 1 := by
    by_contra! hn
    have hnon : 0 ≤ b - 2 := by omega
    nlinarith [sq_nonneg a, mul_nonneg hnon hnon]
  interval_cases a <;> interval_cases b <;> (first | decide | norm_num at h)

/-- Both lattice circles at the tangency, including the circle that can
    touch only at that vertex. -/
def paperVertexCircles (v : Vertex) : Finset PackingPoint :=
  let h : Int := v.height
  match v.port with
  | .X => {(v.x - 2, h), (v.x + 2, h)}
  | .L => {(v.x + 1, h - 1), (v.x - 1, h + 1)}
  | .R => {(v.x - 1, h - 1), (v.x + 1, h + 1)}

theorem paperVertexCircles_exact {v : Vertex} {c : PackingPoint} (hv : PaperPort v) :
    c ∈ paperVertexCircles v ↔ PaperCenter c ∧ paperOnCircle c v.point := by
  obtain ⟨x, h, p⟩ := v
  obtain ⟨cx, ch⟩ := c
  constructor
  · intro hmem
    cases p <;>
      simp only [paperVertexCircles, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hmem <;>
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PaperPort] at hv <;>
      constructor
    all_goals
      first
      | simp only [PaperCenter]; omega
      | simp [paperOnCircle, Vertex.point]
  · rintro ⟨hc, hr⟩
    have he := paper_radius_offsets (cx - x) (ch - h) hr
    cases p <;>
      simp only [PaperPort, PaperCenter, paperVertexCircles, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] at * <;>
      omega

def paperArcOwner (v : Vertex) (a : Arc) : PackingPoint :=
  (v.x - (paperStartOffset a).1, (v.height : Int) - (paperStartOffset a).2)

/-- A walk using only the translated circle offsets and nonnegative endpoint
    heights, without port labels or grammar. -/
def PaperEndpointWalk : PackingPoint → List Arc → PackingPoint → Prop
  | v, [], z => v = z
  | v, a :: w, z => ∃ q, 0 ≤ q.2 ∧ PaperArcEndpoints v a q ∧ PaperEndpointWalk q w z

theorem paperEndpointWalk_iff_arcTrace {w : List Arc} {v : Vertex} {z : PackingPoint}
    (hv : PaperPort v) :
    PaperEndpointWalk v.point w z ↔ ∃ finish vs, ArcTrace v w vs finish ∧ finish.point = z := by
  induction w generalizing v with
  | nil =>
    constructor
    · intro he
      exact ⟨v, [], .nil _, he⟩
    · rintro ⟨finish, vs, ht, he⟩
      cases ht
      exact he
  | cons a w ih =>
    constructor
    · intro h
      obtain ⟨q, hq, he, ht⟩ := h
      obtain ⟨next, edge, rfl⟩ := (arcEdge_iff_paperArcEndpoints hv hq).2 he
      obtain ⟨finish, vs, hrest, hz⟩ := (ih (edge.paperPort hv)).1 ht
      exact ⟨finish, _, .cons edge hrest, hz⟩
    · rintro ⟨finish, vs, ht, hz⟩
      cases ht with
      | cons edge tail =>
        rename_i next vertices
        have hnext : 0 ≤ next.point.2 := Int.natCast_nonneg next.height
        exact ⟨_, hnext, (arcEdge_iff_paperArcEndpoints hv hnext).1 ⟨_, edge, rfl⟩,
          (ih (edge.paperPort hv)).2 ⟨_, _, tail, hz⟩⟩

theorem arcValid_iff_paperEndpointWalk (w : List Arc) :
    ArcValid w ↔ w ≠ [] ∧ ∃ x : Int, PaperEndpointWalk (0, 0) w (x, 0) := by
  have hO : PaperPort origin := by simp [PaperPort, origin]
  constructor
  · rintro ⟨hne, x, vs, ht⟩
    exact ⟨hne, x, (paperEndpointWalk_iff_arcTrace hO).2 ⟨_, vs, ht, rfl⟩⟩
  · rintro ⟨hne, x, h⟩
    obtain ⟨⟨y, k, p⟩, vs, ht, hz⟩ := (paperEndpointWalk_iff_arcTrace hO).1 h
    have he : y = x ∧ (k : Int) = 0 := Prod.mk.inj hz
    have hk : k = 0 := by omega
    obtain ⟨rfl, _⟩ := he
    subst k
    have hv := ht.vertex_paperPort hO _ (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
    cases p <;> simp [PaperPort] at hv
    exact ⟨hne, _, vs, ht⟩

theorem trace_first_vertex {v z : Vertex} {w : List Arc} {vs : List Vertex}
    (ht : ArcTrace v w vs z) : v ∈ vs ++ [z] := by
  cases ht <;> simp

theorem origin_paperPort : PaperPort origin := by simp [PaperPort, origin]

end D5.S3.Combinatorics.HexagonalCirclePacking
