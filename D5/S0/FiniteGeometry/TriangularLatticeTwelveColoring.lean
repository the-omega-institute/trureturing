/- GID: D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring
   generality: I
   mirror-B: D5/B/S0/FiniteGeometry/TriangularLatticeTwelveColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result; instance=D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.certificate
   digest: Four colors are necessary and sufficient for the twelve-row triangular patch. -/

import D5.S0.FiniteGeometry.TriangularLatticeThreeColoring

/-! # Proper colorings of the twelve-row triangular lattice

The twelve-row case of Brouwer, Joe, Noble and Noble, arXiv:2405.12321v1,
Question 1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring

/-- The twelve-row triangular patch in lattice coordinates. -/
abbrev Point := {p : ℕ × ℕ // p.1 + p.2 ≤ 11}

/-- The triangular lattice embedded with unit spacing in the Euclidean plane. -/
noncomputable def embed (p : Point) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.val.1 : ℝ) + (p.val.2 : ℝ) / 2,
    Real.sqrt 3 * (p.val.2 : ℝ) / 2]

/-- Every equilateral triple of distinct points uses at least two colors. -/
def Proper {k : ℕ} (color : Point → Fin k) : Prop :=
  ∀ p q r : Point, p ≠ q → p ≠ r → q ≠ r →
    dist (embed p) (embed q) = dist (embed p) (embed r) →
    dist (embed p) (embed q) = dist (embed q) (embed r) →
    ¬ (color p = color q ∧ color p = color r)

private def normSq (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2

private def squaredLength (p q : ℕ × ℕ) : ℤ :=
  normSq ((q.1 : ℤ) - p.1) ((q.2 : ℤ) - p.2)

private theorem dist_sq (p q : Point) :
    dist (embed p) (embed q) ^ 2 = (squaredLength p.val q.val : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [embed, Real.dist_eq, sq_abs, squaredLength, normSq]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (((p.val.2 : ℝ) - (q.val.2 : ℝ)) / 2) ^ 2 * hs

private theorem dist_eq_iff (p q r s : Point) :
    dist (embed p) (embed q) = dist (embed r) (embed s) ↔
      squaredLength p.val q.val = squaredLength r.val s.val := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq, Int.cast_inj]

-- Equal side lengths determine the third displacement up to the two rotations.
private theorem equilateral_displacement (x y u v : ℤ)
    (h₁ : normSq x y = normSq u v) (h₂ : normSq x y = normSq (u - x) (v - y)) :
    (u = x + y ∧ v = -x) ∨ (u = -y ∧ v = x + y) := by
  set length := normSq x y with hlength
  set dot := (2 * x + y) * u + (x + 2 * y) * v with hdot
  set det := x * v - y * u with hdet
  have hdot_eq : dot = length := by
    rw [hdot, hlength]
    unfold normSq at *
    linear_combination h₂ - h₁
  have hgram : dot ^ 2 + 3 * det ^ 2 = 4 * length * normSq u v := by
    rw [hdot, hdet, hlength]
    unfold normSq
    ring
  have hsign : det = -length ∨ det = length := by
    rw [hdot_eq, ← h₁] at hgram
    have hzero : (det + length) * (det - length) = 0 := by
      nlinarith only [hgram]
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  by_cases hzero : length = 0
  · have zeros (a b : ℤ) (h : normSq a b = 0) : a = 0 ∧ b = 0 := by
      unfold normSq at h
      constructor
      · by_contra hne
        nlinarith only [h, sq_nonneg (a + b), sq_nonneg b, sq_pos_of_ne_zero hne]
      · by_contra hne
        nlinarith only [h, sq_nonneg (a + b), sq_nonneg a, sq_pos_of_ne_zero hne]
    obtain ⟨hx, hy⟩ := zeros x y hzero
    obtain ⟨hu, hv⟩ := zeros u v (h₁.symm.trans hzero)
    exact Or.inl (by simp [hx, hy, hu, hv])
  have htwo : 2 * length ≠ 0 := mul_ne_zero (by decide) hzero
  have hu : 2 * length * u = x * dot - (x + 2 * y) * det := by
    rw [hlength, hdot, hdet]
    unfold normSq
    ring
  have hv : 2 * length * v = y * dot + (2 * x + y) * det := by
    rw [hlength, hdot, hdet]
    unfold normSq
    ring
  rcases hsign with h | h
  · rw [hdot_eq, h] at hu hv
    left
    constructor
    · apply mul_left_cancel₀ htwo
      linear_combination hu
    · apply mul_left_cancel₀ htwo
      linear_combination hv
  · rw [hdot_eq, h] at hu hv
    right
    constructor
    · apply mul_left_cancel₀ htwo
      linear_combination hu
    · apply mul_left_cancel₀ htwo
      linear_combination hv

private def coordinates : List (ℕ × ℕ) :=
  (List.range 12).flatMap fun i => (List.range (12 - i)).map fun j => (i, j)

private theorem coordinates_length : coordinates.length = 78 := by decide

private theorem mem_coordinates {p : ℕ × ℕ} : p ∈ coordinates ↔ p.1 + p.2 ≤ 11 := by
  rcases p with ⟨i, j⟩
  simp only [coordinates, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, rfl⟩
    omega
  · intro h
    exact ⟨i, by omega, j, by omega, rfl, rfl⟩

private abbrev Vertex := Fin 78

private def point (a : Vertex) : Point :=
  let h : a.val < coordinates.length := coordinates_length.symm ▸ a.isLt
  ⟨coordinates[a.val], mem_coordinates.mp (List.getElem_mem h)⟩

private theorem point_surjective : Function.Surjective point := by
  intro p
  obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp (mem_coordinates.mpr p.property)
  refine ⟨⟨i, coordinates_length ▸ hi⟩, Subtype.ext ?_⟩
  exact hp

-- Row i starts at index i * (25 - i) / 2.
private def index (i j : ℕ) : ℕ := i * (25 - i) / 2 + j

private def vertexAt (i j : ℤ) : Option Vertex :=
  if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ 11 then
    let n := index i.toNat j.toNat
    if h : n < 78 then some ⟨n, h⟩ else none
  else none

set_option maxRecDepth 10000 in
private theorem vertexAt_point :
    ∀ a : Vertex, vertexAt (point a).val.1 (point a).val.2 = some a := by decide

private abbrev Triangle := Vertex × Vertex × Vertex

private def isTriangle (t : Triangle) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    squaredLength (point t.1).val (point t.2.1).val =
      squaredLength (point t.1).val (point t.2.2).val ∧
    squaredLength (point t.1).val (point t.2.1).val =
      squaredLength (point t.2.1).val (point t.2.2).val

private instance (t : Triangle) : Decidable (isTriangle t) := by
  unfold isTriangle
  infer_instance

private def trianglesFrom (a b : Vertex) : List Triangle :=
  if a < b then
    let i : ℤ := (point a).val.1
    let j : ℤ := (point a).val.2
    let x : ℤ := ((point b).val.1 : ℤ) - i
    let y : ℤ := ((point b).val.2 : ℤ) - j
    ([vertexAt (i + x + y) (j - x), vertexAt (i - y) (j + x + y)].filterMap id
      |>.map fun c => (a, b, c)).filter fun t => decide (isTriangle t)
  else []

private def triangles : List Triangle :=
  (List.finRange 78).flatMap fun a =>
    (List.finRange 78).flatMap (trianglesFrom a)

private theorem mem_triangles (a b c : Vertex) :
    (a, b, c) ∈ triangles ↔
      a < b ∧ b < c ∧
        dist (embed (point a)) (embed (point b)) = dist (embed (point a)) (embed (point c)) ∧
        dist (embed (point a)) (embed (point b)) = dist (embed (point b)) (embed (point c)) := by
  simp only [dist_eq_iff]
  change (a, b, c) ∈ triangles ↔ isTriangle (a, b, c)
  constructor
  · intro ht
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp ht
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
    unfold trianglesFrom at hy
    split at hy
    · exact of_decide_eq_true (List.mem_filter.mp hy).2
    · simp at hy
  · intro ht
    have hab : a < b := ht.1
    have h₁ := ht.2.2.1
    have h₂ := ht.2.2.2
    let i : ℤ := (point a).val.1
    let j : ℤ := (point a).val.2
    let x : ℤ := (point b).val.1 - i
    let y : ℤ := (point b).val.2 - j
    let u : ℤ := (point c).val.1 - i
    let v : ℤ := (point c).val.2 - j
    change normSq x y = normSq u v at h₁
    have hdx : u - x = ((point c).val.1 : ℤ) - (point b).val.1 := by
      dsimp [u, x]
      ring
    have hdy : v - y = ((point c).val.2 : ℤ) - (point b).val.2 := by
      dsimp [v, y]
      ring
    have hside : normSq x y = normSq (u - x) (v - y) := by
      rw [hdx, hdy]
      exact h₂
    have hrotation := equilateral_displacement x y u v h₁ hside
    apply List.mem_flatMap.mpr ⟨a, List.mem_finRange _, ?_⟩
    apply List.mem_flatMap.mpr ⟨b, List.mem_finRange _, ?_⟩
    rw [trianglesFrom, ite_eq_left hab]
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨c, List.mem_filterMap.mpr ?_, rfl⟩, decide_eq_true ht⟩
    have hc := vertexAt_point c
    change ∃ w ∈ [vertexAt (i + x + y) (j - x), vertexAt (i - y) (j + x + y)],
      id w = some c
    rcases hrotation with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hi : i + x + y = (point c).val.1 := by dsimp [u] at hu; omega
      have hj : j - x = (point c).val.2 := by dsimp [v] at hv; omega
      refine ⟨vertexAt (i + x + y) (j - x), by simp, ?_⟩
      change vertexAt (i + x + y) (j - x) = some c
      rwa [hi, hj]
    · have hi : i - y = (point c).val.1 := by dsimp [u] at hu; omega
      have hj : j + x + y = (point c).val.2 := by dsimp [v] at hv; omega
      refine ⟨vertexAt (i - y) (j + x + y), by simp, ?_⟩
      change vertexAt (i - y) (j + x + y) = some c
      rwa [hi, hj]

-- Colors in increasing i, then increasing j within each row.
private def colors : Array (Fin 4) := #[
  1, 2, 2, 0, 3, 1, 2, 3, 0, 1, 2, 0,
  2, 0, 0, 1, 1, 3, 1, 0, 3, 0, 1,
  0, 1, 2, 2, 3, 2, 2, 3, 0, 1,
  0, 2, 3, 3, 2, 1, 2, 2, 3,
  2, 3, 0, 0, 1, 0, 0, 0,
  0, 0, 1, 1, 0, 2, 3,
  3, 1, 3, 2, 0, 1,
  3, 1, 3, 2, 0,
  2, 1, 3, 2,
  2, 3, 1,
  2, 3,
  0]

/-- An explicit four-coloring, indexed by rows of constant first coordinate. -/
def coloring (p : Point) : Fin 4 := colors[index p.val.1 p.val.2]?.getD 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
-- Reduce the finite enumeration and all color comparisons in the kernel.
private theorem certificate :
    triangles.all (fun (a, b, c) =>
      decide (¬ (coloring (point a) = coloring (point b) ∧
        coloring (point a) = coloring (point c)))) = true := by decide

private theorem coloring_proper : Proper coloring := by
  intro p q r hpq hpr hqr hd₁ hd₂ ⟨hc₁, hc₂⟩
  obtain ⟨a, rfl⟩ := point_surjective p
  obtain ⟨b, rfl⟩ := point_surjective q
  obtain ⟨c, rfl⟩ := point_surjective r
  have hab : a ≠ b := fun h => hpq (congrArg point h)
  have hac : a ≠ c := fun h => hpr (congrArg point h)
  have hbc : b ≠ c := fun h => hqr (congrArg point h)
  have check (i j k : Vertex) (h : (i, j, k) ∈ triangles) :
      ¬ (coloring (point i) = coloring (point j) ∧
        coloring (point i) = coloring (point k)) :=
    of_decide_eq_true (List.all_eq_true.mp certificate (i, j, k) h)
  -- Reorder the distinct vertices before using the certificate.
  rcases lt_or_gt_of_ne hab with ab | ba <;>
    rcases lt_or_gt_of_ne hac with ac | ca <;>
      rcases lt_or_gt_of_ne hbc with bc | cb
  · exact check a b c ((mem_triangles a b c).mpr ⟨ab, bc, hd₁, hd₂⟩) ⟨hc₁, hc₂⟩
  · have d : dist (embed (point c)) (embed (point b)) =
        dist (embed (point b)) (embed (point c)) := dist_comm _ _
    exact check a c b ((mem_triangles a c b).mpr
      ⟨ac, cb, hd₁.symm, hd₁.symm.trans (hd₂.trans d.symm)⟩) ⟨hc₂, hc₁⟩
  · exact (not_lt_of_gt ca (ab.trans bc)).elim
  · have dca := dist_comm (embed (point c)) (embed (point a))
    have dcb := dist_comm (embed (point c)) (embed (point b))
    exact check c a b ((mem_triangles c a b).mpr
      ⟨ca, ab, dca.trans (hd₁.symm.trans (hd₂.trans dcb.symm)), dca.trans hd₁.symm⟩)
        ⟨hc₂.symm, hc₂.symm.trans hc₁⟩
  · exact check b a c ((mem_triangles b a c).mpr
      ⟨ba, ac, (dist_comm _ _).trans hd₂, (dist_comm _ _).trans hd₁⟩)
        ⟨hc₁.symm, hc₁.symm.trans hc₂⟩
  · exact (not_lt_of_gt cb (ba.trans ac)).elim
  · exact check b c a ((mem_triangles b c a).mpr
      ⟨bc, ca, hd₂.symm.trans (dist_comm _ _), hd₂.symm.trans (hd₁.trans (dist_comm _ _))⟩)
        ⟨hc₁.symm.trans hc₂, hc₁.symm⟩
  · exact check c b a ((mem_triangles c b a).mpr
      ⟨cb, ba, (dist_comm _ _).trans (hd₂.symm.trans (hd₁.trans (dist_comm _ _))),
        (dist_comm _ _).trans (hd₂.symm.trans (dist_comm _ _))⟩)
        ⟨hc₂.symm.trans hc₁, hc₂.symm⟩

private def includeNine (p : TriangularLatticeThreeColoring.Point) : Point :=
  ⟨p.val, p.property.trans (by decide)⟩

private theorem lower_bound (k : ℕ) (color : Point → Fin k) (proper : Proper color) :
    4 ≤ k := by
  by_contra! hk
  let restricted (p : TriangularLatticeThreeColoring.Point) : Fin 3 :=
    Fin.castLE (by omega : k ≤ 3) (color (includeNine p))
  obtain ⟨p, q, r, hpq, hpr, hqr, hc₁, hc₂, hd₁, hd₂⟩ :=
    TriangularLatticeThreeColoring.result restricted
  have injective : Function.Injective includeNine :=
    fun _ _ h => Subtype.ext (congrArg (fun p : Point => p.val) h)
  apply proper (includeNine p) (includeNine q) (includeNine r)
    (fun h => hpq (injective h)) (fun h => hpr (injective h)) (fun h => hqr (injective h)) hd₁ hd₂
  exact ⟨Fin.ext (congrArg (fun n : Fin 3 => n.val) hc₁),
    Fin.ext (congrArg (fun n : Fin 3 => n.val) hc₂)⟩

/-- Four is the least number of colors admitting a proper coloring of the
twelve-row triangular patch. -/
theorem result : IsLeast {k : ℕ | ∃ color : Point → Fin k, Proper color} 4 := by
  refine ⟨⟨coloring, coloring_proper⟩, ?_⟩
  rintro k ⟨color, proper⟩
  exact lower_bound k color proper

#print axioms result

end D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring
