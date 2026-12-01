/- GID: D5/S0/FiniteGeometry/TriangularLatticeThreeColoring
   generality: I
   mirror-B: D5/B/S0/FiniteGeometry/TriangularLatticeThreeColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result; instance=D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.refutation
   digest: A monochromatic equilateral triangle in every three-coloring of the nine-row patch. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import D5.S0.Certificates.LRATUnsatisfiable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three-colorings of the nine-row triangular lattice

Brouwer, Joe, Noble and Noble, [arXiv:2405.12321v1], Question 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.TriangularLatticeThreeColoring

/-- The nine-row triangular patch in lattice coordinates. -/
abbrev Point := {p : ℕ × ℕ // p.1 + p.2 ≤ 8}

/-- The unit triangular lattice embedded in the Euclidean plane. -/
noncomputable def embed (p : Point) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.val.1 : ℝ) + (p.val.2 : ℝ) / 2,
    Real.sqrt 3 * (p.val.2 : ℝ) / 2]

private def squaredLength (p q : ℕ × ℕ) : ℤ :=
  let x := (p.1 : ℤ) - q.1
  let y := (p.2 : ℤ) - q.2
  x ^ 2 + x * y + y ^ 2

private theorem dist_sq (p q : Point) :
    dist (embed p) (embed q) ^ 2 = (squaredLength p.val q.val : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [embed, Real.dist_eq, sq_abs, squaredLength]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination
    (((p.val.2 : ℝ) - (q.val.2 : ℝ)) / 2) ^ 2 * hs

private theorem dist_eq_iff (p q r s : Point) :
    dist (embed p) (embed q) = dist (embed r) (embed s) ↔
      squaredLength p.val q.val = squaredLength r.val s.val := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq, Int.cast_inj]

private def coordinates : List (ℕ × ℕ) :=
  (List.range 9).flatMap fun i => (List.range (9 - i)).map fun j => (i, j)

private theorem coordinates_length : coordinates.length = 45 := by decide

private theorem mem_coordinates {p : ℕ × ℕ} : p ∈ coordinates ↔ p.1 + p.2 ≤ 8 := by
  rcases p with ⟨i, j⟩
  simp only [coordinates, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, rfl⟩
    omega
  · intro h
    exact ⟨i, by omega, j, by omega, rfl, rfl⟩

private abbrev Vertex := Fin 45

private def point (v : Vertex) : Point :=
  let h : v.val < coordinates.length := coordinates_length.symm ▸ v.isLt
  ⟨coordinates[v.val], mem_coordinates.mp (List.getElem_mem h)⟩

private theorem point_injective : Function.Injective point := by
  have hn : coordinates.Nodup := by decide
  intro a b h
  apply Fin.ext
  exact hn.getElem_inj.mp (congrArg Subtype.val h)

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

-- Row i starts at index i * (19 - i) / 2 in the coordinate enumeration.
private def vertexAt (i j : ℤ) : Option Vertex :=
  if 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ 8 then
    let index := i.toNat * (19 - i.toNat) / 2 + j.toNat
    if h : index < 45 then some ⟨index, h⟩ else none
  else none

-- The two 60° rotations of a displacement (x, y) in lattice coordinates
-- are (x + y, -x) and (-y, x + y).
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
  (List.finRange 45).flatMap fun a =>
    (List.finRange 45).flatMap (trianglesFrom a)

private theorem mem_triangles (a b c : Vertex) (ht : (a, b, c) ∈ triangles) :
    a < b ∧ b < c ∧
      dist (embed (point a)) (embed (point b)) = dist (embed (point a)) (embed (point c)) ∧
      dist (embed (point a)) (embed (point b)) = dist (embed (point b)) (embed (point c)) := by
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp ht
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
  unfold trianglesFrom at hy
  split at hy
  · have h := of_decide_eq_true (List.mem_filter.mp hy).2
    simpa only [isTriangle, dist_eq_iff] using h
  · simp at hy

private def satIndex (v : Vertex) (color : Fin 3) : Nat := 3 * v.val + color.val

private def someColor (v : Vertex) : Sat.Clause :=
  [.pos (satIndex v 0), .pos (satIndex v 1), .pos (satIndex v 2)]

private def triangleClause (t : Triangle) (c : Fin 3) : Sat.Clause :=
  [.neg (satIndex t.1 c), .neg (satIndex t.2.1 c), .neg (satIndex t.2.2 c)]

-- In row order these vertices have coordinates (3, 2) and (4, 2).
private def firstPivot : Vertex := 26
private def secondPivot : Vertex := 32

private def symmetryClauses : Sat.Fmla :=
  [[.pos (satIndex firstPivot 0)], [.neg (satIndex secondPivot 2)]]

private def coloringClauses : Sat.Fmla :=
  (List.finRange 45).map someColor ++
    triangles.flatMap (fun t => (List.finRange 3).map (triangleClause t))

private def formula : Sat.Fmla := coloringClauses ++ symmetryClauses

private def dimacs : String :=
  let literalCode : Sat.Literal → String
    | .pos n => toString (n + 1)
    | .neg n => "-" ++ toString (n + 1)
  s!"p cnf 135 {formula.length}\n" ++
    String.join (formula.map fun clause =>
      String.intercalate " " (clause.map literalCode) ++ " 0\n")

open Lean in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
-- CaDiCaL proposes an LRAT trace. Mathlib constructs a kernel-checked proof
-- whose CNF must be definitionally equal to the geometric clauses above.
private theorem refutation : formula.proof [] := by
  run_tac
    let cnf := dimacs
    let lrat ← (show IO String from IO.FS.withTempDir fun dir => do
      let input := dir / "formula.cnf"
      let output := dir / "formula.lrat"
      IO.FS.writeFile input cnf
      let cadical := ((← IO.appDir) / "cadical").withExtension System.FilePath.exeExtension
      let result ← IO.Process.output {
        cmd := cadical.toString
        args := #["--lrat", "--no-binary", input.toString, output.toString]
      }
      unless result.exitCode == 20 do
        throw <| IO.userError s!"CaDiCaL failed with exit code {result.exitCode}: {result.stderr}"
      IO.FS.readFile output)
    let (_, _, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat `triangleColoring
    Lean.Elab.Tactic.closeMainGoal `run_tac proof

private def valuation (color : Point → Fin 3) : Sat.Valuation :=
  fun n => ∃ v : Vertex, n = satIndex v (color (point v))

private theorem satIndex_injective {v w : Vertex} {c d : Fin 3}
    (h : satIndex v c = satIndex w d) : v = w ∧ c = d := by
  unfold satIndex at h
  have hv := v.isLt
  have hw := w.isLt
  have hc := c.isLt
  have hd := d.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem valuation_satIndex (color : Point → Fin 3) (v : Vertex) (c : Fin 3) :
    valuation color (satIndex v c) ↔ c = color (point v) := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨rfl, hc⟩ := satIndex_injective h
    exact hc
  · rintro rfl
    exact ⟨v, rfl⟩

-- Relabel so the first pivot uses color 0 and the second uses 0 or 1.
private theorem normalizeColors (a b : Fin 3) :
    ∃ rename : Equiv.Perm (Fin 3), rename a = 0 ∧ rename b ≠ 2 := by
  let first := Equiv.swap a 0
  have hfirst : first a = 0 := Equiv.swap_apply_left a 0
  by_cases hsecond : first b = 2
  · refine ⟨first.trans (Equiv.swap 2 1), ?_, ?_⟩
    · change Equiv.swap (2 : Fin 3) 1 (first a) = 0
      rw [hfirst]
      decide
    · change Equiv.swap (2 : Fin 3) 1 (first b) ≠ 2
      rw [hsecond]
      decide
  · exact ⟨first, hfirst, hsecond⟩

private theorem satisfies_someColor (color : Point → Fin 3) (v : Vertex) :
    (valuation color).satisfies (someColor v) := by
  change (¬ valuation color (satIndex v 0)) →
    (¬ valuation color (satIndex v 1)) → (¬ valuation color (satIndex v 2)) → False
  intro h0 h1 h2
  generalize he : color (point v) = c
  fin_cases c
  · exact h0 ((valuation_satIndex color v 0).mpr he.symm)
  · exact h1 ((valuation_satIndex color v 1).mpr he.symm)
  · exact h2 ((valuation_satIndex color v 2).mpr he.symm)

/-- Every three-coloring of the nine-row triangular patch contains three
distinct vertices of one color at equal pairwise Euclidean distances. -/
theorem result (color : Point → Fin 3) :
    ∃ p q r : Point,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      color p = color q ∧ color p = color r ∧
      dist (embed p) (embed q) = dist (embed p) (embed r) ∧
      dist (embed p) (embed q) = dist (embed q) (embed r) := by
  by_contra absent
  obtain ⟨rename, first_zero, second_ne_two⟩ :=
    normalizeColors (color (point firstPivot)) (color (point secondPivot))
  let paint := rename ∘ color
  apply D5.S0.Certificates.LRATUnsatisfiable.Refutation.sound ⟨refutation⟩ (valuation paint)
  constructor
  intro clause hm
  rcases List.mem_append.mp hm with hcolor | hsym
  · rcases List.mem_append.mp hcolor with hsome | htriangle
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hsome
      exact satisfies_someColor paint v
    · obtain ⟨⟨a, b, c⟩, ht, hc⟩ := List.mem_flatMap.mp htriangle
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
      change valuation paint (satIndex a k) → valuation paint (satIndex b k) →
        valuation paint (satIndex c k) → False
      intro ha hb hc
      obtain ⟨hab, hbc, hd₁, hd₂⟩ := mem_triangles a b c ht
      have hka := (valuation_satIndex paint a k).mp ha
      have hkb := (valuation_satIndex paint b k).mp hb
      have hkc := (valuation_satIndex paint c k).mp hc
      exact absent ⟨point a, point b, point c,
        fun h => (ne_of_lt hab) (point_injective h),
        fun h => (ne_of_lt (hab.trans hbc)) (point_injective h),
        fun h => (ne_of_lt hbc) (point_injective h),
        rename.injective (hka.symm.trans hkb), rename.injective (hka.symm.trans hkc),
        hd₁, hd₂⟩
  · change clause ∈ [[.pos (satIndex firstPivot 0)], [.neg (satIndex secondPivot 2)]] at hsym
    rcases List.mem_cons.mp hsym with rfl | h
    · exact fun hn => hn ((valuation_satIndex paint firstPivot 0).mpr first_zero.symm)
    · obtain rfl := List.mem_singleton.mp h
      exact fun hn => second_ne_two ((valuation_satIndex paint secondPivot 2).mp hn).symm

#print axioms result

end D5.S0.FiniteGeometry.TriangularLatticeThreeColoring
