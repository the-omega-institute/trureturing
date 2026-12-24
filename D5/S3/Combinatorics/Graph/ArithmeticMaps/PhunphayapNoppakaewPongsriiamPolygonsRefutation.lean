/- GID: D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.claim; result=D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result; claim=D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.claim
   digest: The arithmetic successor has cofinite range and no directed polygons of any length at least three. -/

import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Finite.Basic

/-! Arithmetic graphs of the successor function have no directed polygons. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ArithmeticMaps.PhunphayapNoppakaewPongsriiamPolygonsRefutation

/-- The source g-arc relation on positive vertices, with a positive multiple as witness. -/
def arithmeticGraph (g : ℕ+ → ℕ) : Digraph ℕ+ where
  Adj x y := ∃ m : ℕ+, x ∣ m ∧ g m = (y : ℕ)

private theorem arc_iff {g : ℕ+ → ℕ} {x y : ℕ+} :
    (arithmeticGraph g).Adj x y ↔ ∃ m : ℕ+, (x : ℕ) ∣ (m : ℕ) ∧ g m = (y : ℕ) := by
  simp only [arithmeticGraph, PNat.dvd_iff]

/-- Move one position forward, wrapping around to zero at the end. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A closed tuple allows repeated vertices, as in Question 9. -/
def ClosedTuple {V : Type*} (G : Digraph V) {n : ℕ} (v : Fin n → V) : Prop :=
  ∀ i, G.Adj (v i) (v (cyclicNext i))

/-- The set of closed tuples of length `n` in the graph of `g`. -/
def polygons (g : ℕ+ → ℕ) (n : ℕ) : Set (Fin n → ℕ+) :=
  {v | ClosedTuple (arithmeticGraph g) v}

/-- An increasing rank rules out every nonempty closed tuple. -/
private theorem not_closedTuple_of_increasing {V α : Type*} [LinearOrder α]
    {G : Digraph V} (rank : V → α)
    (increases : ∀ {x y}, G.Adj x y → rank x < rank y)
    {n : ℕ} (hn : 0 < n) (v : Fin n → V) : ¬ ClosedTuple G v := by
  intro h
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (rank ∘ v) hnonempty
  exact (not_lt_of_ge (hmax (cyclicNext i) (Finset.mem_univ _))) (increases (h i))

private def successor (m : ℕ+) : ℕ := (m : ℕ) + 1

private theorem successor_range_complement : (Set.range successor)ᶜ = ({0, 1} : Set ℕ) := by
  have hrange (y : ℕ) : y ∈ Set.range successor ↔ 2 ≤ y := by
    constructor
    · rintro ⟨m, rfl⟩
      change 2 ≤ (m : ℕ) + 1
      exact Nat.succ_le_succ m.pos
    · intro hy
      exact ⟨⟨y - 1, by omega⟩, show y - 1 + 1 = y by omega⟩
  ext y
  simp only [Set.mem_compl_iff, hrange, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private theorem successor_cofinite_range : (Set.range successor)ᶜ.Finite := by
  rw [successor_range_complement]
  exact (Set.finite_singleton 1).insert 0

private theorem successor_arc_increases {x y : ℕ+} (h : (arithmeticGraph successor).Adj x y) :
    x < y := by
  obtain ⟨m, hdiv, hvalue⟩ := arc_iff.mp h
  have hle := Nat.le_of_dvd m.pos hdiv
  change (x : ℕ) < (y : ℕ)
  change (m : ℕ) + 1 = (y : ℕ) at hvalue
  rw [← hvalue]
  exact Nat.lt_succ_of_le hle

private theorem successor_polygons_empty (n : ℕ) (hn : 3 ≤ n) : polygons successor n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v
  exact not_closedTuple_of_increasing id successor_arc_increases (by omega) v

/-- The same cofinite-range witness works at every length covered by the question. -/
private theorem cofinite_counterexample :
    ∃ g : ℕ+ → ℕ, (Set.range g)ᶜ.Finite ∧ ∀ n : ℕ, 3 ≤ n → polygons g n = ∅ :=
  ⟨successor, successor_cofinite_range, successor_polygons_empty⟩

/-- The general affirmative claim in Question 9. Length three gives the triangles. -/
def claim : Prop :=
  ∀ g : ℕ+ → ℕ, (Function.Surjective g ∨ (Set.range g)ᶜ.Finite) →
    ∀ n : ℕ, 3 ≤ n → (polygons g n).Infinite

/-- The successor arithmetic graph refutes the general polygon infinitude claim. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨g, hcofinite, hempty⟩ := cofinite_counterexample
  have htriangles := h g (Or.inr hcofinite) 3 (by decide)
  rw [hempty 3 (by decide)] at htriangles
  exact htriangles Set.finite_empty

end D5.S3.Combinatorics.Graph.ArithmeticMaps.PhunphayapNoppakaewPongsriiamPolygonsRefutation
