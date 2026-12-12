/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeTraces
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeTraces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Single-edge and incident-edge adjacency and Laplacian traces. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.WordCovariance

/-! Single-edge and incident-edge adjacency and Laplacian traces. -/

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def mkEdge (a b : V) (h : a ≠ b) : Edge V := ⟨s(a,b), by simpa using h⟩

omit [Fintype V] [DecidableEq V] in
theorem exists_mkEdge (e : Edge V) : ∃ (a b : V) (h : a ≠ b), mkEdge a b h = e := by
  obtain ⟨e, he⟩ := e
  obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
  exact ⟨a, b, by simpa using he, rfl⟩

omit [Fintype V] in
theorem adjEdge_mkEdge (a b : V) (h : a ≠ b) :
    adjEdge (mkEdge a b h) = single a b (1 : ℝ) + single b a 1 := by
  ext i j
  simp only [adjEdge, mkEdge, of_apply, Sym2.eq_iff, Matrix.add_apply, single, of_apply]
  split_ifs <;> grind

theorem lapEdge_mkEdge (a b : V) (h : a ≠ b) :
    lapEdge (mkEdge a b h) =
      single a a (1 : ℝ) + single b b 1 - (single a b 1 + single b a 1) := by
  rw [lapEdge, lapFromAdj, adjEdge_mkEdge]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Finset.sum_add_distrib, single, of_apply]
  by_cases hi : a = i <;> by_cases hb : b = i <;> by_cases hj : i = j <;>
    simp_all [ite_and]

theorem singleEdge_traces (e : Edge V) :
    trace (adjEdge e) = 0 ∧ trace ((adjEdge e)^2) = 2 ∧
    trace ((adjEdge e)^3) = 0 ∧ trace ((adjEdge e)^4) = 2 ∧
    trace (lapEdge e) = 2 ∧ trace ((lapEdge e)^2) = 4 ∧
    trace ((lapEdge e)^3) = 8 ∧ trace ((lapEdge e)^4) = 16 := by
  obtain ⟨a, b, h, rfl⟩ := exists_mkEdge e
  have hb : b ≠ a := h.symm
  simp [adjEdge_mkEdge, lapEdge_mkEdge, pow_succ, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub, trace_single_eq_of_ne,
    h, hb]
  norm_num

theorem incidentEdge_traces (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let A := adjEdge (mkEdge a b hab)
    let B := adjEdge (mkEdge a c hac)
    let L := lapEdge (mkEdge a b hab)
    let K := lapEdge (mkEdge a c hac)
    trace (A^2 * B^2) = 1 ∧ trace (A * B * A * B) = 0 ∧
      trace (L^2 * K^2) = 4 ∧ trace (L * K * L * K) = 1 := by
  dsimp only
  simp [adjEdge_mkEdge, lapEdge_mkEdge, pow_succ, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub, trace_single_eq_of_ne,
    hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  norm_num

theorem disjointEdge_mul (a b c d : V) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    adjEdge (mkEdge a b hab) * adjEdge (mkEdge c d hcd) = 0 ∧
    lapEdge (mkEdge a b hab) * lapEdge (mkEdge c d hcd) = 0 := by
  simp [adjEdge_mkEdge, lapEdge_mkEdge, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, hac, had, hbc, hbd]

end
end Jadav42427
