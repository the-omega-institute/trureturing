/- GID: D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.claim; result=D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.result; claim=D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.claim
   digest: Two octahedra sharing one vertex give a connected flat K4-free graph with a nonreal clique-polynomial root. -/

/-
proof_shape: claim: bind-only; source proposition; consumer: result.
proof_shape: octahedronPart, inSecondOctahedron, gluedAdj, gluedOctahedra,
  gluedAdjDecidable: bind-only; concrete graph and decidable adjacency; consumer: gluedCertificate.
proof_shape: gluedCertificate: content; kernel enumeration of cliques and edge triangle counts
  on the glued graph, followed by a cubic discriminant argument; consumer: result.
proof_shape: result: content; the new glued-graph certificate witnesses the negation.
escape_witness: gluedCertificate.
admission_basis: open-problem-resolution (#37076; Refuted).
Direct frozen dependencies: TeimooriFaalFlatCliqueRoots.cliquePoly and
  TeimooriFaalFlatCliqueRoots.IsFlat, module statement_id
  sha256:c6440b365b456bd9daac85447bf8ada7ca95926082364c48bd3f07fdb134ada1.
-/

import D5.S3.Combinatorics.Graph.CliquePolynomial.TeimooriFaalFlatCliqueRoots
import Mathlib.Algebra.CubicDiscriminant

namespace D5.S3.Combinatorics.Graph.CliquePolynomial.TeimooriFaalFlatTheoremRefutation

open Polynomial
open TeimooriFaalFlatCliqueRoots (cliquePoly IsFlat)

set_option autoImplicit false

/-- Theorem 3.3 of arXiv:2112.09721v1 asserts that every finite simple K₄-free flat graph
has only real clique-polynomial zeros. Question 4.1 asks for an algorithmic proof. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 4 → IsFlat G → ∀ z : ℂ, aeval z (cliquePoly G) = 0 → z.im = 0

/-- The three parts on the first side are {0,1}, {2,3}, {4,5}.
The three parts on the second side are {0,6}, {7,8}, {9,10}. -/
private abbrev octahedronPart (v : Fin 11) : ℕ :=
  (if v.val ≤ 5 then v.val else v.val - 5) / 2

private abbrev inSecondOctahedron (v : Fin 11) : Prop :=
  v = 0 ∨ 6 ≤ v.val

private abbrev gluedAdj (u v : Fin 11) : Prop :=
  octahedronPart u ≠ octahedronPart v ∧
    ((u.val ≤ 5 ∧ v.val ≤ 5) ∨ (inSecondOctahedron u ∧ inSecondOctahedron v))

/-- Each side induces the octahedral graph K₂,₂,₂. The sides share vertex 0, and
every edge is entirely within one side. -/
private def gluedOctahedra : SimpleGraph (Fin 11) where
  Adj := gluedAdj
  symm := ⟨fun _ _ ⟨hparts, hside⟩ => ⟨hparts.symm, hside.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance gluedAdjDecidable : DecidableRel gluedOctahedra.Adj :=
  inferInstanceAs (DecidableRel gluedAdj)

set_option maxRecDepth 10000 in
private theorem gluedCertificate :
    gluedOctahedra.Connected ∧ gluedOctahedra.CliqueFree 4 ∧
      (∀ u v, gluedOctahedra.Adj u v →
        (Finset.univ.filter fun w => gluedOctahedra.Adj u w ∧ gluedOctahedra.Adj v w).card = 2) ∧
      cliquePoly gluedOctahedra = (⟨16, 24, 11, 1⟩ : Cubic ℤ).toPoly ∧
      ∃ z : ℂ, aeval z (cliquePoly gluedOctahedra) = 0 ∧ z.im ≠ 0 := by
  have hConnected : gluedOctahedra.Connected := by
    let vertices : List (Fin 11) := [0, 2, 1, 4, 3, 5, 0, 7, 6, 9, 8, 10]
    have hNonempty : vertices ≠ [] := by decide +kernel
    have hChain : vertices.IsChain gluedOctahedra.Adj := by decide +kernel
    have hSpanning : ∀ v : Fin 11, v ∈ vertices := by decide +kernel
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨vertices.head hNonempty, fun v => ?_⟩
    let walk := SimpleGraph.Walk.ofSupport vertices hNonempty hChain
    refine ⟨walk.takeUntil v ?_⟩
    simpa only [walk, SimpleGraph.Walk.support_ofSupport] using hSpanning v
  have hK4 : gluedOctahedra.CliqueFree 4 := by
    unfold SimpleGraph.CliqueFree
    decide +kernel
  have hTriangles : ∀ u v, gluedOctahedra.Adj u v →
      (Finset.univ.filter fun w => gluedOctahedra.Adj u w ∧ gluedOctahedra.Adj v w).card = 2 := by
    decide +kernel
  have hPoly : cliquePoly gluedOctahedra = (⟨16, 24, 11, 1⟩ : Cubic ℤ).toPoly := by
    have hc0 : (gluedOctahedra.cliqueFinset 0).card = 1 := by decide +kernel
    have hc1 : (gluedOctahedra.cliqueFinset 1).card = 11 := by decide +kernel
    have hc2 : (gluedOctahedra.cliqueFinset 2).card = 24 := by decide +kernel
    have hc3 : (gluedOctahedra.cliqueFinset 3).card = 16 := by decide +kernel
    change (∑ n ∈ Finset.range 12, C ((gluedOctahedra.cliqueFinset n).card : ℤ) * X ^ n) = _
    rw [← Finset.sum_subset (Finset.range_mono (by decide : 4 ≤ 12))]
    · norm_num [Finset.sum_range_succ, hc0, hc1, hc2, hc3, Cubic.toPoly, Polynomial.C_ofNat]
      ring
    · intro n _ hn
      have hsize : 4 ≤ n := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
      simp [(SimpleGraph.CliqueFree.mono hsize hK4).cliqueFinset]
  refine ⟨hConnected, hK4, hTriangles, hPoly, ?_⟩
  let cubic : Cubic ℝ := ⟨16, 24, 11, 1⟩
  have hLeading : cubic.a ≠ 0 := by norm_num [cubic]
  have hDiscr : cubic.discr = -1664 := by norm_num [cubic, Cubic.discr]
  have hMap : (cliquePoly gluedOctahedra).map (algebraMap ℤ ℂ) =
      cubic.toPoly.map (algebraMap ℝ ℂ) := by
    rw [hPoly]
    norm_num [cubic, Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.C_ofNat]
  by_contra! hReal
  have hSplits : cubic.toPoly.Splits := by
    apply Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
    intro z hz
    have hRoot := (mem_roots (map_ne_zero (Cubic.ne_zero_of_a_ne_zero hLeading))).mp hz
    have hEval : aeval z (cliquePoly gluedOctahedra) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hMap]
      exact hRoot
    have hIm := hReal z hEval
    exact ⟨z.re, by apply Complex.ext <;> simp [hIm]⟩
  have hId : (cubic.toPoly.map (RingHom.id ℝ)).Splits := by simpa using hSplits
  obtain ⟨x, y, z, hRoots⟩ := (Cubic.splits_iff_roots_eq_three hLeading).mp hId
  have hSquare := Cubic.discr_eq_prod_three_roots hLeading hRoots
  have hNonneg : 0 ≤ cubic.discr := by
    simp only [RingHom.id_apply] at hSquare
    rw [hSquare]
    positivity
  rw [hDiscr] at hNonneg
  norm_num at hNonneg

/-- The connected glued-octahedron graph refutes Theorem 3.3. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨_, hK4, hTriangles, _, z, hz, hNonreal⟩ := gluedCertificate
  have hFlat : IsFlat gluedOctahedra := fun u v huv => (hTriangles u v huv).le
  exact hNonreal (h (Fin 11) gluedOctahedra hK4 hFlat z hz)

end D5.S3.Combinatorics.Graph.CliquePolynomial.TeimooriFaalFlatTheoremRefutation
