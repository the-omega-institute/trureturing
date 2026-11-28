/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographLaplacianPair
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nonisomorphic disconnected cographs with the same Laplacian polynomial. -/

module

import OmegaBuild.Commands
public import D5.S3.Combinatorics.Graph.Cographs.CographSeinsche
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A disconnected Laplacian-cospectral cograph pair

The witnesses are the disjoint unions of a triangle with a claw and of a
three-vertex path with a paw. Their integer Laplacians have the same
characteristic polynomial. Claw containment distinguishes the graphs.

This is the finite witness for the cotree substitution in Manna, Mandal and
Tura, Open Problem 14.7. See issue #35187.
-/

compile_only_with_mathlib

namespace CographLaplacianPair

open Matrix Polynomial SimpleGraph

private def graphOfEdges (edges : List (Fin 7 × Fin 7)) : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun i j => (i, j) ∈ edges)

local instance (edges : List (Fin 7 × Fin 7)) : DecidableRel (graphOfEdges edges).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ edges ∨ (j, i) ∈ edges)))

private abbrev U : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 6)]

private abbrev V : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (1, 2), (3, 4), (3, 5), (4, 5), (3, 6)]

private def eigenvalues : Fin 7 → ℤ := ![0, 0, 1, 1, 3, 3, 4]

private def spectrumDiagonal : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.diagonal eigenvalues

private def basisU : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 1, 1, 0;
  1, 0, 0, 0, -1, 1, 0;
  1, 0, 0, 0, 0, -2, 0;
  0, 1, 0, 0, 0, 0, -3;
  0, 1, 1, 1, 0, 0, 1;
  0, 1, -1, 1, 0, 0, 1;
  0, 1, 0, -2, 0, 0, 1]

private def basisV : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 1, 0, 1, 0, 0;
  1, 0, 0, 0, -2, 0, 0;
  1, 0, -1, 0, 1, 0, 0;
  0, 1, 0, 0, 0, 0, -3;
  0, 1, 0, 1, 0, 1, 1;
  0, 1, 0, 1, 0, -1, 1;
  0, 1, 0, -2, 0, 0, 1]

private def gramU : Fin 7 → ℤ := ![3, 4, 2, 6, 2, 6, 12]
private def gramV : Fin 7 → ℤ := ![3, 4, 2, 6, 6, 2, 12]

set_option maxRecDepth 4096 in
private theorem uCograph : U.IsP4Free := by
  unfold SimpleGraph.IsP4Free
  decide +kernel

set_option maxRecDepth 4096 in
private theorem vCograph : V.IsP4Free := by
  unfold SimpleGraph.IsP4Free
  decide +kernel

private theorem notConnectedOfCut (G : SimpleGraph (Fin 7))
    (h : ∀ i j, G.Adj i j → (i.val < 3 ↔ j.val < 3)) : ¬ G.Connected := by
  intro hc
  have connected := (G.reachable_iff_reflTransGen 0 3).mp (hc.preconnected 0 3)
  have stays {j : Fin 7} (walk : Relation.ReflTransGen G.Adj 0 j) : j.val < 3 := by
    induction walk with
    | refl => decide
    | tail _ edge ih => exact (h _ _ edge).mp ih
  exact (show ¬ (3 : Fin 7).val < 3 by decide) (stays connected)

private theorem uDisconnected : ¬ U.Connected :=
  notConnectedOfCut U (by decide)

private theorem vDisconnected : ¬ V.Connected :=
  notConnectedOfCut V (by decide)

set_option maxRecDepth 4096 in
private theorem vHasNoClaw :
    ∀ a b c d : Fin 7, ¬ (V.Adj a b ∧ V.Adj a c ∧ V.Adj a d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ V.Adj b c ∧ ¬ V.Adj b d ∧ ¬ V.Adj c d) := by
  decide +kernel

private theorem vNeighborsAdjacent :
    ∀ a b c d : Fin 7, V.Adj a b → V.Adj a c → V.Adj a d →
      b ≠ c → b ≠ d → c ≠ d → V.Adj b c ∨ V.Adj b d ∨ V.Adj c d := by
  intro a b c d hab hac had hbc hbd hcd
  by_contra h
  obtain ⟨hn₁, hn₂₃⟩ := not_or.mp h
  obtain ⟨hn₂, hn₃⟩ := not_or.mp hn₂₃
  exact vHasNoClaw a b c d ⟨hab, hac, had, hbc, hbd, hcd, hn₁, hn₂, hn₃⟩

private theorem uNotIsoV : ¬ Nonempty (U ≃g V) := by
  rintro ⟨f⟩
  obtain h | h | h := vNeighborsAdjacent (f 3) (f 4) (f 5) (f 6)
    (f.map_adj_iff.mpr (show U.Adj 3 4 by decide))
    (f.map_adj_iff.mpr (show U.Adj 3 5 by decide))
    (f.map_adj_iff.mpr (show U.Adj 3 6 by decide))
    (fun e => (show (4 : Fin 7) ≠ 5 by decide) (f.injective e))
    (fun e => (show (4 : Fin 7) ≠ 6 by decide) (f.injective e))
    (fun e => (show (5 : Fin 7) ≠ 6 by decide) (f.injective e))
  · exact (show ¬ U.Adj 4 5 by decide) (f.map_adj_iff.mp h)
  · exact (show ¬ U.Adj 4 6 by decide) (f.map_adj_iff.mp h)
  · exact (show ¬ U.Adj 5 6 by decide) (f.map_adj_iff.mp h)

private theorem det_ne_zero_of_gram {P : Matrix (Fin 7) (Fin 7) ℤ}
    {d : Fin 7 → ℤ} (h : P.transpose * P = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) : P.det ≠ 0 := by
  have hProduct : (P.transpose * P).det ≠ 0 := by
    rw [h, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  intro hP
  apply hProduct
  rw [Matrix.det_mul, hP, mul_zero]

private theorem spectrumDiagonal_charpoly :
    spectrumDiagonal.charpoly = (X : ℤ[X]) ^ 2 * (X - 1) ^ 2 * (X - 3) ^ 2 * (X - 4) := by
  rw [spectrumDiagonal, Matrix.charpoly_diagonal]
  simp [eigenvalues, Fin.prod_univ_succ]
  ring

private theorem uCharpoly :
    (U.lapMatrix ℤ).charpoly = (X : ℤ[X]) ^ 2 * (X - 1) ^ 2 * (X - 3) ^ 2 * (X - 4) := by
  have hGram : basisU.transpose * basisU = Matrix.diagonal gramU := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> decide
  have hIntertwine : U.lapMatrix ℤ * basisU = basisU * spectrumDiagonal := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul (det_ne_zero_of_gram hGram (by decide)) hIntertwine]
  exact spectrumDiagonal_charpoly

private theorem vCharpoly :
    (V.lapMatrix ℤ).charpoly = (X : ℤ[X]) ^ 2 * (X - 1) ^ 2 * (X - 3) ^ 2 * (X - 4) := by
  have hGram : basisV.transpose * basisV = Matrix.diagonal gramV := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> decide
  have hIntertwine : V.lapMatrix ℤ * basisV = basisV * spectrumDiagonal := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul (det_ne_zero_of_gram hGram (by decide)) hIntertwine]
  exact spectrumDiagonal_charpoly

private theorem lapMatrix_decider_irrel (G : SimpleGraph (Fin 7)) (d d' : DecidableRel G.Adj) :
    @SimpleGraph.lapMatrix (Fin 7) ℤ inferInstance G d inferInstance inferInstance =
      @SimpleGraph.lapMatrix (Fin 7) ℤ inferInstance G d' inferInstance inferInstance := by
  have h : d = d' := funext fun i => funext fun j => Subsingleton.elim (d i j) (d' i j)
  subst d'
  rfl

open Classical in
/-- Two nonisomorphic disconnected seven-vertex cographs with equal integer
Laplacian characteristic polynomials. -/
public theorem exists_disconnected_cograph_lapCospectral_pair :
    ∃ U V : SimpleGraph (Fin 7),
      U.IsP4Free ∧ V.IsP4Free ∧ ¬ U.Connected ∧ ¬ V.Connected ∧
      ¬ Nonempty (U ≃g V) ∧ (U.lapMatrix ℤ).charpoly = (V.lapMatrix ℤ).charpoly := by
  have h : (U.lapMatrix ℤ).charpoly = (V.lapMatrix ℤ).charpoly :=
    uCharpoly.trans vCharpoly.symm
  have hU := lapMatrix_decider_irrel U (Classical.decRel U.Adj) inferInstance
  have hV := lapMatrix_decider_irrel V (Classical.decRel V.Adj) inferInstance
  exact ⟨U, V, uCograph, vCograph, uDisconnected, vDisconnected, uNotIsoV,
    (congrArg Matrix.charpoly hU).trans (h.trans (congrArg Matrix.charpoly hV).symm)⟩

end CographLaplacianPair
