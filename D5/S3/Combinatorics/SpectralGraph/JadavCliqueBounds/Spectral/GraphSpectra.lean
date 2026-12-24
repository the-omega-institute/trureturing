/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/GraphSpectra
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/GraphSpectra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum, mathlib/module/Mathlib.Combinatorics.SimpleGraph.LapMatrix]
   utility: none
   digest: Adjacency and Laplacian spectra and the effect of centering. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.HermitianMatrices
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.EnergyTransfer
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Adjacency and Laplacian spectra and the effect of centering. -/

open Matrix
open scoped Classical
namespace Jadav42427
noncomputable section

variable {n : ℕ}

def centeredAdj (G : SimpleGraph (Fin n)) (p : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  G.adjMatrix ℂ - (p : ℂ) • (allOnes - 1)

def centeredLap (G : SimpleGraph (Fin n)) (p : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  G.lapMatrix ℂ - (p : ℂ) • ((n : ℂ) • 1 - allOnes)

theorem centeredAdj_hermitian (G : SimpleGraph (Fin n)) (p : ℝ) :
    (centeredAdj G p).IsHermitian :=
  (G.isHermitian_adjMatrix ℂ).sub
    (isHermitian_real_smul (allOnes_hermitian.sub isHermitian_one) p)

theorem centeredLap_hermitian (G : SimpleGraph (Fin n)) (p : ℝ) :
    (centeredLap G p).IsHermitian :=
  (G.isHermitian_lapMatrix ℂ).sub
    (isHermitian_real_smul
      ((isHermitian_real_smul isHermitian_one (n : ℝ)).sub allOnes_hermitian) p)

theorem adjMatrix_complex (G : SimpleGraph (Fin n)) :
    G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofReal := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

theorem lapMatrix_complex (G : SimpleGraph (Fin n)) :
    G.lapMatrix ℂ = (G.lapMatrix ℝ).map Complex.ofReal := by
  ext i j
  by_cases h : G.Adj i j <;> by_cases hij : i = j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, h, hij]

def adjEigs (G : SimpleGraph (Fin n)) : Fin n → ℝ :=
  sortedEig (G.isHermitian_adjMatrix ℝ)

def lapEigs (G : SimpleGraph (Fin n)) : Fin n → ℝ :=
  sortedEig (G.isHermitian_lapMatrix ℝ)

theorem adjEigs_complex (G : SimpleGraph (Fin n)) (i : Fin n) :
    sortedEig (G.isHermitian_adjMatrix ℂ) i = adjEigs G i := by
  have h := G.isHermitian_adjMatrix ℂ
  revert h
  change ∀ h : (G.adjMatrix ℂ).IsHermitian, sortedEig h i = adjEigs G i
  rw [adjMatrix_complex G]
  exact fun h => sortedEig_ofReal (G.isHermitian_adjMatrix ℝ) h i

theorem lapEigs_complex (G : SimpleGraph (Fin n)) (i : Fin n) :
    sortedEig (G.isHermitian_lapMatrix ℂ) i = lapEigs G i := by
  have h := G.isHermitian_lapMatrix ℂ
  revert h
  change ∀ h : (G.lapMatrix ℂ).IsHermitian, sortedEig h i = lapEigs G i
  rw [lapMatrix_complex G]
  exact fun h => sortedEig_ofReal (G.isHermitian_lapMatrix ℝ) h i

def avgDegree (G : SimpleGraph (Fin n)) : ℝ := 2 * (G.edgeFinset.card : ℝ) / n

theorem avgDegree_nonneg (G : SimpleGraph (Fin n)) : 0 ≤ avgDegree G := by
  unfold avgDegree
  positivity

theorem avgDegree_eq_trace (G : SimpleGraph (Fin n)) :
    avgDegree G = (G.lapMatrix ℝ).trace / n := by
  unfold avgDegree
  congr 1
  simp only [Matrix.trace, Matrix.diag, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl,
    ↓reduceIte, sub_zero]
  exact_mod_cast (G.sum_degrees_eq_twice_card_edges).symm

theorem lapEigs_last_zero (G : SimpleGraph (Fin (n + 1))) : lapEigs G (Fin.last n) = 0 := by
  let h := G.isHermitian_lapMatrix ℝ
  have hz := G.zero_mem_spectrum_lapMatrix ℝ
  rw [h.spectrum_real_eq_range_eigenvalues] at hz
  obtain ⟨i, hi⟩ := hz
  let j := (finCongr (Fintype.card_fin (n+1))) ((Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin (n+1))))).symm i)
  have hj : sortedEig h j = 0 := by
    rw [sortedEig_eq_eigenvalues₀]
    exact hi
  apply le_antisymm
  · exact (sortedEig_antitone h (Fin.le_last j)).trans (le_of_eq hj)
  · exact sortedEig_nonneg (G.posSemidef_lapMatrix ℝ) _

def adjacencyEnergy (G : SimpleGraph (Fin n)) : ℝ := energy (adjEigs G)
def laplacianEnergy (G : SimpleGraph (Fin n)) : ℝ :=
  energy (fun i => avgDegree G - lapEigs G i)

def adjBulkEigs (G : SimpleGraph (Fin n)) (p : ℝ) (i : Fin n) : ℝ :=
  sortedEig (centeredAdj_hermitian G p) i - p

def lapShiftEigs (G : SimpleGraph (Fin n)) (p : ℝ) (i : Fin n) : ℝ :=
  avgDegree G - (sortedEig (centeredLap_hermitian G p) i + (n : ℝ) * p)

theorem graphAdj_interlacing (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 ≤ p) :
    (∀ i, adjBulkEigs G p i ≤ adjEigs G i) ∧
    (∀ i : Fin n, adjEigs G i.succ ≤ adjBulkEigs G p i.castSucc) := by
  let hW := centeredAdj_hermitian G p
  let X := centeredAdj G p + ((-p : ℝ) : ℂ) • 1
  have hX : X.IsHermitian := hW.add (isHermitian_real_smul isHermitian_one (-p))
  have hXX : X = (1 : ℂ) • centeredAdj G p + ((-p : ℝ) : ℂ) • 1 := by simp [X]
  have hA : G.adjMatrix ℂ = X + (p : ℂ) • allOnes := by
    simp only [X, centeredAdj, Complex.ofReal_neg, neg_smul, smul_sub]
    abel
  have hAe i : sortedEig hX i = adjBulkEigs G p i := by
    have hi := matrix_affine_eigenvalues hW hX 1 (-p) zero_le_one (by simpa using hXX) i
    simpa [adjBulkEigs, hW, sub_eq_add_neg] using hi
  obtain ⟨hlo, hhi⟩ := matrix_ones_interlacing hX (G.isHermitian_adjMatrix ℂ) p hp hA
  simp_rw [adjEigs_complex, hAe] at hlo hhi
  exact ⟨hlo, fun i => hhi i.castSucc i.succ rfl⟩

theorem graphLap_interlacing (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 ≤ p) :
    (∀ i, lapEigs G i ≤ sortedEig (centeredLap_hermitian G p) i + ((n+1 : ℕ) : ℝ) * p) ∧
    (∀ i : Fin n,
      sortedEig (centeredLap_hermitian G p) i.succ + ((n+1 : ℕ) : ℝ) * p ≤
        lapEigs G i.castSucc) := by
  let hU := centeredLap_hermitian G p
  let L' := G.lapMatrix ℂ + (p : ℂ) • allOnes
  have hL' : L'.IsHermitian := (G.isHermitian_lapMatrix ℂ).add
    (isHermitian_real_smul allOnes_hermitian p)
  have hform : L' = (1 : ℂ) • centeredLap G p + ((((n+1 : ℕ) : ℝ) * p : ℝ) : ℂ) • 1 := by
    simp only [L', centeredLap, one_smul, Complex.ofReal_mul, Complex.ofReal_natCast,
      smul_sub, smul_smul, one_mul]
    rw [mul_comm (p : ℂ)]
    abel
  have hle i : sortedEig hL' i =
      sortedEig (centeredLap_hermitian G p) i + ((n+1 : ℕ) : ℝ) * p := by
    simpa using matrix_affine_eigenvalues hU hL' 1 _ zero_le_one (by simpa using hform) i
  obtain ⟨hlo, hhi⟩ := matrix_ones_interlacing (G.isHermitian_lapMatrix ℂ) hL' p hp rfl
  simp_rw [lapEigs_complex, hle] at hlo hhi
  exact ⟨hlo, fun i => hhi i.castSucc i.succ rfl⟩

theorem graphAdj_energy (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 ≤ p) :
    energy (adjBulkEigs G p) - posSq (adjBulkEigs G p 0) ≤
      adjacencyEnergy G - posSq (adjEigs G 0) ∧
    adjacencyEnergy G - posSq (adjEigs G 0) ≤
      energy (adjBulkEigs G p) - posSq (adjBulkEigs G p (Fin.last n)) := by
  obtain ⟨hlo, hhi⟩ := graphAdj_interlacing G p hp
  exact adjacency_tail_energy (adjBulkEigs G p) (adjEigs G) hlo hhi

theorem graphLap_energy (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 ≤ p) :
    energy (lapShiftEigs G p) - posSq (lapShiftEigs G p (Fin.last n)) ≤
      laplacianEnergy G - (avgDegree G)^2 ∧
    laplacianEnergy G - (avgDegree G)^2 ≤
      energy (lapShiftEigs G p) - posSq (lapShiftEigs G p 0) := by
  obtain ⟨hlo, hhi⟩ := graphLap_interlacing G p hp
  unfold lapShiftEigs
  simpa only [laplacianEnergy, posSq, max_eq_left (avgDegree_nonneg G)]
    using laplacian_bulk_energy _ (lapEigs G) (avgDegree G) hlo hhi (lapEigs_last_zero G)

theorem graph_bound_chain (G : SimpleGraph (Fin (n + 1))) {c : ℝ} {K : ℕ}
    (hw : adjEigs G 0 < Real.sqrt (adjacencyEnergy G))
    (hal : adjacencyEnergy G < laplacianEnergy G) (hc : 0 ≤ c) (hc' : c < 1)
    (hl : laplacianEnergy G ≤ c * ((n + 1 : ℕ) : ℝ) ^ 2)
    (hK : 1 / (1 - Real.sqrt c) < (K : ℝ)) (hclique : K ≤ G.cliqueNum) :
    let N := ((n+1 : ℕ) : ℝ)
    0 < N - adjEigs G 0 ∧ 0 < N - Real.sqrt (adjacencyEnergy G) ∧
      0 < N - Real.sqrt (laplacianEnergy G) ∧
      N / (N - adjEigs G 0) < N / (N - Real.sqrt (adjacencyEnergy G)) ∧
      N / (N - Real.sqrt (adjacencyEnergy G)) < N / (N - Real.sqrt (laplacianEnergy G)) ∧
      N / (N - Real.sqrt (laplacianEnergy G)) < G.cliqueNum := by
  exact bound_chain (by positivity) (energy_nonneg _) hw hal hc hc' hl hK
    (by exact_mod_cast hclique)

end
end Jadav42427
