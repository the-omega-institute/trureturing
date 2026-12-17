/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/CenteredMatrices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/CenteredMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.LapMatrix]
   utility: none
   digest: Edge decompositions of the centered adjacency and Laplacian matrices. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.EdgeWords
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! Edge decompositions of the centered adjacency and Laplacian matrices. -/

open MeasureTheory Matrix
open scoped unitInterval BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def adjEdge (e : Edge V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ s(i,j) = e.val then 1 else 0

def lapFromAdj (A : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ ∑ j, A i j) - A

def lapEdge (e : Edge V) : Matrix V V ℝ := lapFromAdj (adjEdge e)

def centerAdj (p : I) (G : SimpleGraph V) : Matrix V V ℝ :=
  (sigma p)⁻¹ • (G.adjMatrix ℝ - (p : ℝ) • (⊤ : SimpleGraph V).adjMatrix ℝ)

def centerLap (p : I) (G : SimpleGraph V) : Matrix V V ℝ :=
  (sigma p)⁻¹ • (G.lapMatrix ℝ - (p : ℝ) • (⊤ : SimpleGraph V).lapMatrix ℝ)

def normTrace (k : ℕ) (H : Matrix V V ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * trace ((((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℝ) • H)^k)

theorem centerAdj_eq (p : I) (G : SimpleGraph V) :
    centerAdj p G = ∑ e, edgeVar p e G • adjEdge e := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [centerAdj, adjEdge, Matrix.sum_apply, SimpleGraph.adjMatrix_apply]
  · let e : Edge V := ⟨s(i,j), by simpa using hij⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single e]
    · simp [centerAdj, adjEdge, hij, e, SimpleGraph.adjMatrix_apply, present,
        edgeVar, standard, SimpleGraph.mem_edgeSet, div_eq_mul_inv]
      ring
    · intro f _ hne
      have hf : s(i,j) ≠ f.val := fun h ↦ hne (Subtype.ext h.symm)
      simp [adjEdge, hf]
    · simp

theorem lapFromAdj_add (A B : Matrix V V ℝ) :
    lapFromAdj (A + B) = lapFromAdj A + lapFromAdj B := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [lapFromAdj, Finset.sum_add_distrib]
    ring
  · simp [lapFromAdj, diagonal_apply_ne _ h]
    ring

theorem lapFromAdj_smul (r : ℝ) (A : Matrix V V ℝ) :
    lapFromAdj (r • A) = r • lapFromAdj A := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [lapFromAdj, ← Finset.mul_sum, mul_sub]
  · simp [lapFromAdj, diagonal_apply_ne _ h]

def lapFromAdjLin : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ where
  toFun := lapFromAdj
  map_add' := lapFromAdj_add
  map_smul' := lapFromAdj_smul

theorem lapFromAdj_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapFromAdj (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  simp only [lapFromAdj, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]

theorem lapFromAdj_centerAdj (p : I) (G : SimpleGraph V) :
    lapFromAdjLin (centerAdj p G) = centerLap p G := by
  simp only [centerAdj, centerLap, map_smul, map_sub]
  change (sigma p)⁻¹ • (lapFromAdj (G.adjMatrix ℝ) -
    (p : ℝ) • lapFromAdj ((⊤ : SimpleGraph V).adjMatrix ℝ)) = _
  rw [lapFromAdj_adjMatrix G]
  exact congrArg (fun A : Matrix V V ℝ ↦
    (sigma p)⁻¹ • (G.lapMatrix ℝ - (p : ℝ) • A))
    (@lapFromAdj_adjMatrix V _ _ ⊤ (SimpleGraph.Top.adjDecidable V))

theorem centerLap_eq (p : I) (G : SimpleGraph V) :
    centerLap p G = ∑ e, edgeVar p e G • lapEdge e := by
  rw [← lapFromAdj_centerAdj, centerAdj_eq, map_sum]
  simp only [map_smul, lapFromAdjLin, LinearMap.coe_mk, AddHom.coe_mk, lapEdge]

theorem integral_normTrace_word (p : I) (k : ℕ) (M : Edge V → Matrix V V ℝ) :
    (∫ G, normTrace k (∑ e, edgeVar p e G • M e) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹ ^ k) *
      ∑ w : Fin k → Edge V, (∏ e, bernMoment p (multiplicity w e)) *
        trace (wordMatrix M w) := by
  simp only [normTrace, smul_pow, trace_smul, smul_eq_mul, ← mul_assoc,
    integral_const_mul, integral_trace_pow]

theorem integral_centerAdj_normTrace (p : I) (k : ℕ) :
    (∫ G : SimpleGraph V, normTrace k (centerAdj p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹ ^ k) *
      ∑ w : Fin k → Edge V, (∏ e, bernMoment p (multiplicity w e)) *
        trace (wordMatrix adjEdge w) := by
  simp_rw [centerAdj_eq, integral_normTrace_word]

theorem integral_centerLap_normTrace (p : I) (k : ℕ) :
    (∫ G : SimpleGraph V, normTrace k (centerLap p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹ ^ k) *
      ∑ w : Fin k → Edge V, (∏ e, bernMoment p (multiplicity w e)) *
        trace (wordMatrix lapEdge w) := by
  simp_rw [centerLap_eq, integral_normTrace_word]

end
end Jadav42427
