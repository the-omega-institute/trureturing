/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Exact endpoint scores and physical payoffs on a complete product Bob graph. -/
import D5.S3.Combinatorics.Graph.Walks.MeyerovitchYoungQ61AssignmentGuards

/-! An additive product of complete Bob graphs with a nonnegative weight on
the second factor preserves separable endpoint scores throughout a word.
The minimum over free Bob endpoints therefore factors as well. -/

namespace Q61ClockedProduct

open MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61QuadraticReturnBound

noncomputable section

variable {I U E : Type*} [Fintype I] [Nonempty I] [Fintype U] [Nonempty U]

private theorem inf_add_mul_product {ε : ℝ} (hε : 0 ≤ ε) (f : I → ℝ) (g : U → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty (fun p : I × U => f p.1 + ε * g p.2)) =
      Finset.univ.inf' Finset.univ_nonempty f + ε * Finset.univ.inf' Finset.univ_nonempty g := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := I)) f
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := U)) g
  apply le_antisymm
  · rw [hi, hu]
    exact Finset.inf'_le _ (Finset.mem_univ (i, u))
  · apply Finset.le_inf' Finset.univ_nonempty
    intro p _
    exact add_le_add (Finset.inf'_le f (Finset.mem_univ p.1))
      (mul_le_mul_of_nonneg_left (Finset.inf'_le g (Finset.mem_univ p.2)) hε)

/-- The complete product Bob graph uses independent source and destination
coordinates for the simulation and clock. -/
def productMatrix (ε : ℝ) (A : Matrix I I ℝ) (K : Matrix U U ℝ) :
    Matrix (I × U) (I × U) ℝ :=
  fun p q => A p.1 q.1 + ε * K p.2 q.2

private theorem endpointUpdate_product {ε : ℝ} (hε : 0 ≤ ε)
    (A : Matrix I I ℝ) (K : Matrix U U ℝ) (x : I → ℝ) (y : U → ℝ) (j : I) (v : U) :
    endpointUpdate (productMatrix ε A K) (fun p => x p.1 + ε * y p.2) (j, v) =
      endpointUpdate A x j + ε * endpointUpdate K y v := by
  have hentry (p : I × U) :
      x p.1 + ε * y p.2 + productMatrix ε A K p (j, v) =
        (x p.1 + A p.1 j) + ε * (y p.2 + K p.2 v) := by
    simp only [productMatrix]
    ring
  simpa only [endpointUpdate, hentry] using
    inf_add_mul_product hε (fun i => x i + A i j) (fun u => y u + K u v)

/-- Exact endpoint factorization for every finite word and separable input. -/
theorem endpointScores_product {ε : ℝ} (hε : 0 ≤ ε)
    (M : E → Matrix I I ℝ) (K : E → Matrix U U ℝ) (x : I → ℝ) (y : U → ℝ) (a : List E) :
    endpointScores (fun e => productMatrix ε (M e) (K e))
        (fun p => x p.1 + ε * y p.2) a =
      fun p => endpointScores M x a p.1 + ε * endpointScores K y a p.2 := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a e ih =>
      simp only [endpointScores_snoc, ih]
      funext p
      obtain ⟨j, v⟩ := p
      exact endpointUpdate_product hε _ _ _ _ j v

/-- The original free-endpoint payoff on the complete product Bob graph. -/
theorem matrixMinimum_product {ε : ℝ} (hε : 0 ≤ ε)
    (M : E → Matrix I I ℝ) (K : E → Matrix U U ℝ) (a : List E) :
    matrixMinimum (fun e => productMatrix ε (M e) (K e)) a =
      matrixMinimum M a + ε * matrixMinimum K a := by
  have h := endpointScores_product hε M K (fun _ => 0) (fun _ => 0) a
  simp only [mul_zero, add_zero] at h
  simp only [matrixMinimum_eq_inf, h]
  exact inf_add_mul_product hε _ _

end Q61ClockedProduct
