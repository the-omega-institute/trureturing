/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At critical retention each single-sheet matrix family has recurrent spectral extremes and flat mean trace purity. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
noncomputable section
open Filter Topology Finset MeasureTheory

/-- Dephase in the current vertex frame, then square and normalize the entire matrix. -/
def matrixOrbit (rows : ℕ → Row) (ρ : Mat) : ℕ → Mat
  | 0 => ρ
  | t+1 => squareNormalize (frameDephase criticalRetention (rows t) (matrixOrbit rows ρ t))

private theorem matrixOrbit_density (rows : ℕ → Row) (f : QubitFamily) (v : Row → ℝ) (t : ℕ) :
    matrixOrbit rows (density f v) t = density f (blochOrbit rows v t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [matrixOrbit, ih, physical_blochBeat, blochOrbit]

/-- The matrix trace purity has the three stated limits along the actual
dephasing and square-normalization dynamics, jointly for all six qubit families. -/
theorem critical_trace_purity (previous : Row) (v : Row → ℝ)
    (hv : v ≠ 0) (hball : radiusSq (populations v) ≤ 1) :
    ∀ᵐ rows ∂rowLaw previous, ∀ f : QubitFamily,
      let ρ := matrixOrbit rows (density f v)
      let P := fun t => (ρ t * ρ t).trace
      (∀ t, (ρ t).trace = 1) ∧
      liminf P atTop = 1/4 ∧ limsup P atTop = 1/2 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1/4)) := by
  filter_upwards [critical_bloch_radius_and_purity previous v hv hball] with rows h
  intro f
  simp only [matrixOrbit_density, density_purity, density_trace]
  exact ⟨by simp, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- The center stays at the uniform four-dimensional density and its trace purity
is one quarter for every word, including the empty word. -/
theorem center_matrix_orbit (rows : ℕ → Row) (f : QubitFamily) (t : ℕ) :
    let ρ := matrixOrbit rows (density f 0) t
    ρ = density f 0 ∧ (ρ * ρ).trace = 1/4 := by
  simp only [matrixOrbit_density, (center_fixed rows t).1, density_purity]
  exact ⟨trivial, by simp [purity, radiusSq, populations]⟩

end
end D5.S3.Quantum.AURICOmega.LabelledQubit
