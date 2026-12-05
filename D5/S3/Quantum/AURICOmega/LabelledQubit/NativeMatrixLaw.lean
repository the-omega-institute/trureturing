/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native address paths preserve each co-moving density family and have critical trace-purity extremes and mean. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalLimits
import Batteries.Tactic.OpenPrivate

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
noncomputable section
open Filter Topology MeasureTheory Finset
open UniformGateLaw (coMovingRows gateLaw)
open private matrixOrbit_density from D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalLimits
open private projectOrbit from D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius
open private measurable_coMovingRows from D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw

/-- Every finite word preserves positivity, trace, and membership in the chosen
co-moving family, including the center and the boundary of the Bloch ball. -/
theorem matrixOrbit_closed (rows : ℕ → Row) (f : QubitFamily) (v : Row → ℝ)
    (hball : radiusSq (populations v) ≤ 1) (t : ℕ) :
    let w := blochOrbit rows v t
    let ρ := matrixOrbit rows (density f v) t
    ρ = density f w ∧ radiusSq (populations w) ≤ 1 ∧ ρ.PosSemidef ∧ ρ.trace = 1 := by
  have h₀ : physical (populations v) := ⟨fun i => sq_nonneg (v i), hball⟩
  have ht := (orbit_physical_support rows h₀ t).1
  dsimp only
  rw [matrixOrbit_density, ← projectOrbit] at *
  exact ⟨rfl, ht.2, (density_posSemidef_iff _ _).2 ht, density_trace _ _⟩

/-- Under independent uniform native gate addresses the actual trace purity
in the co-moving frame has critical extrema and time mean, on one event shared
by all six row and column families for the specified initial amplitudes. -/
theorem native_matrix_purity (prior : Equiv.Perm Row) (v : Row → ℝ)
    (hv : v ≠ 0) (hball : radiusSq (populations v) ≤ 1) :
    ∀ᵐ gates ∂gateLaw, ∀ f : QubitFamily,
      let ρ := matrixOrbit (coMovingRows prior gates) (density f v)
      let P := fun t => (ρ t * ρ t).trace
      (∀ t, (ρ t).PosSemidef ∧ (ρ t).trace = 1) ∧
      liminf P atTop = 1/4 ∧ limsup P atTop = 1/2 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1/4)) := by
  have h := critical_trace_purity (prior 0) v hv hball
  rw [← UniformGateLaw.coMovingRows_map_eq_rowLaw prior] at h
  filter_upwards [ae_of_ae_map (measurable_coMovingRows prior).aemeasurable h] with gates hg
  intro f
  exact ⟨fun t => (matrixOrbit_closed _ f v hball t).2.2, (hg f).2⟩

end
end D5.S3.Quantum.AURICOmega.LabelledQubit
