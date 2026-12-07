/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native address paths preserve each co-moving density family and have critical trace-purity extremes and mean. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalLimits

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
noncomputable section
open Filter Topology MeasureTheory Finset
open UniformGateLaw (coMovingRows gateLaw)

/-- Every finite word preserves positivity, trace, and membership in the chosen
co-moving family, including the center and the boundary of the Bloch ball. -/
theorem matrixOrbit_closed (rows : ℕ → Row) (f : QubitFamily) (v : Row → ℝ)
    (hball : radiusSq (populations v) ≤ 1) (t : ℕ) :
    let w := blochOrbit rows v t
    let ρ := matrixOrbit rows (density f v) t
    ρ = density f w ∧ radiusSq (populations w) ≤ 1 ∧ ρ.PosSemidef ∧ ρ.trace = 1 := by
  induction t with
  | zero =>
    have hv : physical (populations v) := ⟨fun i => sq_nonneg (v i), hball⟩
    exact ⟨rfl, hball, (density_posSemidef_iff f v).2 hv, density_trace f v⟩
  | succ t ih =>
    let w := blochOrbit rows v t
    have hw : physical (populations w) := ⟨fun i => sq_nonneg (w i), ih.2.1⟩
    have hnext : physical (populations (blochBeat (rows t) w)) := by
      rw [populations_blochBeat]
      exact (orbit_physical_support (fun _ => rows t) hw 1).1
    dsimp only
    rw [matrixOrbit, ih.1, physical_blochBeat, blochOrbit]
    exact ⟨rfl, hnext.2, (density_posSemidef_iff _ _).2 hnext, density_trace _ _⟩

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
  filter_upwards [UniformGateLaw.critical_bloch_radius_and_purity_ae prior v hv hball] with gates hg
  intro f
  let rows := coMovingRows prior gates
  have hP (t : ℕ) :
      let ρ := matrixOrbit rows (density f v) t
      (ρ * ρ).trace = purity (populations (blochOrbit rows v t)) := by
    dsimp only
    rw [(matrixOrbit_closed rows f v hball t).1, density_purity]
  dsimp only
  refine ⟨fun t => (matrixOrbit_closed rows f v hball t).2.2, ?_⟩
  simpa only [rows, hP] using
    And.intro hg.2.2.2.2.1 (And.intro hg.2.2.2.1 hg.2.2.2.2.2)

end
end D5.S3.Quantum.AURICOmega.LabelledQubit
