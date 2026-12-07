/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At critical retention the single-sheet purity almost surely has time average and lower limit one quarter for every prescribed previous row. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits

namespace D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory

/-- A single event of full measure works for all physical preparations, including
the center. The row at time zero acts after the prescribed previous row. -/
theorem critical_mean_and_lower_limit (prev : Row) :
    ∀ᵐ rows ∂rowLaw prev, ∀ q : Population, physical q →
      Tendsto (fun n : ℕ => (∑ k ∈ range n, radiusSq (orbit rows q k)) / n) atTop (𝓝 0) ∧
      liminf (fun k => radiusSq (orbit rows q k)) atTop = 0 ∧
      liminf (fun k => purity (orbit rows q k)) atTop = 1/4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, purity (orbit rows q k)) / n) atTop (𝓝 (1/4)) := by
  filter_upwards [rowLaw_ae_frequency prev] with rows hfreq
  intro q hq
  have havg := tendsto_cesaro_radiusSq_of_row_frequencies rows q hq (fun i => by
    simpa only [funext (rowFrequency_eq_sum rows i)] using hfreq i)
  exact ⟨havg, limits_of_cesaro_radiusSq rows hq havg⟩

end D5.S3.Quantum.AURICOmega.LabelledQubit
