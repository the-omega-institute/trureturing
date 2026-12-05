/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every nonzero critical single-sheet Bloch preparation approaches both limiting radii arbitrarily closely almost surely, with mean purity one quarter. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean
import D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence
import D5.S3.Quantum.AURICOmega.LabelledQubit.Trials

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

noncomputable section
open Filter Topology Finset MeasureTheory

/-- Signed co-moving Bloch trajectory for the next acting row. -/
def blochOrbit (rows : ℕ → Row) (v : Row → ℝ) : ℕ → Row → ℝ
  | 0 => v
  | n+1 => blochBeat (rows n) (blochOrbit rows v n)

def blochRadius (v : Row → ℝ) : ℝ := Real.sqrt (radiusSq (populations v))

private theorem projectOrbit (rows : ℕ → Row) (v : Row → ℝ) (n : ℕ) :
    populations (blochOrbit rows v n) = orbit rows (populations v) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blochOrbit, orbit, populations_blochBeat, ih]

/-- The critical theorem for the actual signed Bloch trajectory. The previous
row is prescribed and the first acting row is sampled conditionally upon it. -/
theorem critical_bloch_radius_and_purity (previous : Row) (v : Row → ℝ)
    (hv : v ≠ 0) (hball : radiusSq (populations v) ≤ 1) :
    ∀ᵐ rows ∂rowLaw previous,
      let R := fun n => blochRadius (blochOrbit rows v n)
      let P := fun n => purity (populations (blochOrbit rows v n))
      limsup R atTop = 1 ∧ liminf R atTop = 0 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, R k ^ 2) / n) atTop (𝓝 0) ∧
      limsup P atTop = 1 / 2 ∧ liminf P atTop = 1 / 4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1 / 4)) := by
  let q := populations v
  have hphysical : physical q := ⟨fun i => sq_nonneg (v i), hball⟩
  have hnonzero : ∃ i, 0 < q i := by
    by_contra! h
    apply hv
    funext i
    have h' := h i
    change (v i)^2 ≤ 0 at h'
    change v i = 0
    nlinarith [sq_nonneg (v i)]
  obtain ⟨δ, hd, hband⟩ := rowLaw_ae_returns_fixedBand
  filter_upwards [critical_mean_and_lower_limit previous, hband previous q hphysical hnonzero,
    ae_limsup_radiusSq_eq_one_of_frequent_visits previous hphysical hd] with rows hmean hvisit hpeak
  let r := fun n => radiusSq (orbit rows q n)
  have hr0 (k : ℕ) : 0 ≤ r k := sum_nonneg fun i _ => (orbit_physical_support rows hphysical k).1.1 i
  have hr1 (k : ℕ) : r k ≤ 1 := (orbit_physical_support rows hphysical k).1.2
  have hupper : limsup r atTop = 1 := hpeak (frequently_atTop.mpr (fun m => by
    obtain ⟨n, hn, i, hi⟩ := hvisit m
    exact ⟨n, hn, hi.trans (single_le_sum (fun i _ => (orbit_physical_support rows hphysical n).1.1 i)
      (mem_univ i))⟩))
  obtain ⟨havg, hlo, hplo, hpavg⟩ := hmean q hphysical
  change liminf r atTop = 0 at hlo
  have hb := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hr1)
  have hl := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hr0)
  have hs : Monotone Real.sqrt := fun _ _ => Real.sqrt_le_sqrt
  have fr := hs.map_limsup_of_continuousAt r Real.continuous_sqrt.continuousAt hb hl.isCoboundedUnder_le
  have gr := hs.map_liminf_of_continuousAt r Real.continuous_sqrt.continuousAt hb.isCoboundedUnder_ge hl
  have hm : Monotone (fun x : ℝ => (1+x)/4) := fun _ _ h => by dsimp; linarith
  have fp := hm.map_limsup_of_continuousAt r (by fun_prop) hb hl.isCoboundedUnder_le
  rw [hupper, Real.sqrt_one] at fr
  rw [hlo, Real.sqrt_zero] at gr
  rw [hupper] at fp
  simp only [blochRadius, projectOrbit]
  refine ⟨fr.symm, gr.symm, ?_, ?_, hplo, hpavg⟩
  · change Tendsto (fun n : ℕ => (∑ k ∈ range n, (Real.sqrt (r k))^2) / n) atTop (𝓝 0)
    have hsq (k : ℕ) : (Real.sqrt (r k))^2 = r k := Real.sq_sqrt (hr0 k)
    simpa only [hsq] using havg
  · change limsup ((fun x : ℝ => (1+x)/4) ∘ r) atTop = _
    rw [← fp]
    norm_num

/-- The flat preparation keeps its radius zero and its single-sheet purity one quarter
along every finite or infinite row history. -/
theorem center_fixed (rows : ℕ → Row) (n : ℕ) :
    blochOrbit rows 0 n = 0 ∧ blochRadius (blochOrbit rows 0 n) = 0 ∧
    purity (populations (blochOrbit rows 0 n)) = 1/4 := by
  have hz : blochOrbit rows 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => funext i; simp [blochOrbit, ih, blochBeat]
  simp [hz, blochRadius, radiusSq, populations, purity]

end
end D5.S3.Quantum.AURICOmega.LabelledQubit
