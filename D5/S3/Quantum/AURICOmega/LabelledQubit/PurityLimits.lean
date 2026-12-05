/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vanishing critical mean radius squared forces arbitrarily late approaches to the flat single-sheet purity. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Order.LiminfLimsup

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

open Filter Topology Finset

private theorem small_frequently (x : ℕ → ℝ)
    (havg : Tendsto (fun n : ℕ => (∑ i ∈ range n, x i) / n) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop, x n < ε := by
  by_contra h
  have he : ∀ᶠ n in atTop, ε ≤ x n := by simpa [Filter.Frequently] using h
  have heq : (fun n => min (x n) ε) =ᶠ[atTop] (fun _ => ε) :=
    he.mono fun _ hn => min_eq_right hn
  have ht : Tendsto (fun n => min (x n) ε) atTop (𝓝 ε) :=
    tendsto_const_nhds.congr' heq.symm
  have hle : ε ≤ 0 := le_of_tendsto_of_tendsto' ht.cesaro havg (by
    intro n
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => min_le_left (x i) ε) (by positivity))
  linarith

/-- Consequences of mean-square decay for a physical trajectory. The lower limits
are computed over all times, and the purity is normalized on a single sheet. -/
theorem limits_of_cesaro_radiusSq (rows : ℕ → Row) {q : Population} (hq : physical q)
    (ha : Tendsto (fun n : ℕ => (∑ k ∈ range n, radiusSq (orbit rows q k)) / n) atTop (𝓝 0)) :
    liminf (fun k => radiusSq (orbit rows q k)) atTop = 0 ∧
    liminf (fun k => purity (orbit rows q k)) atTop = 1/4 ∧
    Tendsto (fun n : ℕ => (∑ k ∈ range n, purity (orbit rows q k)) / n) atTop (𝓝 (1/4)) := by
  let r := fun k => radiusSq (orbit rows q k)
  have hr k : 0 ≤ r k := sum_nonneg fun i _ =>
    (orbit_physical_support rows hq k).1.1 i
  have hb k : r k ≤ 1 := (orbit_physical_support rows hq k).1.2
  have hpb k := (orbit_physical_support rows hq k).2.2
  have lelim (x : ℕ → ℝ) (lo hi : ℝ) (hx : ∀ k, lo ≤ x k) (hu : ∀ k, x k ≤ hi)
      (hs : ∀ b, lo < b → ∃ᶠ k in atTop, x k < b) : liminf x atTop = lo := by
    have above := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hu)
    have below := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hx)
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun b h =>
        liminf_le_of_frequently_le ((hs b h).mono fun _ hk => hk.le) below
    · exact le_liminf_of_le above.isCoboundedUnder_ge (Eventually.of_forall hx)
  refine ⟨lelim r 0 1 hr hb (fun _ h => small_frequently r ha h), ?_, ?_⟩
  · apply lelim _ _ (1/2) (fun k => (hpb k).1) (fun k => (hpb k).2)
    intro b hb'
    exact (small_frequently r ha (ε := 4*b-1) (by linarith)).mono (fun k hk => by
      change (1 + r k)/4 < b
      linarith)
  · have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).add ha).div_const 4
    rw [add_zero] at h₁
    apply h₁.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp only [purity, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp

end D5.S3.Quantum.AURICOmega.LabelledQubit
