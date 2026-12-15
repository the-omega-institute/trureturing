import NativeHopfConfusion
namespace NativeHopfOverlapRH
open NativeHopfGapNoise NativeHopfGapArc NativeHopfConfusion
open NativeHopfLocalGap NativeWords NativeHopfCanonical Filter
open scoped Topology
noncomputable section

def ambiguous (m l j k : ℕ) (x ε : ℝ) :=
  ∃ z, attainable m l j k x 0 0 ε z ∧ attainable m l j k 0 0 0 ε z

theorem threshold (m l j k : ℕ) (hk : 0 < k) (x ε : ℝ)
    (hx : |k*x| ≤ 128) (he : 0 ≤ ε) :
    ambiguous m l j k x ε ↔ k*|x|/(2*gain m l j k) ≤ ε := by
  have p : 0 < gain m l j k := by unfold gain; positivity
  unfold ambiguous
  rw [overlap _ _ _ _ _ _ _ _ _ _ _ he,distance,mul_zero,sub_zero,circular_small _ hx,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg k),div_le_iff₀ (by positivity)]
  ring_nf

theorem criterion (S : Finset ℕ) (m l j : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ambiguous (m n) (l n) (j n) k (signal S n)
        (k*(C*windowRate n)/(2*gain (m n) (l n) (j n) k)) := by
  have rate : controlled (signal S) ↔ RiemannHypothesis :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
  have t : Tendsto (signal S) atTop (𝓝 0) :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  have v := t.const_mul (k:ℝ)
  rw [mul_zero] at v
  have eq (C : ℝ) (hc : 0 ≤ C) : ∀ᶠ n in atTop,
      ambiguous (m n) (l n) (j n) k (signal S n)
        (k*(C*windowRate n)/(2*gain (m n) (l n) (j n) k)) ↔
      |signal S n| ≤ C*windowRate n := by
    filter_upwards [v.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 128 by norm_num))] with n hn
    have p : 0 < gain (m n) (l n) (j n) k := by unfold gain; positivity
    have w : 0 ≤ windowRate n := by unfold windowRate; positivity
    rw [threshold _ _ _ _ hk _ _ (le_of_lt hn) (by positivity),
      div_le_div_iff_of_pos_right (by positivity),mul_le_mul_iff_right₀ (by positivity)]
  rw [← rate]
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    filter_upwards [h,eq C hc] with n hn e
    exact e.mpr hn
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    filter_upwards [h,eq C hc] with n hn e
    exact e.mp hn

#print axioms threshold
#print axioms criterion
end
end NativeHopfOverlapRH
