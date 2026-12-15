import NativeHopfBalance
namespace NativeHopfTrend
open NativeWords NativeHopfFiniteMass NativeHopfMoving NativeHopfIndependent NativeHopfBalance Filter
open scoped Topology
noncomputable section

def residual (M : ℕ → ℝ) (a b : ℝ) (k : ℕ → ℤ) (n : ℕ) :=
  M n - a*Real.log n - b - 256*(k n:ℝ)

theorem trend (M : ℕ → ℝ) (a b : ℝ) (k : ℕ → ℤ)
    (h : Tendsto (residual M a b k) atTop (𝓝 0)) :
    rate (threeScale M) ↔ controlled (residual M a b k) := by
  let r := residual M a b k
  have hz : Tendsto (threeScale r) atTop (𝓝 0) := by
    have e : threeScale r = delta2 (delta2 r) := by
      funext n
      unfold threeScale delta2
      rw [show 2*(2*n) = 4*n by omega]
      ring
    rw [e]
    exact delta_zero _ (delta_zero r h)
  have e : (fun n => circular (threeScale M n)) =ᶠ[atTop] fun n => |threeScale r n| := by
    filter_upwards [eventually_ge_atTop 1,hz.abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 128 by norm_num))] with n hn hu
    have np : (n:ℝ) ≠ 0 := by positivity
    rw [← circular_small _ hu.le,← three_shift r k]
    congr 1
    unfold threeScale r residual
    push_cast
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) np,
        Real.log_mul (by norm_num : (4:ℝ) ≠ 0) np,
        show Real.log 4 = 2*Real.log 2 by
          rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          ring]
    ring
  rw [← three_scale_rate r h]
  constructor
  · rintro ⟨C,hC,hb⟩
    exact ⟨C,hC,(e.and hb).mono fun _ hn => hn.1.symm.le.trans hn.2⟩
  · rintro ⟨C,hC,hb⟩
    exact ⟨C,hC,(e.and hb).mono fun _ hn => hn.1.le.trans hn.2⟩

theorem trajectory (S : Finset ℕ) (P : ℕ → Finset ℕ) (a b : ℝ) (k : ℕ → ℤ)
    (hp : ∀ᶠ n in atTop, ok (P n) n)
    (h : Tendsto (residual (fun n => mass S (P n)) a b k) atTop (𝓝 0))
    (rh : RiemannHypothesis) :
    rate (threeScale (fun n => observed (S ∪ P n) blockBase n)) ↔
      controlled (residual (fun n => mass S (P n)) a b k) := by
  have hh : ∀ᶠ n in atTop, ok (P n) n ∧ ok (P (2*n)) (2*n) ∧ ok (P (4*n)) (4*n) := by
    filter_upwards [hp,twice_top.eventually hp,twice_top.eventually (twice_top.eventually hp)]
      with n hn h2 h4
    exact ⟨hn,h2,by rw [show 4*n = 2*(2*n) by omega]; exact h4⟩
  exact ((balance S P (fun n => P (2*n)) (fun n => P (4*n)) hh).1 rh).trans
    (trend _ a b k h)

#print axioms trend
#print axioms trajectory
end
end NativeHopfTrend
