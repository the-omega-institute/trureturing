import NativeSlotPrimeArc
import D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
namespace NativeSlotSingleWindow
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
open scoped Topology
noncomputable section

theorem slope (C : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ a b : ℝ, 0 < a → a < b → b < d →
    2*C*(b-a) < prime a - prime b := by
  obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (D1_atBot.eventually (eventually_lt_atBot (-(2*C))))
  refine ⟨min δ (log 2),lt_min hδ (log_pos (by norm_num)),?_⟩
  intro a b ha hab hb
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope K D1 hab K_continuous.continuousOn
    (fun t ht => hasDerivAt_K (ha.trans ht.1) (ht.2.trans (lt_min_iff.mp hb).2))
  have m : D1 u < -(2*C) := hD ⟨ha.trans hu.1,hu.2.trans (lt_min_iff.mp hb).1⟩
  rw [e,div_lt_iff₀ (sub_pos.mpr hab)] at m
  have eq (x : ℝ) (hx : 0 < x) : K x = prime x := by simp [K,prime,abs_of_pos hx]
  rw [eq a ha,eq b (ha.trans hab)] at m
  linarith

theorem single (rh : RiemannHypothesis) (C : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y h : ℝ, 0 < y → 0 < h → y+17*h < d →
      C < (∑' k, response y h k)/h := by
  obtain ⟨d,hd,g⟩ := slope C
  refine ⟨d,hd,?_⟩
  intro y h hy hh endpt
  rw [(spectral rh y h hy hh.le).tsum_eq,lt_div_iff₀ hh,lt_div_iff₀ (by norm_num : (0:ℝ)<18)]
  have pair (i : ℝ) (l : 0 ≤ i) (r : i ≤ 16) :
      2*C*h < prime (y+i*h) - prime (y+(i+1)*h) := by
    have a := g (y+i*h) (y+(i+1)*h) (by positivity) (by linarith)
      (by nlinarith)
    rwa [show y+(i+1)*h-(y+i*h)=h by ring] at a
  have p0 := pair 0 (by norm_num) (by norm_num)
  have p1 := pair 2 (by norm_num) (by norm_num)
  have p2 := pair 4 (by norm_num) (by norm_num)
  have p3 := pair 6 (by norm_num) (by norm_num)
  have p4 := pair 8 (by norm_num) (by norm_num)
  have p5 := pair 10 (by norm_num) (by norm_num)
  have p6 := pair 12 (by norm_num) (by norm_num)
  have p7 := pair 14 (by norm_num) (by norm_num)
  have p8 := pair 16 (by norm_num) (by norm_num)
  norm_num [dot,sample,alt,Fin.sum_univ_succ] at *
  linarith

theorem scales (rh : RiemannHypothesis) (y h : ℕ → ℝ)
    (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (u : Tendsto y atTop (𝓝 0)) (v : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, response (y n) (h n) k) atTop (𝓝 0) ∧
    Tendsto (fun n => (∑' k, response (y n) (h n) k)/h n) atTop atTop := by
  constructor
  · have e (i : Fin 18) : Tendsto (fun n => sample (y n) (h n) i * alt i)
        atTop (𝓝 (K 0 * alt i)) := by
      have l : Tendsto (fun n => y n + i.val*h n) atTop (𝓝 0) := by
        simpa using u.add (v.const_mul (i.val : ℝ))
      apply ((K_continuous.continuousAt.tendsto.comp l).mul_const (alt i)).congr'
      filter_upwards with n
      have := a n
      have := b n
      simp [K,sample,prime,abs_of_pos (show 0 < y n + i.val*h n by positivity)]
    have z : (∑ i : Fin 18, alt i) = 0 := by norm_num [alt,Fin.sum_univ_succ]
    have g := (tendsto_finsetSum Finset.univ (fun i _ => e i)).div_const (18 : ℝ)
    rw [← Finset.mul_sum,z,mul_zero,zero_div] at g
    exact g.congr' (Eventually.of_forall fun n => (spectral rh _ _ (a n) (b n).le).tsum_eq.symm)
  · apply tendsto_atTop.2
    intro C
    obtain ⟨d,hd,w⟩ := single rh C
    have l : Tendsto (fun n => y n + 17*h n) atTop (𝓝 0) := by
      simpa using u.add (v.const_mul 17)
    filter_upwards [l.eventually_lt_const hd] with n hn
    exact (w _ _ (a n) (b n) hn).le

#print axioms scales
#print axioms slope
#print axioms single
end
end NativeSlotSingleWindow
