import NativeSlotLogFloor
namespace NativeSlotLogLaw
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
open scoped Topology
noncomputable section

theorem lower : ∃ B : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), B + log t / 2 < D1 t := by
  let f := fun t : ℝ => K t / 2 - exp (t/2) + exp (-t/2) * log (2*π)
  have c : Continuous f := by unfold f; exact ((K_continuous.div_const 2).sub (by fun_prop)).add (by fun_prop)
  refine ⟨f 0 - 1,?_⟩
  have a : ∀ᶠ t in 𝓝 (0:ℝ), f 0 - 1 < f t := (c.tendsto 0).eventually_const_lt (by linarith)
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝 0, t < 1/2 from Iio_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht tp tl
  change 0 < t at tp
  change t < 1/2 at tl
  have l : log t ≤ log (1-exp (-(2*t))) := by
    apply log_le_log tp
    rw [le_sub_comm,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (2*t)) (show 0 ≤ 1-t by linarith)]
  have m := mul_le_mul_of_nonneg_left l (exp_pos (-t/2)).le
  have n := mul_le_mul_of_nonpos_right (exp_le_one_iff.mpr (show -t/2 ≤ 0 by linarith))
    (log_neg tp (by linarith)).le
  unfold D1
  unfold f at ht ⊢
  linarith

def F (t : ℝ) := K t - t * log t / 2

theorem derivF (t : ℝ) (ht : 0 < t) (hl : t < log 2) :
    HasDerivAt F (D1 t - (log t + 1)/2) t := by
  have g := (hasDerivAt_K ht hl).sub (((hasDerivAt_id' t).mul (hasDerivAt_log ht.ne')).div_const 2)
  simp [mul_inv_cancel₀ ht.ne'] at g
  exact g

theorem interval : ∃ M d : ℝ, 0 < d ∧ ∀ a b : ℝ, 0 < a → a < b → b < d →
    prime a - prime b < (M - log b / 2)*(b-a) := by
  obtain ⟨B,hB⟩ := lower
  obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB
  refine ⟨1/2-B,min δ (log 2),lt_min hδ (log_pos (by norm_num)),?_⟩
  intro a b ha hab hb
  have c : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    exact (derivF t (ha.trans_le ht.1) (ht.2.trans_lt (lt_min_iff.mp hb).2)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F (fun t => D1 t - (log t + 1)/2) hab c
    (fun t ht => derivF t (ha.trans ht.1) (ht.2.trans (lt_min_iff.mp hb).2))
  have m : B + log u/2 < D1 u := hD ⟨ha.trans hu.1,hu.2.trans (lt_min_iff.mp hb).1⟩
  have n : B-1/2 < D1 u - (log u + 1)/2 := by linarith
  rw [e,lt_div_iff₀ (sub_pos.mpr hab)] at n
  have eq (x : ℝ) (hx : 0 < x) : F x = prime x - x*log x/2 := by simp [F,K,prime,abs_of_pos hx]
  rw [eq a ha,eq b (ha.trans hab)] at n
  linarith [mul_le_mul_of_nonneg_left (log_le_log ha hab.le) ha.le]

theorem ceiling (rh : RiemannHypothesis) :
    ∃ B d : ℝ, 0 < d ∧ ∀ y h : ℝ, 0 < y → 0 < h → y+17*h < d →
      (∑' k, response y h k)/h < -log (y+17*h)/4 + B := by
  obtain ⟨M,d,hd,g⟩ := interval
  refine ⟨M/2+log 17/4,d,hd,?_⟩
  intro y h hy hh endpt
  let C := -log (y+17*h)/4 + (M/2+log 17/4)
  change _ < C
  rw [(spectral rh y h hy hh.le).tsum_eq,div_lt_iff₀ hh,div_lt_iff₀ (by norm_num : (0:ℝ)<18)]
  have pair (i : ℝ) (l : 0 ≤ i) (r : i ≤ 16) :
      prime (y+i*h) - prime (y+(i+1)*h) < 2*C*h := by
    have a := g (y+i*h) (y+(i+1)*h) (by positivity) (by linarith) (by nlinarith)
    rw [show y+(i+1)*h-(y+i*h)=h by ring] at a
    have e : log (y+17*h) ≤ log (17*(y+(i+1)*h)) :=
      log_le_log (by positivity) (by nlinarith)
    rw [log_mul (by norm_num) (by positivity)] at e
    apply a.trans_le
    apply mul_le_mul_of_nonneg_right _ hh.le
    unfold C
    linarith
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


theorem law (rh : RiemannHypothesis) :
    ∃ B d : ℝ, 0 < d ∧ ∀ y h : ℝ, 0 < y → 0 < h → y+17*h < d →
      |(∑' k, response y h k)/h + log (y+17*h)/4| < B := by
  obtain ⟨L,d,hd,l⟩ := NativeSlotLogFloor.floorBound rh
  obtain ⟨U,e,he,u⟩ := ceiling rh
  refine ⟨max L U,min d e,lt_min hd he,?_⟩
  intro y h a b c
  obtain ⟨p,q⟩ := lt_min_iff.mp c
  rw [abs_lt]
  constructor
  · linarith [l y h a b p,le_max_left L U]
  · linarith [u y h a b q,le_max_right L U]

#print axioms ceiling
#print axioms law
end
end NativeSlotLogLaw
