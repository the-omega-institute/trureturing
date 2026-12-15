import NativeSlotFiniteTail
namespace NativeSlotLogFloor
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
open scoped Topology
noncomputable section

theorem upper : ∃ B : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), D1 t < B + log t / 2 := by
  let f := fun t : ℝ => K t / 2 - exp (t/2) + exp (-t/2) * (log (2*π) + log 2/2)
  have c : Continuous f := by unfold f; exact ((K_continuous.div_const 2).sub (by fun_prop)).add (by fun_prop)
  refine ⟨f 0 + 2,?_⟩
  have a : ∀ᶠ t in 𝓝 (0:ℝ), f t < f 0 + 1 := (c.tendsto 0).eventually_lt_const (by linarith)
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht tp tl
  change 0 < t at tp
  change t < 1 at tl
  have l : log (1-exp (-(2*t))) ≤ log 2 + log t := by
    rw [← log_mul (by norm_num) tp.ne']
    apply log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
    linarith [add_one_le_exp (-(2*t))]
  have m := mul_le_mul_of_nonneg_left l (exp_pos (-t/2)).le
  have n := mul_le_mul_of_nonpos_right (add_one_le_exp (-t/2)) (log_neg tp tl).le
  have p := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (inv_pos.mpr tp)) tp.le
  rw [log_inv,sub_mul,inv_mul_cancel₀ tp.ne'] at p
  unfold D1
  unfold f at ht ⊢
  linarith

theorem floorBound (rh : RiemannHypothesis) :
    ∃ B d : ℝ, 0 < d ∧ ∀ y h : ℝ, 0 < y → 0 < h → y+17*h < d →
      -log (y+17*h)/4 - B < (∑' k, response y h k)/h := by
  obtain ⟨M,hm⟩ := upper
  obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  refine ⟨M/2,min δ (log 2),lt_min hδ (log_pos (by norm_num)),?_⟩
  intro y h hy hh endpt
  let C := -log (y+17*h)/4 - M/2
  have g (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ y+17*h) :
      2*C*(b-a) < prime a - prime b := by
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope K D1 hab K_continuous.continuousOn
      (fun t ht => hasDerivAt_K (ha.trans ht.1) (ht.2.trans (hb.trans_lt (lt_min_iff.mp endpt).2)))
    have up := ha.trans hu.1
    have ur := hu.2.trans_le hb
    have m : D1 u < M + log u/2 := hD ⟨up,ur.trans (lt_min_iff.mp endpt).1⟩
    have n : D1 u < -(2*C) := by unfold C; linarith [log_le_log up ur.le]
    rw [e,div_lt_iff₀ (sub_pos.mpr hab)] at n
    have eq (x : ℝ) (hx : 0 < x) : K x = prime x := by simp [K,prime,abs_of_pos hx]
    rw [eq a ha,eq b (ha.trans hab)] at n
    linarith
  change C < _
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


theorem remainder (rh : RiemannHypothesis) :
    ∃ B d : ℝ, 0 < d ∧ ∀ y h : ℝ, 0 < y → 0 < h → y+17*h < d →
    ∀ S : Finset ℕ, -log (y+17*h)/4 - B - S.card*(y+17*h)/2 <
      ((∑' k, response y h k) - ∑ k ∈ S, response y h k)/h := by
  obtain ⟨B,d,hd,w⟩ := floorBound rh
  refine ⟨B,d,hd,?_⟩
  intro y h a b c S
  rw [sub_div]
  have g := (abs_le.mp (NativeSlotFiniteTail.finiteBound S y h a b)).2
  linarith [w y h a b c]

#print axioms floorBound
#print axioms remainder
end
end NativeSlotLogFloor
