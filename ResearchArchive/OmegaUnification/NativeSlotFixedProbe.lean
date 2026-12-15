import NativeSlotPrimeHopf
namespace NativeSlotFixedProbe
open Real Filter NativeSlotPrimeHopf NativeSlotTracking NativeSlotHeightLaw
open NativeSlotProfileLimit
open scoped Topology
noncomputable section

def readout (d z : ℝ) := gainAt (fun _ => 0) (second (π/4)) (second (-d/2)) 1 z
def decode (d : ℝ) (g : ℂ) := arcsin (2*g.re-1)/d

theorem signal (d z : ℝ) : 2*(readout d z).re-1 = sin (d*z) := by
  unfold readout
  rw [probe,Complex.ofReal_re,← cos_two_mul,
    show 2*(π/4 + -d/2*z) = π/2-d*z by ring,cos_pi_div_two_sub]

theorem exactRead (d z : ℝ) (p : 0 < d) (b : |d*z| ≤ π/2) :
    decode d (readout d z) = z := by
  unfold decode
  rw [signal,arcsin_sin (abs_le.mp b).1 (abs_le.mp b).2,mul_div_cancel_left₀ _ p.ne']

theorem window (rh : RiemannHypothesis) (h T y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (c : ∀ n, 0 < y n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, |d * error h T y n| < 1 := by
  have inv := hh.inv₀ p.ne'
  simp only [inv_div, mul_comm (h _) (T _)] at inv
  have r := (envelope T h d⁻¹ ht inv).const_mul d
  have less : d * (d⁻¹/π) < 1 := by
    rw [← mul_div_assoc,mul_inv_cancel₀ p.ne']
    exact (div_lt_one pi_pos).mpr (by linarith [pi_gt_three])
  filter_upwards [r.eventually (gt_mem_nhds less)] with n hn
  rw [abs_mul,abs_of_pos p]
  apply lt_of_le_of_lt _ hn
  apply mul_le_mul_of_nonneg_left _ p.le
  unfold error
  rw [sub_div]
  exact normalized rh _ _ _ (c n) (b n)

theorem recovery (rh : RiemannHypothesis) (h T y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (c : ∀ n, 0 < y n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, decode d (readout d (error h T y n)) = error h T y n := by
  filter_upwards [window rh h T y d p b c ht hh] with n hn
  exact exactRead _ _ p (by linarith [pi_gt_three])

theorem slopeBound (x y : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1) (l : x < y) :
    y-x ≤ 2*(sin y-sin x) := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope sin cos l continuous_sin.continuousOn
    (fun z _ => hasDerivAt_sin z)
  have t1 : |t| ≤ π/3 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp b).2,ht.1,ht.2,pi_gt_three]
  have c := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (show π/3 ≤ π by linarith [pi_pos]) t1
  rw [cos_pi_div_three,cos_abs,e] at c
  have q := (le_div_iff₀ (sub_pos.mpr l)).mp c
  linarith

theorem inverseBound (d z w : ℝ) (a : |d*z| ≤ 1) (b : |d*w| ≤ 1) :
    |d*(z-w)| ≤ 4*|(readout d z).re-(readout d w).re| := by
  rw [mul_sub,abs_le]
  have e := signal d z
  have f := signal d w
  have l := le_abs_self ((readout d z).re-(readout d w).re)
  have r := neg_le_abs ((readout d z).re-(readout d w).re)
  rcases lt_trichotomy (d*z) (d*w) with h|h|h
  · constructor <;> linarith [slopeBound _ _ a b h]
  · constructor <;> linarith
  · constructor <;> linarith [slopeBound _ _ b a h]

#print axioms recovery
#print axioms inverseBound
end
end NativeSlotFixedProbe
