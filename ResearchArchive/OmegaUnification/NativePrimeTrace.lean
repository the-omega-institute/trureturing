import NativeGeometryRH
import NativeTraceFive

namespace NativeWords
open Filter NativeFive
open scoped Topology
noncomputable section

def primeArc (r : ℝ) : Quaternion ℝ :=
  ⟨(1-r^2)/(1+r^2),2*r/(1+r^2),0,0⟩

theorem primeArc_unit (r : ℝ) : Quaternion.normSq (primeArc r) = 1 := by
  simp [primeArc,Quaternion.normSq_def']
  field_simp
  ring

theorem arc_reading (g : Gate) (r : ℝ) :
    distanceT g (primeArc r) =
      |(coeff g 0 : ℝ)*((primeArc r).re*(primeArc r).imI) +
        (coeff g 3 : ℝ)*((primeArc r).imI*(primeArc r).imI)| := by
  rw [distance_eq,reading]
  simp only [primeArc,mul_zero,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem arc_comparison (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1/2) :
    r ≤ distanceT 4 (primeArc r) ∧ ∀ g, distanceT g (primeArc r) ≤ 16*r := by
  have hsq : r^2 ≤ 1/4 := by nlinarith
  have hw : 1/2 ≤ (primeArc r).re := by
    simp only [primeArc]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hw' : (primeArc r).re ≤ 1 := by
    simp only [primeArc]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx : r ≤ (primeArc r).imI := by
    simp only [primeArc]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hr]
  have hx' : (primeArc r).imI ≤ 2*r := by
    simp only [primeArc]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr (sq_nonneg r)]
  have x0 := hr.trans hx
  have w0 : 0 ≤ (primeArc r).re := by linarith
  constructor
  · rw [arc_reading,show coeff 4 0 = -4 by decide +kernel,show coeff 4 3 = 0 by decide +kernel]
    push_cast
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul hw hx hr w0]
  intro g
  have hc : ∀ j : Gate, |coeff j 0| ≤ 4 ∧ |coeff j 3| ≤ 4 := by decide +kernel
  have h1 : |(coeff g 0 : ℝ)| ≤ 4 := by exact_mod_cast (hc g).1
  have h2 : |(coeff g 3 : ℝ)| ≤ 4 := by exact_mod_cast (hc g).2
  rw [arc_reading]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg x0,abs_of_nonneg w0]
  have b1 := mul_le_mul hw' hx' x0 zero_le_one
  have b2 := mul_le_mul (show (primeArc r).imI ≤ 1 by linarith) hx' x0 zero_le_one
  linarith [mul_le_mul h1 b1 (mul_nonneg w0 x0) (by norm_num),
    mul_le_mul h2 b2 (mul_nonneg x0 x0) (by norm_num)]

def traceSignal (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) (g : Gate) :=
  distanceT g (primeArc (residual S k n))

theorem eventual_arc (S : Finset ℕ) (k : ℕ → ℤ) :
    ∀ᶠ n in atTop, residual S k n ≤ traceSignal S k n 4 ∧
      ∀ g, traceSignal S k n g ≤ 16*residual S k n := by
  filter_upwards [(residual_zero S k).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  exact arc_comparison _ (le_ciInf fun _ => abs_nonneg _) hn.le

theorem single_trace_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, traceSignal S k n 4 ≤ C * windowRate n) ↔
      RiemannHypothesis := by
  rw [← readout_iff_rh S k]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [eventual_arc S k,h] with n hn he
    exact hn.1.trans he
  · rintro ⟨C,hC,h⟩
    refine ⟨16*C,by positivity,?_⟩
    filter_upwards [eventual_arc S k,h] with n hn he
    rw [mul_assoc]
    exact (hn.2 4).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem uniform_trace_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (k : ℕ → ℤ) (g : Gate),
      traceSignal S k n g ≤ C * windowRate n) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact (single_trace_iff_rh S 0).mp ⟨C,hC,h.mono fun _ hn => hn 0 4⟩
  intro rh
  obtain ⟨C,hC,h⟩ := (readout_iff_rh S 0).mpr rh
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [eventual_arc S 0,h] with n hn he
  intro k g
  have eq : traceSignal S k n g = traceSignal S 0 n g := by
    simp only [traceSignal,residual,three_shift]
  rw [eq,mul_assoc]
  exact (hn.2 g).trans (mul_le_mul_of_nonneg_left he (by norm_num))

#print axioms primeArc_unit
#print axioms single_trace_iff_rh
#print axioms uniform_trace_iff_rh
end
end NativeWords

