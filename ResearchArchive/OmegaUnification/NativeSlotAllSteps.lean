import NativeSlotNoCancel
import D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelGlobalStrictPositivity
namespace NativeSlotAllSteps
open Real Filter NativeSlotNoCancel NativeSlotPrimeArc
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
open D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelGlobalStrictPositivity
open scoped Topology ComplexOrder
noncomputable section

open D5.S3.Weil.Mertens.IntegratedExplicit D5.S3.Weil.ZeroSum NativeSlotPrimeSeries

theorem witness (rh : RiemannHypothesis) (x : ℝ) (hx : 0 < x) :
    ∃ k, cos (x*(actualZero k).im) < 1 := by
  by_contra! a
  have e : mode x = mode 0 := by
    funext k
    simp [mode,le_antisymm (cos_le_one _) (a k)]
  have u := series rh x hx
  rw [e] at u
  have v := Complex.hasSum_re actualCoeff_hasSum
  have g (k : ℕ) : (actualCoeff k).re = mode 0 k := by
    simpa using term rh k 0
  simp only [g,Complex.ofReal_re] at v
  have b : K x = K 0 := by
    rw [K_zero]
    simpa only [K,abs_of_pos hx,prime] using (show prime x = firstLiMass from u.unique v)
  have c : K (-x) = K x := by simp [K]
  let f : Fin 2 → ℝ := ![0,x]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,hx.ne,hx.ne']
  have d := (actual_kernel_strict_gram_of_rh rh 2 f inj).det_pos.ne'
  apply d
  change (Matrix.of (fun i j : Fin 2 => (K (f j - f i) : ℂ))).det = 0
  rw [Matrix.det_fin_two]
  simp [f,b,c]

theorem allSteps (rh : RiemannHypothesis) (h : ℝ) (hh : 0 < h) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < ∑' j, response y h j ∨ 0 < ∑' j, response (y+h) h j := by
  obtain ⟨k,a⟩ := witness rh (18*h) (by positivity)
  exact noncancel rh h hh k a

#print axioms witness
#print axioms allSteps
end
end NativeSlotAllSteps
