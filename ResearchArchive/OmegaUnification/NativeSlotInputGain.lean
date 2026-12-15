import NativeSlotCommonGain
import NativeSlotRadialGain
namespace NativeSlotInputGain
open Real Finset NativeSlotOffset NativeSlotRaw NativeSlotCommonGain NativeSlotRadialGain
noncomputable section

def error (u : V) (x c : ℝ) := ∑ i, (u i - (data x i + c))^2
def best (u : V) (x : ℝ) := error u x (avg u)

theorem split (u : V) (x c : ℝ) :
    error u x c = best u x + 18*(avg u-c)^2 := by
  have m : ∑ i, data x i = 0 := by
    have h := zeroMean x
    unfold avg at h
    linarith
  have t (i : Fin 18) :
      (u i-(data x i+c))^2 = (u i-(data x i+avg u))^2 +
        (2*(avg u-c))*(u i-data x i-avg u)+(avg u-c)^2 := by ring
  unfold best error
  simp only [t,sum_add_distrib,← mul_sum,sum_sub_distrib,m,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,avg]
  push_cast
  ring

theorem radial (f : V → ℂ) (h : OK f) (u : V) (x r : ℝ)
    (q : r ≤ 1) (e : 4*best u x ≤ 21*(1-r)^2) : r ≤ ‖f u‖ := by
  have a := h.1 u (fun i => data x i + avg u)
  rw [forcedShift f _ h.1 h.2] at a
  change ‖f u-target x‖^2 ≤ 4/21*best u x at a
  have b : ‖target x‖ = 1 := by
    have j : ‖target x‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [target,pow_two] using cos_sq_add_sin_sq (6*x)
    nlinarith [norm_nonneg (target x)]
  have k := abs_norm_sub_norm_le (f u) (target x)
  rw [b] at k
  have l := (abs_le.mp k).1
  by_contra! v
  nlinarith [mul_pos (sub_pos.mpr v) (show 0 < 2-r-‖f u‖ by linarith)]

theorem bound (f : V → ℂ) (h : OK f) (u v : V) (x y r K : ℝ)
    (p : 0 ≤ r) (q : r ≤ 1)
    (a : 4*best u x ≤ 21*(1-r)^2) (b : 4*best v y ≤ 21*(1-r)^2)
    (k : 0 ≤ K) (e : 16 ≤ 21*K*(1+r^2)^2) :
    distSq (f u) (f v) ≤ K * ∑ i, (u i-v i)^2 := by
  apply certificate f h.1
  apply e.trans
  rw [sq (1+r^2)]
  have j := radial f h u x r q a
  have l := radial f h v y r q b
  gcongr

theorem oneFifth (f : V → ℂ) (h : OK f) (u v : V) (x y : ℝ)
    (a : best u x ≤ 21/10000) (b : best v y ≤ 21/10000) :
    distSq (f u) (f v) ≤ 1/5 * ∑ i, (u i-v i)^2 := by
  apply bound f h u v x y (49/50) (1/5) <;> norm_num <;> linarith

#print axioms split
#print axioms radial
#print axioms bound
#print axioms oneFifth
end
end NativeSlotInputGain
