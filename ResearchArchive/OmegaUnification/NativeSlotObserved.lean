import NativeSlotWindow
import NativeSlotQuadrature
namespace NativeSlotObserved
open Real Filter NativeSlotWindow NativeSlotSign NativeSlotLag NativeSlotTail NativeSlotZero
open scoped Topology
noncomputable section

def shifted (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) := T n + θ / D n

def reading (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  let U := shifted T D θ
  boundary * (24*π*M (U n)*U n*weight (M (U n)) (samples U D n) 6 -
    (xi (U n) (D n) - log boundary - 1 + log (2*π)))

def six (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range 6, reading T D (θ+k*π/3) n

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))
include hd hD hT r

theorem single (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => reading T D θ n - S (D n*T n+θ)) atTop (𝓝 0) := by
  have h : Tendsto (shifted T D θ) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hT
    filter_upwards [hd] with n d
    exact le_add_of_nonneg_right (div_nonneg p d.le)
  have t : Tendsto (fun n => shifted T D θ n*D n/L (D n)) atTop (𝓝 boundary) := by
    have u := r.add ((tendsto_const_nhds (x := θ)).div_atTop (grows D hd hD))
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [hd] with n d
    rw [shifted,add_mul,div_mul_cancel₀ _ d.ne',add_div]
  have w := (precise (shifted T D θ) D hd hD h t).const_mul boundary
  rw [mul_zero] at w
  apply w.congr'
  filter_upwards [hd] with n d
  have e : D n*shifted T D θ n = D n*T n+θ := by
    rw [shifted,mul_add,mul_div_cancel₀ _ d.ne']
  simp only [reading,signal,e]
  have := NativeSlotWindow.pos
  field_simp
  ring

theorem recover (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => six T D θ n - sin (6*(D n*T n+θ))) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.range 6) (fun k _ =>
    single T D hd hD hT r (θ+k*π/3) (by positivity))
  simp only [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [Finset.sum_sub_distrib]
  unfold six
  congr 1
  simp only [← add_assoc]
  exact NativeSlotQuadrature.extract (D n*T n+θ)

theorem pair :
    Tendsto (fun n => (six T D 0 n - sin (6*(D n*T n)))^2 +
      (six T D (π/12) n - cos (6*(D n*T n)))^2) atTop (𝓝 0) := by
  have a := recover T D hd hD hT r 0 le_rfl
  have b := recover T D hd hD hT r (π/12) (by positivity)
  have v := (a.pow 2).add (b.pow 2)
  rw [show (0:ℝ)^2+0^2 = 0 by norm_num] at v
  apply v.congr'
  filter_upwards with n
  rw [add_zero,show 6*(D n*T n+π/12) = 6*(D n*T n)+π/2 by ring,sin_add_pi_div_two]

#print axioms single
#print axioms recover
#print axioms pair
end
end NativeSlotObserved
