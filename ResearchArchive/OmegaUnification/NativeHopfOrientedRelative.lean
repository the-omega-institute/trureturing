import NativeHopfRelative
namespace NativeHopfOrientedRelative
open NativeWords NativeHopfQuadrature NativeHopfRelative NativeHopfCanonical
open NativeHopfNormal NativeHopfUnique Real Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def deltaRead (y : ℕ → ℝ × ℝ) (n : ℕ) :=
  128 * arcsin ((y n).2*(y (2*n)).1 - (y n).1*(y (2*n)).2) / π

theorem recoverDelta (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (a : ℝ)
    (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    deltaRead (trace f a k g p) =ᶠ[atTop] delta2 f := by
  filter_upwards [(delta_zero f hf).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n h
  have l := mul_lt_mul_of_pos_left (abs_lt.mp h).1 pi_pos
  have u := mul_lt_mul_of_pos_left (abs_lt.mp h).2 pi_pos
  unfold deltaRead trace
  rw [coordinates _ _ (hp n),coordinates _ _ (hp (2*n))]
  dsimp only
  rw [← sin_sub,show π*(f n+a+256*k n)/128 - π*(f (2*n)+a+256*k (2*n))/128 =
      π*delta2 f n/128 + ((k n-k (2*n):ℤ):ℝ)*(2*π) by unfold delta2; push_cast; ring,
    sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
  field_simp

theorem integrate (f y : ℕ → ℝ) (hf : controlled f) (e : y =ᶠ[atTop] delta2 f) :
    tail y =ᶠ[atTop] f := by
  have hy : controlled y := by
    obtain ⟨C,hC,t⟩ := forward f hf
    refine ⟨C,hC,?_⟩
    filter_upwards [t,e] with n hn en
    rwa [en]
  obtain ⟨a,b⟩ := invert y hy
  have h : Tendsto (fun n => tail y n - f n) atTop (𝓝 0) := by
    simpa using (vanishes _ a).sub (vanishes _ hf)
  apply (flat _ h ?_).mono
  · exact fun _ t => sub_eq_zero.mp t
  filter_upwards [b.trans e] with n hn
  unfold delta2 at *
  linarith

theorem primeRelative (S : Finset ℕ) (a : ℝ) (k : ℕ → ℤ)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) (rh : RiemannHypothesis) :
    let y := trace (threeScale (observed S blockBase)) a k g p
    tail (tail (tail (deltaRead y))) =ᶠ[atTop] remainder S := by
  have hr := (speed S).mpr rh
  obtain ⟨ht,hc⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have t := integrate _ _ (hc.mpr hr) (recoverDelta _ ht a k g p hp)
  apply integrate _ _ hr
  apply integrate _ _ (forward _ hr)
  apply t.trans
  filter_upwards [cancel_trend (observed S blockBase) (primeCenter S)] with n hn
  rw [hn]
  unfold threeScale delta2 remainder
  rw [show 2*(2*n) = 4*n by omega]
  ring

#print axioms primeRelative
#print axioms recoverDelta
#print axioms integrate
end
end NativeHopfOrientedRelative
