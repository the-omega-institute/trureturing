import NativeHopfOrientedRelative
namespace NativeHopfLogPhase
open NativeWords NativeHopfQuadrature NativeHopfRelative NativeHopfCanonical
open NativeHopfNormal NativeHopfOrientedRelative Real Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def turn (y : ℕ → ℝ × ℝ) (n : ℕ) :=
  ((y n).1*(y (2*n)).1 + (y n).2*(y (2*n)).2,
   (y n).2*(y (2*n)).1 - (y n).1*(y (2*n)).2)

def drifting (f : ℕ → ℝ) (a b : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q) :=
  trace (fun n => f n + b*log n) a k g p

theorem cancel (f : ℕ → ℝ) (a b : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q)
    (hp : ∀ n, normSq (p n) = 1) :
    turn (drifting f a b k g p) =ᶠ[atTop]
      trace (delta2 f) (-b*log 2) (fun n => k n-k (2*n)) g p := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  unfold turn drifting trace
  simp only [coordinates _ _ (hp _),← cos_sub,← sin_sub,delta2]
  push_cast
  rw [Real.log_mul (by norm_num) pos.ne']
  congr 2 <;> ring

theorem prime (S : Finset ℕ) (a b : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) (rh : RiemannHypothesis) :
    let y := drifting (threeScale (observed S blockBase)) a b k g p
    tail (tail (tail (tail (deltaRead (turn y))))) =ᶠ[atTop] remainder S := by
  let f := threeScale (observed S blockBase)
  have hr := (speed S).mpr rh
  obtain ⟨ht,hc⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have hf : controlled f := hc.mpr hr
  have d := cancel f a b k g p hp
  have e : deltaRead (turn (drifting f a b k g p)) =ᶠ[atTop] delta2 (delta2 f) := by
    apply EventuallyEq.trans _ (recoverDelta (delta2 f) (delta_zero _ ht) (-b*log 2)
      (fun n => k n-k (2*n)) g p hp)
    filter_upwards [d,twice_top.eventually d] with n h j
    unfold deltaRead
    rw [h,j]
  have t := integrate _ _ hf (integrate _ _ (forward _ hf) e)
  apply integrate _ _ hr
  apply integrate _ _ (forward _ hr)
  apply t.trans
  filter_upwards [cancel_trend (observed S blockBase) (primeCenter S)] with n hn
  unfold f
  rw [hn]
  unfold threeScale delta2 remainder
  rw [show 2*(2*n) = 4*n by omega]
  ring

#print axioms cancel
#print axioms prime
end
end NativeHopfLogPhase
