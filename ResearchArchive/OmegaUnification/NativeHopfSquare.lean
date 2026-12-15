import NativeHopfCanonical
namespace NativeHopfSquare
open NativeWords NativeHopfNormal NativeHopfCanonical Filter Finset
open scoped Topology
noncomputable section

def square (f : ℕ → ℝ) (n J : ℕ) :=
  dyadicSum (fun m => dyadicSum f m J) n J

theorem telescoping (f : ℕ → ℝ) (n J : ℕ) :
    dyadicSum (delta2 f) n J = f n - f (2^J*n) := by
  induction J with
  | zero => simp [dyadicSum]
  | succ J ih =>
    unfold dyadicSum at *
    rw [sum_range_succ,ih,delta2,pow_succ',mul_assoc]
    ring

theorem boundary (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ J : ℕ, square (signedArc S) n J =
      remainder S n - 2*remainder S (2^J*n) + remainder S (2^J*(2^J*n)) := by
  have hd := delta_zero _ (limit S)
  have ht := delta_zero _ hd
  have e : signedArc S =ᶠ[atTop] delta2 (delta2 (remainder S)) := by
    filter_upwards [cancel_trend (observed S blockBase) (primeCenter S),
      ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 128 by norm_num))] with n a b
    have u : threeScale (observed S blockBase) n = delta2 (delta2 (remainder S)) n := by
      rw [a]
      unfold threeScale delta2 remainder
      rw [show 2*(2*n) = 4*n by omega]
      ring
    let x := delta2 (delta2 (remainder S)) n
    have hx : |x| < 128 := b
    have h0 : branch x = 0 := by
      unfold branch
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [abs_lt.mp hx]
    rw [signedArc,u,reduceArc,h0]
    simp
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop N] with n hn
  intro J
  let f := remainder S
  have a : square (signedArc S) n J =
      dyadicSum (delta2 (fun m => f m - f (2^J*m))) n J := by
    unfold square dyadicSum
    refine sum_congr rfl ?_
    intro j _
    have large : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    change dyadicSum (signedArc S) (2^j*n) J = _
    have u : dyadicSum (signedArc S) (2^j*n) J =
        dyadicSum (delta2 (delta2 f)) (2^j*n) J := by
      exact sum_congr rfl fun k _ => hN _ (large.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [u,telescoping]
    simp only [delta2]
    rw [show 2^J*(2*(2^j*n)) = 2*(2^J*(2^j*n)) by ring]
    ring
  rw [a,telescoping]
  unfold f
  ring

theorem convergence (S : Finset ℕ) :
    ∀ᶠ n in atTop, Tendsto (square (signedArc S) n) atTop (𝓝 (remainder S n)) := by
  filter_upwards [boundary S,eventually_gt_atTop 0] with n h hn
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop := by
    apply tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right (2^j) hn)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have hu : Tendsto (fun j : ℕ => 2^j*(2^j*n)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by positivity)) ht
  rw [funext h]
  simpa [Function.comp_def] using
    (((limit S).comp ht).const_mul 2 |>.const_sub (remainder S n)).add ((limit S).comp hu)

theorem robust (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ ε : ℕ → ℝ, (∀ J, 0 ≤ ε J) →
      ((∀ e : ℕ → ℕ → ℝ, (∀ J m, |e J m| ≤ ε J) →
        Tendsto (fun J => square (fun m => signedArc S m + e J m) n J)
          atTop (𝓝 (remainder S n))) ↔
      Tendsto (fun J : ℕ => (J:ℝ)^2*ε J) atTop (𝓝 0)) := by
  filter_upwards [convergence S] with n hn
  intro ε he
  have add (J : ℕ) (e : ℕ → ℝ) :
      square (fun m => signedArc S m + e m) n J =
      square (signedArc S) n J + square e n J := by
    simp only [square,dyadicSum,sum_add_distrib]
  constructor
  · intro h
    have ht := (h (fun J _ => ε J) (fun J _ => (abs_of_nonneg (he J)).le)).sub hn
    rw [sub_self] at ht
    refine ht.congr' (Eventually.of_forall fun J => ?_)
    simp only [add,add_sub_cancel_left]
    simp [square,dyadicSum]
    ring
  · intro h e hu
    have ht : Tendsto (fun J => square (e J) n J) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero (fun _ => abs_nonneg _) (fun J => ?_) h
      have bound (m : ℕ) : |dyadicSum (e J) m J| ≤ (J:ℝ)*ε J := by
        apply (abs_sum_le_sum_abs _ _).trans
        simpa using (sum_le_sum (s := range J) (fun j _ => hu J (2^j*m)))
      unfold square
      apply (abs_sum_le_sum_abs _ _).trans
      rw [sq,mul_assoc]
      simpa using (sum_le_sum (s := range J) (fun j _ => bound (2^j*n)))
    simpa only [add,add_zero] using (show Tendsto
      (fun J => square (signedArc S) n J + square (e J) n J) atTop
      (𝓝 (remainder S n + 0)) from hn.add ht)

#print axioms robust
#print axioms boundary
#print axioms convergence
end
end NativeHopfSquare
