import NativeHopfSquare
namespace NativeHopfSquareShared
open NativeWords NativeHopfSquare NativeHopfCanonical Finset Filter
open scoped Topology
noncomputable section

def noisy (f e : ℕ → ℝ) (n J : ℕ) :=
  square (fun m => f m + delta2 (delta2 e) m) n J

theorem endpoint (f e : ℕ → ℝ) (n J : ℕ) :
    noisy f e n J = square f n J + (e n - 2*e (2^J*n) + e (2^J*(2^J*n))) := by
  have a : noisy f e n J = square f n J + square (delta2 (delta2 e)) n J := by
    simp only [noisy,square,dyadicSum,sum_add_distrib]
  have b : square (delta2 (delta2 e)) n J =
      dyadicSum (delta2 (fun m => e m - e (2^J*m))) n J := by
    unfold square
    refine sum_congr rfl ?_
    intro j _
    change dyadicSum (delta2 (delta2 e)) (2^j*n) J = _
    rw [telescoping]
    simp only [delta2]
    rw [show 2^J*(2*(2^j*n)) = 2*(2^J*(2^j*n)) by ring]
    ring
  rw [a,b,telescoping]
  ring

theorem interval (f : ℕ → ℝ) (n J : ℕ) (hn : 0 < n) (hj : 0 < J)
    (ε t : ℝ) :
    (∃ e : ℕ → ℝ, (∀ m, |e m| ≤ ε) ∧ noisy f e n J = square f n J + t) ↔
      |t| ≤ 4*ε := by
  constructor
  · rintro ⟨e,he,h⟩
    rw [endpoint,add_right_inj] at h
    rw [← h,abs_le]
    constructor <;> linarith [abs_le.mp (he n),abs_le.mp (he (2^J*n)),
      abs_le.mp (he (2^J*(2^J*n)))]
  · intro h
    have hpow : 1 < (2:ℕ)^J := one_lt_pow₀ (by decide) hj.ne'
    have a : n < 2^J*n := by simpa using Nat.mul_lt_mul_of_pos_right hpow hn
    have b : 2^J*n < 2^J*(2^J*n) := Nat.mul_lt_mul_of_pos_left a (by positivity)
    refine ⟨fun m => if m = 2^J*n then -(t/4) else t/4, ?_, ?_⟩
    · intro m
      have u : |t/4| ≤ ε := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith
      by_cases hm : m = 2^J*n <;> simp [hm,u]
    · simp only [endpoint,ite_eq_right a.ne,ite_true,ite_eq_right b.ne']
      ring

theorem threshold (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ ε : ℕ → ℝ, (∀ J, 0 ≤ ε J) →
      ((∀ e : ℕ → ℕ → ℝ, (∀ J m, |e J m| ≤ ε J) →
        Tendsto (fun J => noisy (signedArc S) (e J) n J) atTop (𝓝 (remainder S n))) ↔
      Tendsto ε atTop (𝓝 0)) := by
  filter_upwards [convergence S,eventually_gt_atTop 0] with n hc hn
  intro ε he
  constructor
  · intro h
    have witness (J : ℕ) : ∃ e : ℕ → ℝ, (∀ m, |e m| ≤ ε J) ∧
        (0 < J → noisy (signedArc S) e n J = square (signedArc S) n J + ε J) := by
      by_cases hj : 0 < J
      · obtain ⟨e,a,b⟩ := (interval (signedArc S) n J hn hj (ε J) (ε J)).mpr
          (by rw [abs_of_nonneg (he J)]; linarith [he J])
        exact ⟨e,a,fun _ => b⟩
      · exact ⟨fun _ => 0,fun _ => by simpa using he J,fun h' => (hj h').elim⟩
    choose e a b using witness
    have ht := (h e a).sub hc
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact sub_eq_iff_eq_add.mpr ((b j hj).trans (add_comm _ _))
  · intro h e a
    have ht := h.const_mul 4
    rw [mul_zero] at ht
    have hd : Tendsto (fun j => noisy (signedArc S) (e j) n j - square (signedArc S) n j)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
      filter_upwards [eventually_gt_atTop 0] with j hj
      rw [Real.norm_eq_abs]
      exact (interval (signedArc S) n j hn hj (ε j) _).mp ⟨e j,a j,by ring⟩
    simpa only [sub_add_cancel,zero_add] using hd.add hc

#print axioms threshold
#print axioms endpoint
#print axioms interval
end
end NativeHopfSquareShared
