import NativeHopfStream

namespace NativeHopfTail
open NativeWords NativeHopfStream Filter
noncomputable section

def sample (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (n : ℕ) :=
  reading S k n (g n)

theorem budget (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ J : ℕ,
      Summable (fun j : ℕ => sample S k g (2^(J+j)*n)) ∧
      (∑' j : ℕ, sample S k g (2^(J+j)*n)) ≤
        4*C*windowRate n*(3/4:ℝ)^J) ↔ RiemannHypothesis := by
  have pos (n : ℕ) : 0 ≤ sample S k g n := Real.sqrt_nonneg _
  rw [← stream_iff_rh S k g]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨4*C,by positivity,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨hs,hb⟩ := hn 0
    have a := hs.le_tsum 0 (fun j _ => pos _)
    simpa only [sample,zero_add,pow_zero,one_mul,mul_one] using a.trans hb
  · rintro ⟨C,hC,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have large (j : ℕ) : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have step (j : ℕ) : windowRate (2^j*n) ≤ windowRate n*(3/4:ℝ)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e := (hN _ (large j)).2
        rw [pow_succ' (2:ℕ),mul_assoc,pow_succ]
        linarith
    intro J
    let A := C*windowRate n*(3/4:ℝ)^J
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)).mul_left A
    have ub (j : ℕ) : sample S k g (2^(J+j)*n) ≤ A*(3/4:ℝ)^j := by
      apply (hN _ (large (J+j))).1.trans
      apply (mul_le_mul_of_nonneg_left (step (J+j)) hC).trans
      rw [pow_add]
      unfold A
      exact le_of_eq (by ring)
    have hs := Summable.of_nonneg_of_le (fun j => pos _) ub hg.summable
    refine ⟨hs,(hs.tsum_le_tsum ub hg.summable).trans ?_⟩
    rw [hg.tsum_eq]
    unfold A
    exact le_of_eq (by ring)

#print axioms budget
end
end NativeHopfTail
