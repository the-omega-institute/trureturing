import NativeHopfLocalGap
namespace NativeHopfGapRate
open NativeHopfLocalGap NativeHopfGap NativeWords NativeHopfCanonical Real Filter
open scoped Topology
noncomputable section

theorem exactGap (m j : ℕ) (hj : 0 < j) (x e : ℝ) :
    recoverSignal m j (obs m j x e) = x ↔ j*|x| ≤ 64 := by
  have p : (0:ℝ) < j := by positivity
  constructor
  · intro h
    unfold recoverSignal at h
    let y := (strip m j (obs m j x e)).2
    have q : 128*arcsin y = x*j*π := (div_eq_iff pi_pos.ne').mp ((div_eq_iff p.ne').mp h)
    have l := arcsin_le_pi_div_two (-y)
    rw [arcsin_neg] at l
    rw [← abs_of_pos p,← abs_mul,abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ pi_pos
      linarith
    · apply le_of_mul_le_mul_right _ pi_pos
      linarith [arcsin_le_pi_div_two y]
  · intro h
    apply small _ _ hj
    rwa [abs_mul,abs_of_pos p]

theorem capacity (S : Finset ℕ) (m : ℕ → ℕ) (e : ℕ → ℝ) :
    RiemannHypothesis ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : ℕ, 0 < j →
      j * windowRate n ≤ c → output S m j e n = signal S n := by
  have h : controlled (signal S) ↔ RiemannHypothesis :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
  rw [← h]
  constructor
  · rintro ⟨C,hC,t⟩
    refine ⟨64/(C+1),by positivity,?_⟩
    filter_upwards [t] with n b
    intro j hj u
    apply (exactGap _ _ hj _ _).mpr
    have v := (le_div_iff₀ (by positivity : 0 < C+1)).mp u
    have z : 0 ≤ (j:ℝ)*windowRate n := by unfold windowRate; positivity
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) j)]
  · rintro ⟨c,hc,t⟩
    refine ⟨128/c,by positivity,?_⟩
    have lim : Tendsto (signal S) atTop (𝓝 0) :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    filter_upwards [t,eventually_ge_atTop 2,
      lim.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n b hn v
    have p : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have w : 0 < windowRate n := div_pos (pow_pos (log_pos p) _) (by linarith)
    let j := ⌊c / windowRate n⌋₊
    have lo : (j:ℝ)*windowRate n ≤ c :=
      (le_div_iff₀ w).mp (Nat.floor_le (by positivity))
    have hi : c < ((j:ℝ)+1)*windowRate n :=
      (div_lt_iff₀ w).mp (Nat.lt_floor_add_one _)
    have y : (j:ℝ)*|signal S n| ≤ 64 := by
      by_cases hj : 0 < j
      · exact (exactGap (m n) j hj _ (e n)).mp (b j hj lo)
      · simp [show j = 0 by omega]
    have z : ((j:ℝ)+1)*|signal S n| ≤ 128 := by linarith
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_right hi.le (abs_nonneg (signal S n)),
      mul_le_mul_of_nonneg_right z w.le]

#print axioms exactGap
#print axioms capacity
end
end NativeHopfGapRate
