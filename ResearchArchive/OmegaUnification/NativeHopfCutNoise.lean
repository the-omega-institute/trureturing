import NativeHopfTruncate
namespace NativeHopfCutNoise
open NativeWords NativeHopfFinitePhase NativeHopfTruncate NativeHopfCanonical
open NativeHopfNormal Filter Real Quaternion
noncomputable section

theorem plus (f g : ℕ → ℝ) (hf : controlled f) (hg : controlled g) :
    controlled (fun n => f n + g n) := by
  obtain ⟨A,a,h⟩ := hf
  obtain ⟨B,b,k⟩ := hg
  refine ⟨A+B,add_nonneg a b,?_⟩
  filter_upwards [h,k] with n i j
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add i j)

theorem gain (e : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (err : ∀ᶠ n in atTop, |e n| ≤ E*windowRate n) :
    ∀ᶠ n in atTop, |tail e n| ≤ 4*E*windowRate n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (err.and rate_contract)
  filter_upwards [eventually_ge_atTop N] with n hn
  have large (j : ℕ) : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have step (j : ℕ) : windowRate (2^j*n) ≤ windowRate n*(3/4:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t := (hN _ (large j)).2
      rw [pow_succ' (2:ℕ),mul_assoc,pow_succ]
      linarith
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ) < 1)).mul_left (E*windowRate n)
  have ub (j : ℕ) : ‖e (2^j*n)‖ ≤ E*windowRate n*(3/4:ℝ)^j := by
    rw [Real.norm_eq_abs,mul_assoc]
    exact (hN _ (large j)).1.trans (mul_le_mul_of_nonneg_left (step j) he)
  rw [tail,← Real.norm_eq_abs]
  have h := Summable.of_nonneg_of_le (fun j => norm_nonneg _) ub hg.summable
  apply (norm_tsum_le_tsum_norm h).trans
  apply (h.tsum_le_tsum ub hg.summable).trans
  rw [hg.tsum_eq]
  exact le_of_eq (by ring)

theorem noisy (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (rh : RiemannHypothesis) (e : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (err : ∀ᶠ n in atTop, |e n| ≤ E*windowRate n) :
    let y := view (fun n => threeScale (observed S blockBase) n + e n) b g p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ J : ℕ,
      |estimate d y J n - remainder S n| ≤ (C*(3/4:ℝ)^J + 16*E)*windowRate n := by
  intro y
  have hr := (speed S).mpr rh
  have hc := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2
  have ce : controlled e := ⟨E,he,err⟩
  obtain ⟨a,i⟩ := invert _ ce
  obtain ⟨c,j⟩ := invert _ a
  let r := fun n => remainder S n + tail (tail e) n
  have cr : controlled r := plus _ _ hr c
  have h : approx (estimate d y) r := by
    unfold estimate
    apply liftCut _ cr
    apply liftCut _ (forward _ cr)
    obtain ⟨B,hB,t⟩ := finiteRestore d _ b (plus _ _ (hc.mpr hr) ce) hb g p hp
    refine ⟨B,hB,?_⟩
    filter_upwards [t,cancel_trend (observed S blockBase) (primeCenter S),
      i,j,twice_top.eventually j] with n hn u v w z
    have eq : delta2 (delta2 r) n = threeScale (observed S blockBase) n + e n := by
      rw [u,← v]
      unfold delta2 at w z ⊢
      rw [← w,← z]
      unfold r threeScale remainder
      rw [show 2*(2*n) = 4*n by omega]
      ring
    rw [eq]
    exact hn
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [t,gain _ _ (by positivity) (gain e E he err)] with n hn w
  intro J
  rw [add_mul]
  apply (abs_sub_le _ (r n) _).trans
  apply add_le_add (hn J)
  unfold r
  rw [add_sub_cancel_left]
  linarith

#print axioms noisy
#print axioms gain
end
end NativeHopfCutNoise
