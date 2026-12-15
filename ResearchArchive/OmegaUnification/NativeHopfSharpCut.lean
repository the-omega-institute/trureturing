import NativeHopfCutNoise
import NativeHopfWeights
namespace NativeHopfSharpCut
open NativeWords NativeHopfFinitePhase NativeHopfTruncate NativeHopfCanonical
open NativeHopfNormal NativeHopfWeights Filter Real Quaternion
open scoped Topology
noncomputable section

theorem target (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (rh : RiemannHypothesis) (e : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (err : ∀ᶠ n in atTop, |e n| ≤ E*windowRate n) :
    let y := view (fun n => threeScale (observed S blockBase) n + e n) b g p
    approx (estimate d y) (fun n => remainder S n + tail (tail e) n) := by
  intro y
  have hr := (speed S).mpr rh
  have hc := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2
  have ce : controlled e := ⟨E,he,err⟩
  obtain ⟨a,i⟩ := invert _ ce
  obtain ⟨c,j⟩ := invert _ a
  let r := fun n => remainder S n + tail (tail e) n
  have cr : controlled r := NativeHopfCutNoise.plus _ _ hr c
  have h : approx (estimate d y) r := by
    unfold estimate
    apply liftCut _ cr
    apply liftCut _ (forward _ cr)
    obtain ⟨B,hB,t⟩ := finiteRestore d _ b (NativeHopfCutNoise.plus _ _ (hc.mpr hr) ce) hb g p hp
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
  exact h

theorem envelope (e : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (err : ∀ᶠ n in atTop, |e n| ≤ E*windowRate n) :
    ∀ᶠ n in atTop, |tail (tail e) n| ≤ E * second n := by
  have scale (f : ℕ → ℝ) (h : controlled f) : controlled (fun n => E*f n) := by
    obtain ⟨C,hC,t⟩ := h
    refine ⟨E*C,by positivity,?_⟩
    filter_upwards [t] with n i
    rw [abs_mul,abs_of_nonneg he,mul_assoc]
    exact mul_le_mul_of_nonneg_left i he
  have ce : controlled e := ⟨E,he,err⟩
  have t := major e _ ce (scale _ bounded.1) (by
    filter_upwards [err,steps] with n i j
    rw [← j.1] at i
    unfold delta2 at *
    rwa [← mul_sub])
  apply major _ _ (invert _ ce).1 (scale _ bounded.2)
  filter_upwards [t,steps] with n i j
  rw [← j.2] at i
  unfold delta2 at *
  rwa [← mul_sub]

theorem upper (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (rh : RiemannHypothesis) (e : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (err : ∀ᶠ n in atTop, |e n| ≤ E*windowRate n) (A : ℝ) (ha : 4 < A) :
    let y := view (fun n => threeScale (observed S blockBase) n + e n) b g p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ J : ℕ,
      |estimate d y J n - remainder S n| ≤ (C*(3/4:ℝ)^J + A*E)*windowRate n := by
  intro y
  obtain ⟨C,hC,t⟩ := target S d b hb g p hp rh e E he err
  refine ⟨C,hC,?_⟩
  filter_upwards [t,envelope e E he err,gain.eventually (gt_mem_nhds ha),
    eventually_ge_atTop 2] with n hn w u hn2
  have h : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hw : 0 < windowRate n := by
    have := log_pos h
    unfold windowRate
    positivity
  have v := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mp u).le he
  intro J
  rw [add_mul]
  apply (abs_sub_le _ (remainder S n + tail (tail e) n) _).trans
  apply add_le_add (hn J)
  rw [add_sub_cancel_left]
  linarith

theorem endpoint (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (rh : RiemannHypothesis) :
    let y := view (fun n => threeScale (observed S blockBase) n + windowRate n) b g p
    ∀ B : ℝ, ∀ᶠ n in atTop, ∃ J : ℕ,
      (B*(3/4:ℝ)^J + 4)*windowRate n < |estimate d y J n - remainder S n| := by
  intro y B
  have err : ∀ᶠ n in atTop, |windowRate n| ≤ 1*windowRate n := by
    exact Eventually.of_forall fun n => by rw [one_mul,abs_of_nonneg (by unfold windowRate; positivity)]
  obtain ⟨C,_,t⟩ := target S d b hb g p hp rh windowRate 1 zero_le_one err
  filter_upwards [t,exactWeights.2,eventually_ge_atTop 2] with n hn e hn2
  have h : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have strict : 4*windowRate n < second n := by
    have np : 0 < (n:ℝ) := by linarith
    have l1 := log_pos h
    have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
    unfold windowRate second
    field_simp
    nlinarith [mul_pos l1 l2]
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ) < 1)
  have l := (z.const_mul (B+C)).mul_const (windowRate n)
  obtain ⟨J,j⟩ := (l.eventually (gt_mem_nhds
    (show (B+C)*0*windowRate n < second n - 4*windowRate n by linarith))).exists
  refine ⟨J,?_⟩
  have m := (abs_le.mp (hn J)).1
  rw [e] at m
  apply lt_of_lt_of_le _ (le_abs_self _)
  change (B+C)*(3/4:ℝ)^J*windowRate n < _ at j
  change -(C*(3/4:ℝ)^J*windowRate n) ≤ estimate d y J n - (remainder S n + second n) at m
  linarith

#print axioms upper
#print axioms endpoint
#print axioms target
#print axioms envelope
end
end NativeHopfSharpCut
