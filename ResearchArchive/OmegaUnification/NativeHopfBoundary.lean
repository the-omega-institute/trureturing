import NativeHopfTruncate
namespace NativeHopfBoundary
open NativeWords NativeHopfTruncate NativeHopfFinitePhase NativeHopfLogPhase
open NativeHopfCanonical NativeHopfQuadrature Filter Real Quaternion
open scoped Topology
noncomputable section

def gap (J : ℕ) (f : ℕ → ℝ) (n : ℕ) := f n - f (2^J*n)

theorem collapse (f : ℕ → ℝ) (J n : ℕ) : cut (delta2 f) J n = gap J f n := by
  induction J generalizing n with
  | zero => simp [cut,gap]
  | succ J ih =>
    rw [cut,ih,gap,gap,delta2,pow_succ,mul_assoc]
    ring

theorem commute (J d : ℕ) (f : ℕ → ℝ) :
    (gap J)^[d] (delta2 f) = delta2 ((gap J)^[d] f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext n
    unfold gap delta2
    rw [mul_left_comm 2 (2^J) n]
    ring

theorem liftGap (f : ℕ → ℝ) (d : ℕ) (u : ℕ → ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ J, u J n = (gap J)^[d] (delta2 f) n) :
    ∀ᶠ n in atTop, ∀ J, cut (u J) J n = (gap J)^[d+1] f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n hn
  intro J
  have e (k m : ℕ) (hm : N ≤ m) :
      cut (u J) k m = cut (delta2 ((gap J)^[d] f)) k m := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih => rw [cut,cut,hN m hm J,commute,ih _ (by omega)]
  rw [e J n hn,collapse,Function.iterate_succ_apply']

theorem readGap (d : ℕ) (f b : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    ∀ᶠ n in atTop, ∀ J, finiteRead d (view f b g p) J n = (gap J)^[d] f n := by
  induction d generalizing f b with
  | zero =>
    unfold phase at hb
    filter_upwards [hb,hf.abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n h t
    obtain ⟨k,hk⟩ := h
    change b n = 256*k at hk
    have l := mul_lt_mul_of_pos_left (abs_lt.mp t).1 pi_pos
    have u := mul_lt_mul_of_pos_left (abs_lt.mp t).2 pi_pos
    intro J
    simp only [finiteRead,Function.iterate_zero_apply,decode,view,hk,coordinates _ _ (hp n)]
    rw [show π*(f n+256*k)/128 = π*f n/128 + k*(2*π) by ring,
      sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
    field_simp
  | succ d ih =>
    rw [finiteRead,step _ _ _ _ hp]
    apply liftGap
    apply ih _ _ (delta_zero _ hf)
    simpa only [phase,Function.iterate_succ_apply] using hb

theorem exactPrime (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    ∀ᶠ n in atTop, ∀ J, estimate d (view (threeScale (observed S blockBase)) b g p) J n =
      (gap J)^[d+2] (remainder S) n := by
  let f := threeScale (observed S blockBase)
  have e : f =ᶠ[atTop] delta2 (delta2 (remainder S)) := by
    filter_upwards [cancel_trend (observed S blockBase) (primeCenter S)] with n hn
    unfold f
    rw [hn]
    unfold threeScale delta2 remainder
    rw [show 2*(2*n) = 4*n by omega]
    ring
  have hf := (delta_zero _ (delta_zero _ (limit S))).congr' e.symm
  unfold estimate
  apply liftGap
  apply liftGap
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  filter_upwards [eventually_ge_atTop N,readGap d f b hf hb g p hp] with n hn t
  intro J
  rw [t J]
  have aux (k m : ℕ) (hm : N ≤ m) :
      (gap J)^[k] f m = (gap J)^[k] (delta2 (delta2 (remainder S))) m := by
    induction k generalizing m with
    | zero => exact hN m hm
    | succ k ih =>
      have h : 0 < (2:ℕ)^J := by positivity
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',gap,gap,
        ih m hm,ih _ (hm.trans (Nat.le_mul_of_pos_left _ h))]
  exact aux d n hn

theorem biasBound (f : ℕ → ℝ) (hf : controlled f) (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ J,
      |(gap J)^[d] f n - f n| ≤ A*windowRate (2^J*n) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  induction d with
  | zero =>
    exact ⟨0,le_rfl,Eventually.of_forall (fun n J => by simp)⟩
  | succ d ih =>
    obtain ⟨A,hA,a⟩ := ih
    obtain ⟨M,hM⟩ := eventually_atTop.1 a
    refine ⟨2*A+C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n hn hm
    intro J
    let m := 2^J*n
    have nm : n ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
    have z (k : ℕ) : windowRate (2^k*m) ≤ windowRate m := by
      induction k with
      | zero => simp
      | succ k ih =>
        have t := (hN (2^k*m) ((hn.trans nm).trans (Nat.le_mul_of_pos_left _ (by positivity)))).2
        have p : 0 ≤ windowRate m := by unfold windowRate; positivity
        rw [pow_succ',mul_assoc]
        linarith
    rw [Function.iterate_succ_apply',gap,sub_right_comm]
    apply (abs_sub _ _).trans
    have b := abs_sub_abs_le_abs_sub ((gap J)^[d] f m) (f m)
    have c := (hM m (hm.trans nm) J).trans (mul_le_mul_of_nonneg_left (z J) hA)
    change |(gap J)^[d] f n - f n| + |(gap J)^[d] f m| ≤ (2*A+C)*windowRate m
    have v : |(gap J)^[d] f n - f n| ≤ A*windowRate m := hM n hm J
    linarith [(hN m (hn.trans nm)).1]

theorem biasRH (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    RiemannHypothesis ↔ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ J,
      |estimate d (view (threeScale (observed S blockBase)) b g p) J n - remainder S n| ≤
        A*windowRate (2^J*n) := by
  constructor
  · intro rh
    obtain ⟨A,hA,h⟩ := biasBound _ ((speed S).mpr rh) (d+2)
    refine ⟨A,hA,?_⟩
    filter_upwards [h,exactPrime S d b hb g p hp] with n hn e
    intro J
    rw [e J]
    exact hn J
  · rintro ⟨A,hA,h⟩
    apply (speed S).mp
    refine ⟨A,hA,?_⟩
    filter_upwards [h] with n hn
    simpa [estimate,cut] using hn 0

theorem singleRH (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    controlled (estimate d (view (threeScale (observed S blockBase)) b g p) 1) ↔
      RiemannHypothesis := by
  have e : estimate d (view (threeScale (observed S blockBase)) b g p) 1 =ᶠ[atTop]
      (delta2^[d+2]) (remainder S) := by
    filter_upwards [exactPrime S d b hb g p hp] with n hn
    rw [hn 1,show gap 1 = delta2 by funext f m; simp [gap,delta2]]
  have t (k : ℕ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
      controlled ((delta2^[k]) f) ↔ controlled f := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply,ih _ (delta_zero f hf)]
      exact ⟨recover f hf,forward f⟩
  rw [← speed S,← t (d+2) _ (limit S)]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,e] with n hn en
    rwa [← en]
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,e] with n hn en
    rwa [en]

#print axioms singleRH
#print axioms biasRH
#print axioms exactPrime
end
end NativeHopfBoundary
