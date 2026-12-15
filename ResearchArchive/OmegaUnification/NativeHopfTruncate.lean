import NativeHopfFinitePhase
namespace NativeHopfTruncate
open NativeWords NativeHopfFinitePhase NativeHopfLogPhase NativeHopfCanonical
open NativeHopfNormal NativeHopfUnique Filter Real Quaternion
open scoped Topology
noncomputable section

def cut (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j+1, n => f n + cut f j (2*n)

def approx (u : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ J : ℕ,
    |u J n - f n| ≤ C*(3/4:ℝ)^J*windowRate n

theorem liftCut (f : ℕ → ℝ) (hf : controlled f) (u : ℕ → ℕ → ℝ)
    (h : approx u (delta2 f)) : approx (fun J => cut (u J) J) f := by
  obtain ⟨A,ha,a⟩ := hf
  obtain ⟨B,hb,b⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (a.and (b.and rate_contract))
  refine ⟨A+4*B,by positivity,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn J
  let E := B*(3/4:ℝ)^J
  have he : 0 ≤ E := by unfold E; positivity
  have t (j m : ℕ) (hm : N ≤ m) :
      |cut (u J) j m - f m| ≤ (A*(3/4:ℝ)^j+4*E)*windowRate m := by
    induction j generalizing m with
    | zero =>
      rw [cut,zero_sub,abs_neg,pow_zero,mul_one,add_mul]
      have w : 0 ≤ windowRate m := by unfold windowRate; positivity
      exact (hN _ hm).1.trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      have v := ih (2*m) (by omega)
      have z := (hN m hm).2.1 J
      change |u J m - delta2 f m| ≤ E*windowRate m at z
      have r := mul_le_mul_of_nonneg_left (hN m hm).2.2
        (show 0 ≤ A*(3/4:ℝ)^j+4*E by positivity)
      rw [cut,show u J m + cut (u J) j (2*m) - f m =
        (u J m - delta2 f m) + (cut (u J) j (2*m)-f (2*m)) by unfold delta2; ring]
      apply (abs_add_le _ _).trans
      rw [pow_succ]
      linarith
  apply (t J n hn).trans
  unfold E
  exact le_of_eq (by ring)

def finiteRead : ℕ → (ℕ → ℝ × ℝ) → ℕ → ℕ → ℝ
  | 0,y => fun _ => decode 0 y
  | d+1,y => fun J => cut (finiteRead d (turn y) J) J

theorem finiteRestore (d : ℕ) (f b : ℕ → ℝ) (hf : controlled f) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    approx (finiteRead d (view f b g p)) f := by
  induction d generalizing f b with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [restore 0 f b hf hb g p hp] with n e
    intro J
    simp only [finiteRead,e,sub_self,abs_zero,zero_mul,le_refl]
  | succ d ih =>
    rw [finiteRead,step _ _ _ _ hp]
    apply liftCut _ hf
    apply ih _ _ (forward _ hf)
    simpa only [phase,Function.iterate_succ_apply] using hb

def estimate (d : ℕ) (y : ℕ → ℝ × ℝ) (J : ℕ) :=
  cut (cut (finiteRead d y J) J) J

theorem primeCut (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (rh : RiemannHypothesis) :
    approx (estimate d (view (threeScale (observed S blockBase)) b g p)) (remainder S) := by
  have hr := (speed S).mpr rh
  have hc := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2
  obtain ⟨C,hC,h⟩ := finiteRestore d _ b (hc.mpr hr) hb g p hp
  unfold estimate
  apply liftCut _ hr
  apply liftCut _ (forward _ hr)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,cancel_trend (observed S blockBase) (primeCenter S)] with n hn e
  have t : threeScale (observed S blockBase) n = delta2 (delta2 (remainder S)) n := by
    rw [e]
    unfold threeScale delta2 remainder
    rw [show 2*(2*n) = 4*n by omega]
    ring
  rwa [← t]

#print axioms primeCut
#print axioms finiteRestore
#print axioms liftCut
end
end NativeHopfTruncate
