import NativeHopfFinitePhase
import NativeHopfTwoSides
namespace NativeHopfBridge
open NativeWords NativeHopfCanonical NativeHopfFinitePhase NativeHopfLogPhase
open NativeHopfTwoSides NativeHopfQuadrature Filter Real Quaternion
open scoped Topology
noncomputable section

def bridge (d : ℕ) (a : ℕ → ℕ) (y : ℕ → ℝ × ℝ) (n : ℕ) :=
  let z := turn^[d] y
  128*arcsin ((z n).2*(z (jump a n)).1 - (z n).1*(z (jump a n)).2)/π

theorem support (d n : ℕ) (a : ℕ → ℕ) (x y : ℕ → ℝ × ℝ)
    (h : ∀ k ≤ d, x (2^k*n) = y (2^k*n) ∧
      x (2^k*jump a n) = y (2^k*jump a n)) :
    bridge d a x n = bridge d a y n := by
  have t (r m : ℕ) (e : ∀ k ≤ r, x (2^k*m) = y (2^k*m)) :
      turn^[r] x m = turn^[r] y m := by
    induction r generalizing m with
    | zero => simpa using e 0 le_rfl
    | succ r ih =>
      have u := ih m (fun k hk => e k (by omega))
      have v := ih (2*m) (fun k hk => by
        rw [← mul_assoc,← pow_succ]
        exact e _ (by omega))
      simp only [Function.iterate_succ_apply',turn,u,v]
  simp only [bridge,t d n (fun k hk => (h k hk).1),t d (jump a n) (fun k hk => (h k hk).2)]

def matched (d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∃ k : ℤ, change a (delta2^[d] b) n = 256*k

theorem matchPhase (d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℝ) (hb : phase (d+1) b) :
    matched d a b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop N] with n hn
  let f := delta2^[d] b
  have u (j : ℕ) : ∃ k : ℤ, f n - f (2^j*n) = 256*k := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := hN (2^j*n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [Function.iterate_succ_apply',delta2] at hl
      change f (2^j*n) - f (2*(2^j*n)) = 256*l at hl
      refine ⟨k+l,?_⟩
      rw [pow_succ',mul_assoc,Int.cast_add]
      linarith
  exact u (a n)

theorem transfer (d : ℕ) (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (f b : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hb : matched d a b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    controlled (bridge d a (view f b g p)) ↔ controlled f := by
  have e (r : ℕ) : turn^[r] (view f b g p) =
      view (delta2^[r] f) (delta2^[r] b) g p := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [Function.iterate_succ_apply',ih,step _ _ _ _ hp]
  have s (r : ℕ) : Tendsto (delta2^[r] f) atTop (𝓝 0) ∧
      (controlled (delta2^[r] f) ↔ controlled f) := by
    induction r with
    | zero => exact ⟨hf,Iff.rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨delta_zero _ ih.1,(Iff.intro (recover _ ih.1) (forward _)).trans ih.2⟩
  let u := delta2^[d] f
  let v := delta2^[d] b
  have eq : bridge d a (view f b g p) =ᶠ[atTop] change a u := by
    filter_upwards [hb,(NativeHopfTwoSides.vanishes a u (s d).1).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n h t
    obtain ⟨k,hk⟩ := h
    change v n - v (jump a n) = 256*k at hk
    have l := mul_lt_mul_of_pos_left (abs_lt.mp t).1 pi_pos
    have w := mul_lt_mul_of_pos_left (abs_lt.mp t).2 pi_pos
    simp only [bridge,e,view,coordinates _ _ (hp _),← sin_sub]
    have z : π*(u n+v n)/128 - π*(u (jump a n)+v (jump a n))/128 =
        π*change a u n/128 + k*(2*π) := by
      unfold change
      rw [show v n = 256*k + v (jump a n) by linarith]
      ring
    unfold u v at z
    rw [z,sin_add_int_mul_two_pi,arcsin_sin (by unfold u at l; linarith)
      (by unfold u at w; linarith)]
    unfold u
    field_simp
  rw [← (s d).2,← NativeHopfTwoSides.invert a ha _ (s d).1]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eq] with n hn en
    exact en ▸ hn
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eq] with n hn en
    rw [en]
    exact hn

theorem bridgeRH (S : Finset ℕ) (d : ℕ) (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (b : ℕ → ℝ) (hb : matched d a b) (g : ℕ → Fin 64)
    (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    controlled (bridge d a (view (threeScale (observed S blockBase)) b g p)) ↔
      RiemannHypothesis := by
  obtain ⟨hf,rate⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  exact (transfer d a ha _ b hf hb g p hp).trans (rate.trans (speed S))

theorem sameOrder (d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℝ) (hb : phase d b) :
    matched d a b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop N] with n hn
  have t : n ≤ jump a n := Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(a n))
  obtain ⟨k,hk⟩ := hN n hn
  obtain ⟨l,hl⟩ := hN _ (hn.trans t)
  refine ⟨k-l,?_⟩
  rw [change,hk,hl,Int.cast_sub]
  ring

#print axioms sameOrder
#print axioms bridgeRH
#print axioms matchPhase
#print axioms support
end
end NativeHopfBridge
