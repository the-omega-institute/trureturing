import NativeHopfAdjacent
namespace NativeHopfStrideArc
open NativeWords NativeHopfCanonical NativeHopfQuadrature NativeHopfFinitePhase
open NativeHopfBoundary NativeHopfAdjacent Quaternion Real Filter
open scoped Topology
noncomputable section

def spin (J : ℕ) (y : ℕ → ℝ × ℝ) (n : ℕ) :=
  let z := y (2^J*n)
  ((y n).1*z.1 + (y n).2*z.2, (y n).2*z.1 - (y n).1*z.2)

def readArc (d J : ℕ) (y : ℕ → ℝ × ℝ) (n : ℕ) :=
  128*arcsin (((spin J)^[d] y n).2)/π

theorem sparse (d J n : ℕ) (x y : ℕ → ℝ × ℝ)
    (h : ∀ k ≤ d, x (2^(k*J)*n) = y (2^(k*J)*n)) :
    readArc d J x n = readArc d J y n := by
  have aux (r m : ℕ) (t : ∀ k ≤ r, x (2^(k*J)*m) = y (2^(k*J)*m)) :
      (spin J)^[r] x m = (spin J)^[r] y m := by
    induction r generalizing m with
    | zero => simpa using t 0 le_rfl
    | succ r ih =>
      have a := ih m (fun k hk => t k (by omega))
      have b := ih (2^J*m) (fun k hk => by
        rw [← mul_assoc,← pow_add,← Nat.succ_mul]
        exact t _ (by omega))
      simp only [Function.iterate_succ_apply',spin,a,b]
  unfold readArc
  rw [aux d n h]

theorem kill (d : ℕ) (b : ℕ → ℝ) (hb : phase d b) :
    ∀ᶠ n in atTop, ∀ J, ∃ k : ℤ, (gap J)^[d] b n = 256*k := by
  induction d generalizing b with
  | zero => exact hb.mono fun _ h _ => h
  | succ d ih =>
    have h : phase d (delta2 b) := by
      simpa only [phase,Function.iterate_succ_apply] using hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ih _ h)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro J
    let f := (gap J)^[d] b
    have u (r : ℕ) : ∃ k : ℤ, f n - f (2^r*n) = 256*k := by
      induction r with
      | zero => exact ⟨0,by simp⟩
      | succ r hr =>
        obtain ⟨k,hk⟩ := hr
        obtain ⟨l,hl⟩ := hN (2^r*n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) J
        rw [commute,delta2] at hl
        change f (2^r*n) - f (2*(2^r*n)) = 256*l at hl
        refine ⟨k+l,?_⟩
        rw [pow_succ',mul_assoc,Int.cast_add]
        linarith
    rw [Function.iterate_succ_apply']
    exact u J

theorem small (d : ℕ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J, |(gap J)^[d] f n| < ε := by
  induction d generalizing ε with
  | zero => exact (hf.abs.eventually (gt_mem_nhds (by simpa : |(0:ℝ)| < ε))).mono fun _ h _ => h
  | succ d ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ih (ε/2) (by positivity))
    filter_upwards [eventually_ge_atTop N] with n hn
    intro J
    rw [Function.iterate_succ_apply',gap]
    apply (abs_sub _ _).trans_lt
    linarith [hN n hn J,hN (2^J*n) (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) J]

theorem grid (d J n i j w : ℕ) (hi : i ≤ 2*d+1) (hj : j ≤ 2*d+1) (hw : w ≤ 1)
    (x y : ℕ → ℝ × ℝ)
    (h : ∀ a ≤ 3*d+2, ∀ b ≤ 3*d+2, x (2^(a*J+b)*n) = y (2^(a*J+b)*n)) :
    readArc (d+1) (J+w) x (2^(i*J+j)*n) = readArc (d+1) (J+w) y (2^(i*J+j)*n) := by
  apply sparse
  intro k hk
  have t : k*w ≤ k := by simpa using Nat.mul_le_mul_left k hw
  rw [← mul_assoc,← pow_add,show k*(J+w)+(i*J+j)=(i+k)*J+(j+k*w) by ring]
  exact h _ (by omega) _ (by omega)

theorem arcEq (d : ℕ) (f b : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1) :
    ∀ᶠ n in atTop, ∀ J, readArc d J (view f b g p) n = (gap J)^[d] f n := by
  have e (J r : ℕ) : (spin J)^[r] (view f b g p) =
      view ((gap J)^[r] f) ((gap J)^[r] b) g p := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
      funext m
      simp only [spin,view,coordinates _ _ (hp _),← cos_sub,← sin_sub,gap]
      congr 2 <;> ring
  filter_upwards [kill d b hb,small d f hf 64 (by norm_num)] with n h t
  intro J
  obtain ⟨k,hk⟩ := h J
  have l := mul_lt_mul_of_pos_left (abs_lt.mp (t J)).1 pi_pos
  have u := mul_lt_mul_of_pos_left (abs_lt.mp (t J)).2 pi_pos
  simp only [readArc,e,view,hk,coordinates _ _ (hp n)]
  rw [show π*((gap J)^[d] f n+256*k)/128 = π*(gap J)^[d] f n/128 + k*(2*π) by ring,
      sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
  field_simp

theorem strideRH (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (L : ℕ → ℕ) :
    let E := fun J => readArc (d+1) J (view (threeScale (observed S blockBase)) b g p)
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sites (L n) (2*d+1) n (C*windowRate n) (E (L n)) ∧
      sites (L n) (2*d+1) n (C*windowRate n) (E (L n+1)) := by
  dsimp only
  let f := threeScale (observed S blockBase)
  obtain ⟨hf,rate⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have hb' : phase (d+1) b := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k,hk⟩ := hN n hn
    obtain ⟨l,hl⟩ := hN (2*n) (by omega)
    refine ⟨k-l,?_⟩
    rw [Function.iterate_succ_apply',delta2,hk,hl,Int.cast_sub]
    ring
  have eqn := arcEq (d+1) f b hf hb' g p hp
  constructor
  · intro rh
    have cf : controlled f := rate.mpr ((speed S).mpr rh)
    obtain ⟨A,hA,h⟩ := biasBound f cf (d+1)
    obtain ⟨C,hC,c⟩ := cf
    obtain ⟨M,hM⟩ := eventually_atTop.1 eqn
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.and c).and rate_contract)
    refine ⟨A+C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n hn hm
    have weak (k : ℕ) : windowRate (2^k*n) ≤ windowRate n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',mul_assoc]
        have z := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^k)))).2
        have t : 0 ≤ windowRate n := by unfold windowRate; positivity
        linarith
    have u (J k : ℕ) :
        |readArc (d+1) J (view (threeScale (observed S blockBase)) b g p) (2^k*n)| ≤
          (A+C)*windowRate n := by
      obtain ⟨a,r⟩ := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^k)))).1
      rw [hM _ (hm.trans (Nat.le_mul_of_pos_left _ (by positivity))) J]
      have t := a J
      rw [← mul_assoc,← pow_add] at t
      have z := (abs_sub_abs_le_abs_sub _ _).trans t
      linarith [mul_le_mul_of_nonneg_left (weak k) hC,
        mul_le_mul_of_nonneg_left (weak (J+k)) hA]
    exact ⟨fun _ _ _ _ => u _ _,fun _ _ _ _ => u _ _⟩
  · rintro ⟨C,hC,h⟩
    have recoverAll (k : ℕ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
        (t : controlled ((delta2^[k]) f)) : controlled f := by
      induction k generalizing f with
      | zero => exact t
      | succ k ih =>
        rw [Function.iterate_succ_apply] at t
        exact recover _ hf (ih _ (delta_zero _ hf) t)
    apply (speed S).mp
    apply rate.mp
    apply recoverAll (2*d+1) _ hf
    obtain ⟨N,hN⟩ := eventually_atTop.1 eqn
    refine ⟨4^(2*d+1)*C,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop N] with n hn h0
    rw [mul_assoc]
    apply localBound (L n) _ (d+1) (d+1) _ _ _ (by omega)
    · intro i hi j hj
      rw [← hN _ (h0.trans (Nat.le_mul_of_pos_left _ (by positivity)))]
      exact hn.1 i hi j hj
    · intro i hi j hj
      rw [← hN _ (h0.trans (Nat.le_mul_of_pos_left _ (by positivity)))]
      exact hn.2 i hi j hj

#print axioms strideRH
#print axioms grid
#print axioms arcEq
#print axioms sparse
end
end NativeHopfStrideArc
