import NativeHopfBoundary
namespace NativeHopfAdjacent
open NativeWords NativeHopfTruncate NativeHopfFinitePhase NativeHopfBoundary
open NativeHopfCanonical Filter Quaternion
open scoped Topology
noncomputable section

theorem swap (a b k : ℕ) (f : ℕ → ℝ) :
    (gap a)^[k] (gap b f) = gap b ((gap a)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext n
    unfold gap
    rw [mul_left_comm ((2:ℕ)^b) (2^a) n]
    ring

def sites (J p n : ℕ) (B : ℝ) (f : ℕ → ℝ) :=
  ∀ i ≤ p, ∀ j ≤ p, |f (2^(i*J+j)*n)| ≤ B

theorem move (J p n : ℕ) (B : ℝ) (f : ℕ → ℝ) (h : sites J (p+1) n B f)
    (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
    sites J p (2^(u*J+v)*n) B f := by
  intro i hi j hj
  rw [← mul_assoc,← pow_add,show i*J+j+(u*J+v) = (i+u)*J+(j+v) by ring]
  exact h _ (by omega) _ (by omega)

theorem lower (J p n : ℕ) (B : ℝ) (f : ℕ → ℝ) (h : sites J (p+1) n B f)
    (v w : ℕ) (hv : v ≤ 1) (hw : v+w ≤ 1) :
    sites J p (2^v*n) (2*B) (gap (J+w) f) := by
  intro i hi j hj
  have x := move J p n B f h 0 v (by decide) hv i hi j hj
  have y := move J p n B f h 1 (v+w) (by decide) hw i hi j hj
  simp only [zero_mul,zero_add,one_mul] at x y
  rw [gap,mul_left_comm ((2:ℕ)^(J+w)),← mul_assoc ((2:ℕ)^(J+w)),← pow_add,
    show J+w+v=J+(v+w) by omega]
  exact (abs_sub _ _).trans (by linarith)

theorem localBound (J p a b n : ℕ) (B : ℝ) (f : ℕ → ℝ) (e : a+b=p+1)
    (x : sites J p n B ((gap J)^[a] f)) (y : sites J p n B ((gap (J+1))^[b] f)) :
    |(delta2^[p]) f n| ≤ 4^p*B := by
  induction p generalizing a b f n B with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    rcases (show a = 0 ∨ b = 0 by omega) with h|h
    · simpa [h] using x 0 (by omega) 0 (by omega)
    · simpa [h] using y 0 (by omega) 0 (by omega)
  | succ p ih =>
    have z (k m : ℕ) (t : sites J k m B f) : |(delta2^[k]) f m| ≤ 4^k*B := by
      induction k generalizing m with
      | zero => simpa using t 0 le_rfl 0 le_rfl
      | succ k hk =>
        have r := hk _ (move J k m B f t 0 0 (by decide) (by decide))
        have s := hk _ (move J k m B f t 0 1 (by decide) (by decide))
        simp at r s
        rw [Function.iterate_succ_apply',delta2,pow_succ]
        apply (abs_sub _ _).trans
        linarith [abs_nonneg ((delta2^[k]) f m)]
    by_cases ha : a = 0
    · subst a; exact z _ _ x
    by_cases hb : b = 0
    · subst b; exact z _ _ y
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have hB := (abs_nonneg _).trans (y 0 (by omega) 0 (by omega))
    have l := ih (a+1) b n (2*B) (gap (J+1) f) (by omega)
    have r := ih a (b+1) (2*n) (2*B) (gap J f) (by omega)
    rw [swap J (J+1),← Function.iterate_succ_apply] at l
    rw [swap (J+1) J,← Function.iterate_succ_apply] at r
    have expand (g : ℕ → ℝ) (m : ℕ) (t : sites J p m B g) : sites J p m (2*B) g :=
      fun i hi j hj => (t i hi j hj).trans (by linarith)
    have u := l (by simpa using lower J p n B _ x 0 1 (by decide) (by decide))
      (expand _ _ (by simpa using move J p n B _ y 0 0 (by decide) (by decide)))
    have v := r (expand _ _ (by simpa using move J p n B _ x 0 1 (by decide) (by decide)))
      (by simpa using lower J p n B _ y 1 0 (by decide) (by decide))
    have eq : (delta2^[p+1]) f n =
        (delta2^[p]) (gap (J+1) f) n - (delta2^[p]) (gap J f) (2*n) := by
      have h : delta2 = gap 1 := by funext g m; simp [gap,delta2]
      rw [Function.iterate_succ_apply',h,swap 1 (J+1),swap 1 J,gap,gap,gap,
        pow_one,pow_succ,mul_assoc]
      ring
    rw [eq,pow_succ]
    exact (abs_sub _ _).trans (by linarith)

theorem adjacentRH (S : Finset ℕ) (d : ℕ) (b : ℕ → ℝ) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (L : ℕ → ℕ) :
    let E := estimate d (view (threeScale (observed S blockBase)) b g p)
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sites (L n) (2*d+3) n (C*windowRate n) (E (L n)) ∧
      sites (L n) (2*d+3) n (C*windowRate n) (E (L n+1)) := by
  dsimp only
  constructor
  · intro rh
    obtain ⟨A,hA,h⟩ := (biasRH S d b hb g p hp).mp rh
    obtain ⟨C,hC,c⟩ := (speed S).mpr rh
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.and c).and rate_contract)
    refine ⟨A+C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have weak (k : ℕ) : windowRate (2^k*n) ≤ windowRate n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',mul_assoc]
        have z := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^k)))).2
        have t : 0 ≤ windowRate n := by unfold windowRate; positivity
        linarith
    have u (J k : ℕ) :
        |estimate d (view (threeScale (observed S blockBase)) b g p) J (2^k*n)| ≤
          (A+C)*windowRate n := by
      obtain ⟨a,r⟩ := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^k)))).1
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
    apply recoverAll (2*d+3) _ (limit S)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (exactPrime S d b hb g p hp)
    refine ⟨4^(2*d+3)*C,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop N] with n hn h0
    rw [mul_assoc]
    apply localBound (L n) _ (d+2) (d+2) _ _ _ (by omega)
    · intro i hi j hj
      rw [← hN _ (h0.trans (Nat.le_mul_of_pos_left _ (by positivity)))]
      exact hn.1 i hi j hj
    · intro i hi j hj
      rw [← hN _ (h0.trans (Nat.le_mul_of_pos_left _ (by positivity)))]
      exact hn.2 i hi j hj

#print axioms adjacentRH
#print axioms localBound
end
end NativeHopfAdjacent
