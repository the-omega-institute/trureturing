import NativeHopfSparseTrace
namespace NativeHopfDyadicHits
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfResonance
open NativeHopfPeriodThree NativeHopfSparseTrace Filter
noncomputable section

def sampled (P : ℕ → Prop) (g : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |probe g n| ≤ C*windowRate n

def extend (P : ℕ → Prop) (n : ℕ) := P n ∨ P (2*n)

set_option maxHeartbeats 4000000 in
theorem back (P : ℕ → Prop) (g : ℕ → ℝ)
    (h : controlled (signal g)) (d : controlled (defect g)) (p : sampled P g) :
    sampled (extend P) g := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,d⟩ := d
  obtain ⟨C,hc,p⟩ := p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((h.and d).and p).and rate_contract)
  refine ⟨100*(A+B+C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
      have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have D (j : ℕ) : |defect g (2^j*n)| ≤ B*windowRate n :=
    (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.1.2.trans
      (mul_le_mul_of_nonneg_left (weak j) hb)
  have R (j : ℕ) : |signal g (2^j*n)| ≤ A*windowRate n :=
    (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.1.1.trans
      (mul_le_mul_of_nonneg_left (weak j) ha)
  have a : 0 ≤ A*windowRate n := by unfold windowRate; positivity
  have b : 0 ≤ B*windowRate n := by unfold windowRate; positivity
  have c : 0 ≤ C*windowRate n := by unfold windowRate; positivity
  rintro (u|u)
  · linarith [(hN n hn).1.2 u]
  have t := ((hN (2*n) (by omega)).1.2 u).trans (mul_le_mul_of_nonneg_left
    (show windowRate (2*n) ≤ windowRate n from weak 1) hc)
  have d0 := D 0
  have d1 := D 1
  have d2 := D 2
  have d3 := D 3
  have d4 := D 4
  norm_num [abs_le,probe,defect,← mul_assoc] at t d0 d1 d2 d3 d4 ⊢
  have r := R 0
  have s := R 1
  have v := R 2
  rw [signal,phase n 0 hp] at r
  rw [signal,phase n 1 hp] at s
  rw [signal,phase n 2 hp] at v
  have q : Nat.log 2 n % 3 = 0 ∨ Nat.log 2 n % 3 = 1 ∨ Nat.log 2 n % 3 = 2 := by omega
  rcases q with q | q | q
  · norm_num [q,show (Nat.log 2 n+1)%3 = 1 by omega,
      show (Nat.log 2 n+2)%3 = 2 by omega,abs_le,← mul_assoc] at r s v
    constructor <;> linarith only [r,s,v,d0,d1,d2,d3,d4,t,a,b,c]
  · norm_num [q,show (Nat.log 2 n+1)%3 = 2 by omega,
      show (Nat.log 2 n+2)%3 = 0 by omega,abs_le,← mul_assoc] at r s v
    constructor <;> linarith only [r,s,v,d0,d1,d2,d3,d4,t,a,b,c]
  · norm_num [q,show (Nat.log 2 n+1)%3 = 0 by omega,
      show (Nat.log 2 n+2)%3 = 1 by omega,abs_le,← mul_assoc] at r s v
    constructor <;> linarith only [r,s,v,d0,d1,d2,d3,d4,t,a,b,c]

def visits (P : ℕ → Prop) := ∀ᶠ n in atTop, ∃ j : ℕ, P (2^j*n)

theorem bridge (P : ℕ → Prop) (hp : visits P) : hits (extend (extend P)) := by
  filter_upwards [hp] with n hn
  obtain ⟨j,hj⟩ := hn
  refine ⟨j/3,?_⟩
  rw [show j = j%3 + 3*(j/3) by omega,pow_add,pow_mul,mul_assoc] at hj
  have h : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Or.inl (by simpa [h] using hj))
  · exact Or.inl (Or.inr (by simpa [h] using hj))
  · exact Or.inr (Or.inr (by norm_num [h,← mul_assoc] at hj ⊢; exact hj))

theorem criterion (S : Finset ℕ) (P : ℕ → Prop) (hp : visits P) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (side n) (side n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |obs S n 3 3| ≤ C*windowRate n := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨⟨C,hC,h.mono fun n hn => hn _ _⟩,C,hC,h.mono fun n hn _ => hn 3 3⟩
  rintro ⟨⟨A,ha,h⟩,C,hc,t⟩
  have r : controlled (signal (remainder S)) := by
    refine ⟨A,ha,?_⟩
    filter_upwards [h,boundary S] with n hn e
    change |obs S n (side n) (side n)| ≤ _ at hn
    rw [e] at hn
    unfold signal
    unfold orbit at hn
    convert hn using 2
    ring
  have p : sampled P (remainder S) := by
    refine ⟨C,hc,?_⟩
    filter_upwards [t,boundary S] with n hn e
    intro u
    specialize hn u
    rw [e] at hn
    norm_num [orbit] at hn
    unfold probe
    convert hn using 2
    ring
  have d := eliminate _ (limit S) r
  exact (speed S).mp (propagate _ _ (bridge P hp) d (back _ _ r d (back _ _ r d p)))

def firstBand (n : ℕ) := ∃ k : ℕ, Nat.log 2 n = 3*k^2

theorem logTwo (n j : ℕ) (hn : 0 < n) :
    Nat.log 2 (2^j*n) = Nat.log 2 n+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,Nat.mul_comm 2,
      Nat.log_mul_base (by decide) (by positivity),ih,Nat.add_assoc]

theorem first_visits : visits firstBand := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  let k := Nat.log 2 n + 1
  have h : Nat.log 2 n ≤ 3*k^2 := by unfold k; nlinarith
  exact ⟨3*k^2-Nat.log 2 n,k,by rw [logTwo n _ hn,Nat.add_sub_of_le h]⟩

theorem misses : ¬ hits firstBand := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have e : N ≤ 2^(3*N+1) := by
    have t := Nat.lt_two_pow_self (n := 3*N+1)
    omega
  obtain ⟨j,k,hk⟩ := hN _ e
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,Nat.log_pow (by decide : 1 < 2)] at hk
  omega

theorem first_criterion (S : Finset ℕ) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (side n) (side n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, firstBand n → |obs S n 3 3| ≤ C*windowRate n :=
  criterion S firstBand first_visits

#print axioms first_criterion
#print axioms misses
#print axioms criterion
#print axioms back
end
end NativeHopfDyadicHits
