import NativeHopfResonance
namespace NativeHopfSparseTrace
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfResonance
open NativeHopfPeriodThree Filter
noncomputable section

def hits (P : ℕ → Prop) : Prop :=
  ∀ᶠ n in atTop, ∃ j : ℕ, P (8^j*n)

def probe (g : ℕ → ℝ) (n : ℕ) := g n - 2*g (8*n) + g (64*n)

theorem propagate (g : ℕ → ℝ) (P : ℕ → Prop) (hp : hits P)
    (hd : controlled (defect g))
    (hs : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, P n → |probe g n| ≤ D * windowRate n) :
    controlled g := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨D,hD,t⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.and t).and rate_contract)
  let K := 7*C + 4*D
  have hk : 0 ≤ K := by unfold K; positivity
  have b (j : ℕ) (n : ℕ) (hn : N ≤ n) (p : P (8^j*n)) :
      |g n| ≤ K*windowRate n := by
    induction j generalizing n <;> (
      have r := shrink N (fun m hm => (hN m hm).2) n hn
      have d := (hN n hn).1.1
      have v : 0 ≤ C*windowRate n := by unfold windowRate; positivity
      have w : 0 ≤ D*windowRate n := by unfold windowRate; positivity
      unfold defect at d)
    case zero =>
      simp only [pow_zero,one_mul] at p
      have u := (hN n hn).1.2 p
      have e := (hN (8*n) (by omega)).1.1
      unfold defect at e
      rw [show 8*(8*n) = 64*n by ring] at e
      unfold probe at u
      unfold K
      rw [abs_le] at d u e ⊢
      constructor <;> linarith only [d,u,e,v,mul_le_mul_of_nonneg_left r hC]
    case succ j ih =>
      rw [pow_succ,mul_assoc] at p
      have u := ih (8*n) (by omega) p
      rw [abs_le] at d u ⊢
      have a := mul_le_mul_of_nonneg_left r hk
      unfold K at a u ⊢
      constructor <;> linarith only [d,u,a,v,w]
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_ge_atTop N,hp] with n hn h
  obtain ⟨j,p⟩ := h
  exact b j n hn p

theorem criterion (S : Finset ℕ) (P : ℕ → Prop) (hp : hits P) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (side n) (side n)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, P n → |obs S n 3 3| ≤ D * windowRate n := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨⟨C,hC,h.mono fun n hn => hn _ _⟩,C,hC,h.mono fun n hn _ => hn 3 3⟩
  rintro ⟨⟨C,hC,h⟩,D,hD,t⟩
  apply (speed S).mp
  apply propagate _ P hp
  · apply eliminate _ (limit S)
    refine ⟨C,hC,?_⟩
    filter_upwards [h,boundary S] with n hn e
    change |obs S n (side n) (side n)| ≤ _ at hn
    rw [e] at hn
    unfold signal
    unfold orbit at hn
    convert hn using 2
    ring
  · refine ⟨D,hD,?_⟩
    filter_upwards [t,boundary S] with n hn e
    intro p
    specialize hn p
    rw [e] at hn
    norm_num [orbit] at hn
    unfold probe
    convert hn using 2
    ring

def squares (n : ℕ) := ∃ k : ℕ, Nat.log 8 n = k^2

theorem logShift (n j : ℕ) (hn : 0 < n) :
    Nat.log 8 (8^j*n) = Nat.log 8 n+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,Nat.mul_comm 8,
      Nat.log_mul_base (by decide) (by positivity),ih,Nat.add_assoc]

theorem square_hits : hits squares := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  let k := Nat.log 8 n + 1
  have h : Nat.log 8 n ≤ k^2 := by unfold k; nlinarith
  exact ⟨k^2-Nat.log 8 n,k,by rw [logShift n _ hn,Nat.add_sub_of_le h]⟩

theorem gaps (n L : ℕ) (hn : 0 < n) :
    ∃ j ≥ L, ∀ r ≤ L, ¬ squares (8^(j+r)*n) := by
  let k := Nat.log 8 n + L + 1
  have hk : Nat.log 8 n + L ≤ k^2 := by unfold k; nlinarith
  refine ⟨k^2+1-Nat.log 8 n,by omega,?_⟩
  rintro r hr ⟨m,hm⟩
  rw [logShift n _ hn] at hm
  have lo : k^2 < m^2 := by omega
  have hi : m^2 < (k+1)^2 := by
    have h : L < k := by unfold k; omega
    have t : m^2 = k^2+1+r := by omega
    nlinarith
  by_cases a : m ≤ k
  · exact (not_lt_of_ge (Nat.pow_le_pow_left a 2)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (show k+1 ≤ m by omega) 2)) hi

theorem square_criterion (S : Finset ℕ) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (side n) (side n)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, squares n → |obs S n 3 3| ≤ D * windowRate n :=
  criterion S squares square_hits

#print axioms gaps
#print axioms square_criterion
#print axioms criterion
#print axioms square_hits
#print axioms propagate
end
end NativeHopfSparseTrace
