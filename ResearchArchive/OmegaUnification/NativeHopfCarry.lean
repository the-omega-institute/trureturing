import NativeHopfTwoSides
namespace NativeHopfCarry
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfFixedRH
open NativeHopfAdaptiveRH Filter
open scoped Topology
noncomputable section

def carries (a b : ℕ → ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ n in atTop, (∃ k, 0 < k ∧ P n k) ∧
    ∀ k, P n k → ∃ d, 0 < d ∧ P (2^d*n) k ∧
      ((k = a n ∧ d = b n) ∨ (k = b n ∧ d = a n))

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (valid : carries a b P) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (a n) (b n)) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun n hn => hn _ _⟩
  rintro ⟨C,hC,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((h.and (boundary S)).and valid).and rate_contract)
  have step (a : ℕ) (ha : 0 < a) (n : ℕ) (hn : N ≤ n) :
      4*windowRate (2^a*n) ≤ 3*windowRate n := by
    have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
        have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
        linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ',mul_assoc]
    exact (hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))).2.trans
      (mul_le_mul_of_nonneg_left (weak j) (by norm_num))
  apply (speed S).mp
  apply adaptive _ (limit S)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  obtain ⟨k,hk,hp0⟩ := (hN n hn).1.2.1
  refine ⟨k,hk,?_⟩
  let f := stride k (remainder S)
  have reach (j : ℕ) : ∃ m ≥ n+j, P m k ∧
      |f n-f m| + 4*C*windowRate m ≤ 4*C*windowRate n := by
    induction j with
    | zero => exact ⟨n,le_rfl,hp0,by simp⟩
    | succ j ih =>
      obtain ⟨m,hm,pm,hu⟩ := ih
      have hmn : N ≤ m := by omega
      obtain ⟨⟨⟨t,e⟩,_,next⟩,_⟩ := hN m hmn
      obtain ⟨d,hd,pd,order⟩ := next k pm
      have hgt : m < 2^d*m := by
        simpa using Nat.mul_lt_mul_of_pos_right
          (one_lt_pow₀ (by decide : (1:ℕ)<2) hd.ne') (show 0 < m by omega)
      have he : f m - f (2^d*m) = obs S m (a m) (b m) := by
        rw [e]
        unfold f stride orbit
        rcases order with ⟨r,s⟩ | ⟨r,s⟩
        · rw [r,s,pow_add,mul_assoc]; ring
        · rw [r,s,pow_add,mul_comm (2^a m) (2^b m),mul_assoc]; ring
      change |obs S m (a m) (b m)| ≤ C * windowRate m at t
      rw [← he] at t
      refine ⟨2^d*m,by omega,pd,?_⟩
      linarith [abs_sub_le (f n) (f m) (f (2^d*m)),
        mul_le_mul_of_nonneg_left (step d hd m hmn) hC]
  choose m hm pm hu using reach
  have ht : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_add_left j n).trans (hm j)) tendsto_id
  have hf := NativeHopfTwoSides.vanishes (fun _ => k) _ (limit S)
  have hf' : Tendsto f atTop (𝓝 0) := hf
  have t := ((hf'.comp ht).const_sub (f n)).abs
  rw [sub_zero] at t
  apply le_of_tendsto t
  refine Eventually.of_forall fun j => ?_
  exact (le_add_of_nonneg_right (show 0 ≤ 4*C*windowRate (m j) by
    unfold windowRate; positivity)).trans (hu j)

def left (n : ℕ) := if n % 7 = 1 then 2 else 1
def right (n : ℕ) := if n % 7 = 4 then 2 else 3
def choices (n k : ℕ) := (k = 1 ∧ n % 7 ≠ 1) ∨
  (k = 2 ∧ (n % 7 = 1 ∨ n % 7 = 4))

theorem seven : carries left right choices := by
  apply Eventually.of_forall
  intro n
  constructor
  · by_cases h : n % 7 = 1
    · exact ⟨2,by decide,Or.inr ⟨rfl,Or.inl h⟩⟩
    · exact ⟨1,by decide,Or.inl ⟨rfl,h⟩⟩
  intro k hk
  rcases hk with ⟨rfl,h⟩ | ⟨rfl,h|h⟩
  · by_cases g : n % 7 = 4
    · refine ⟨2,by decide,Or.inl ⟨rfl,?_⟩,Or.inl ?_⟩
      · norm_num; omega
      · simp [left,right,g]
    · refine ⟨3,by decide,Or.inl ⟨rfl,?_⟩,Or.inl ?_⟩
      · norm_num; omega
      · simp [left,right,h,g]
  · refine ⟨3,by decide,Or.inr ⟨rfl,Or.inl ?_⟩,Or.inl ?_⟩
    · norm_num; omega
    · simp [left,right,h]
  · refine ⟨1,by decide,Or.inr ⟨rfl,Or.inl ?_⟩,Or.inr ?_⟩
    · norm_num; omega
    · simp [left,right,h]

theorem example_iff (S : Finset ℕ) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (left n) (right n)) :=
  criterion S left right choices seven

theorem no_common : ¬ ∃ k, ∀ᶠ n in atTop, k = left n ∨ k = right n := by
  rintro ⟨k,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have u := hN (7*N+1) (by omega)
  have v := hN (7*N+2) (by omega)
  have w := hN (7*N+4) (by omega)
  simp [left,right,show (7*N+1)%7 = 1 by omega,show (7*N+2)%7 = 2 by omega,
    show (7*N+4)%7 = 4 by omega] at u v w
  omega

#print axioms no_common
#print axioms example_iff
#print axioms criterion
end
end NativeHopfCarry
