import NativeHopfOdd
namespace NativeHopfBinary
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfOdd
open NativeHopfPeriodThree NativeHopfResonance NativeHopfSparseTrace Filter
open scoped Classical
noncomputable section

def pick (n : ℕ) := if sparseOdd n then 1 else side n

theorem periodic (S : Finset ℕ)
    (h : controlled (fun n => obs S n (pick n) (pick n))) :
    controlled (fun n => obs S n (side n) (side n)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((h.and (boundary S)).and (adjacent S)).and block_valid)
  refine ⟨2*C+1440000,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  have w : 0 ≤ windowRate n := by unfold windowRate; positivity
  by_cases p : sparseOdd n
  · obtain ⟨k,hk⟩ := p.1
    have odd := p.2
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have he : m%2 = 0 := by omega
    have e : Nat.log 2 (m+1) = Nat.log 2 m := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact (Nat.pow_log_le_self 2 (by omega : m ≠ 0)).trans (by omega)
      · have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
        rw [pow_succ'] at t ⊢
        omega
    have r : side (m+1) = 2 := by
      change Nat.log 2 (m+1) = 3*k^2 at hk
      simp [side,hk]
    have u : pick m = 2 := by
      have b : ¬ sparseOdd m := fun q => by have := q.2; omega
      simp only [pick,b,ite_false,side,← e]
      exact r
    obtain ⟨⟨⟨a,b⟩,d⟩,_⟩ := hN m (by omega)
    change |obs S m (pick m) (pick m)| ≤ _ at a
    rw [u,b] at a
    have a0 := d he 0 (by decide)
    have a2 := d he 2 (by decide)
    have a4 := d he 4 (by decide)
    have q : windowRate m ≤ 2*windowRate (m+1) := by
      unfold windowRate
      have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      push_cast
      have l := Real.log_nonneg hm
      have t := Real.log_le_log (by linarith : (0:ℝ)<m) (by linarith : (m:ℝ) ≤ m+1)
      have hm' : (0:ℝ) < m := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right
        (show Real.log (m:ℝ)^2 ≤ Real.log ((m:ℝ)+1)^2 by nlinarith) hm'.le,
        mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log (m:ℝ)))]
    change |obs S (m+1) (side (m+1)) (side (m+1))| ≤ _
    rw [r,(hN (m+1) (by omega)).1.1.2]
    norm_num [orbit,abs_le] at a a0 a2 a4 ⊢
    constructor <;> linarith only [a,a0,a2,a4,q,mul_le_mul_of_nonneg_left q hC]
  · have a := (hN n (by omega)).1.1.1
    simp only [pick,p,ite_false] at a
    linarith [mul_nonneg hC w]

theorem criterion (S : Finset ℕ) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (pick n) (pick n)) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun n hn => hn _ _⟩
  intro h
  have r := periodic S h
  apply (sparse_iff S).mpr
  refine ⟨r,?_⟩
  have sig : controlled (signal (remainder S)) := by
    obtain ⟨C,hC,u⟩ := r
    refine ⟨C,hC,?_⟩
    filter_upwards [u,boundary S] with n hn e
    change |obs S n (side n) (side n)| ≤ _ at hn
    rw [e] at hn
    unfold signal
    unfold orbit at hn
    convert hn using 2
    ring
  obtain ⟨A,ha,t⟩ := h
  obtain ⟨B,hb,d⟩ := eliminate _ (limit S) sig
  obtain ⟨C,hc,s⟩ := sig
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((d.and s).and rate_contract)
  refine ⟨100*(A+B+C),by positivity,?_⟩
  filter_upwards [t,boundary S,eventually_ge_atTop N,eventually_gt_atTop 0] with n hn e hNn hp
  intro p
  have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have t := (hN _ (hNn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
      have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have D (j : ℕ) : |defect (remainder S) (2^j*n)| ≤ B*windowRate n :=
    (hN _ (hNn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.1.trans
      (mul_le_mul_of_nonneg_left (weak j) hb)
  have R (j : ℕ) : |signal (remainder S) (2^j*n)| ≤ C*windowRate n :=
    (hN _ (hNn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.2.trans
      (mul_le_mul_of_nonneg_left (weak j) hc)
  obtain ⟨k,hk⟩ := p.1
  have r0 := R 0
  have r1 := R 1
  rw [signal,phase n 0 hp,show (Nat.log 2 n+0)%3 = 0 by omega] at r0
  rw [signal,phase n 1 hp,show (Nat.log 2 n+1)%3 = 1 by omega] at r1
  have d0 := D 0
  have d1 := D 1
  have d2 := D 2
  have d3 := D 3
  change |obs S n (pick n) (pick n)| ≤ _ at hn
  rw [show pick n = 1 by simp [pick,p],e] at hn
  rw [e]
  norm_num [abs_le,orbit,defect,← mul_assoc] at d0 d1 d2 d3 hn r0 r1 ⊢
  constructor <;> linarith only [d0,d1,d2,d3,hn,r0,r1]

open NativeHopfCoverage

def binarySignal (g : ℕ → ℝ) (n : ℕ) :=
  g n - 2*g (2^pick n*n) + g (2^(pick n+pick n)*n)

theorem evenRay : ∀ᶠ n in atTop, binarySignal (mask 2) n = 0 := by
  filter_upwards [silent 2 (by decide),eventually_ge_atTop 2] with n h hn
  by_cases p : sparseOdd n
  · have off : ¬ ray 2 n := by
      rintro ⟨j,hj⟩
      have t := p.2
      rw [hj] at t
      omega
    simp only [binarySignal,mask,same 2 n _ (by decide) hn,off,ite_false]
    ring
  · simpa only [binarySignal,pick,p,ite_false,signal] using h

theorem contrast : ∃ g : ℕ → ℝ, Tendsto g atTop (nhds 0) ∧
    (∀ᶠ n in atTop, binarySignal g n = 0) ∧ ¬ controlled g :=
  ⟨mask 2,vanishesMask 2,evenRay,escapes 2 (by decide)⟩

#print axioms contrast
#print axioms criterion
#print axioms periodic
end
end NativeHopfBinary
