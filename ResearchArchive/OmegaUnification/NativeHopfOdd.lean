import NativeHopfCoverage
namespace NativeHopfOdd
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfSparseTrace
open NativeHopfDyadicHits Filter Real Finset
noncomputable section

theorem step (S : Finset ℕ) (c : ℝ) (n k : ℕ) (hn : 4 ≤ n)
    (hl : 1 ≤ log n) (hk : n ≤ 2*k) (hu : k+1 ≤ n^2) :
    |centered (squareMass S) c (k+1) - centered (squareMass S) c k| ≤
      24 * (log n / n) := by
  have hp : 0 < k := by omega
  have pk : (0:ℝ) < k := by positivity
  have pn : (0:ℝ) < n := by positivity
  have h₁ : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
  have h₂ : (k:ℝ)+1 ≤ (n:ℝ)^2 := by exact_mod_cast hu
  have l := log_le_log (by positivity) h₂
  rw [log_pow] at l
  norm_num at l
  have u := interval_mass S k hp
  have v : 0 ≤ ∑ i ∈ Ioc (k^2) ((k+1)^2), primeMass S i :=
    sum_nonneg fun i _ => (mass_bounds S i).1
  have b : 2 / (k:ℝ) ≤ 24 * (log n / n) := by
    field_simp
    nlinarith
  have a : 6 * log (k+1:ℝ) / k ≤ 24 * (log n / n) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ log n)]
  have r := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
  rw [log_div (by positivity) (by positivity),add_div,div_self pk.ne'] at r
  have m := log_le_log pk (show (k:ℝ) ≤ k+1 by linarith)
  have e : squareMass S (k+1) = squareMass S k +
      ∑ i ∈ Ioc (k^2) ((k+1)^2), primeMass S i := by
    unfold squareMass
    rw [sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_left (Nat.le_succ _) 2)]
  unfold centered
  rw [e,Nat.cast_add,Nat.cast_one,abs_le]
  rw [div_eq_mul_inv (2:ℝ)] at b
  rw [one_div] at r
  constructor <;> linarith

theorem slide (S : Finset ℕ) (c : ℝ) (n h d : ℕ) (hn : 4 ≤ n)
    (hl : 1 ≤ log n) (hp : 0 < h) (hh : h^2 ≤ n) (hd : d ≤ n) :
    |symmetricMean (centered (squareMass S) c) (n+d) h -
      symmetricMean (centered (squareMass S) c) n h| ≤ d * (24*(log n/n)) := by
  let F := centered (squareMass S) c
  have e : 2*h ≤ n := by nlinarith
  have u (k : ℕ) (hk : n ≤ 2*k) (hu : k ≤ 2*n) :
      |F (k+d)-F k| ≤ d * (24*(log n/n)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have a := step S c n (k+d) hn hl (by omega) (by nlinarith)
      rw [← Nat.add_assoc,Nat.cast_succ]
      exact (abs_sub_le _ (F (k+d)) _).trans (by
        rw [add_mul,one_mul,add_comm]
        exact add_le_add (ih (by omega)) a)
  have t := mean_bound (fun k => F (k+d)-F k) n h (d * (24*(log n/n))) hp
    (fun i hi j hj => by
      have a := mem_range.mp hi
      have b := mem_range.mp hj
      exact u _ (by omega) (by omega))
  have eq (i : ℕ) (hi : i ∈ range h) (j : ℕ) (hj : j ∈ range h) :
      n+d+i-j = n+i-j+d := by
    have a := mem_range.mp hj
    omega
  unfold symmetricMean at *
  simp only [sum_sub_distrib] at t
  rw [← sub_div]
  have q : (∑ i ∈ range h, ∑ j ∈ range h, F (n+d+i-j)) =
      ∑ i ∈ range h, ∑ j ∈ range h, F (n+i-j+d) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => congrArg F (eq i hi j hj)
  unfold F at q
  rw [q]
  exact t

theorem sameBlock (n j : ℕ) (hn : 0 < n) (he : n%2 = 0)
    (hb : n < 2*blockBase n) :
    blockBase (2^j*(n+1)) = blockBase (2^j*n) := by
  have e : Nat.log 2 (n+1) = Nat.log 2 n := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact (Nat.pow_log_le_self 2 hn.ne').trans (by omega)
    · unfold blockBase at hb
      rw [pow_succ']
      omega
  unfold blockBase
  rw [logTwo _ _ (by omega),logTwo n _ hn,e]

theorem compareRate (n m : ℕ) (hn : 4 ≤ n) (hl : 1 ≤ log n)
    (h : n ≤ m) (u : m ≤ n^2) :
    log m / m ≤ 2*windowRate n ∧ windowRate m ≤ 4*windowRate n := by
  have p : (0:ℝ) < n := by positivity
  have q : (n:ℝ) ≤ m := by exact_mod_cast h
  have r := log_le_log (p.trans_le q) (show (m:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast u)
  rw [log_pow] at r
  norm_num at r
  have a := log_le_log p q
  have t : (0:ℝ) < m := p.trans_le q
  unfold windowRate
  constructor
  · apply (div_le_div_of_nonneg_left (by linarith : 0 ≤ log m) p q).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) p.le
  · apply (div_le_div_of_nonneg_left (sq_nonneg _) p q).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) p.le

theorem adjacent (S : Finset ℕ) :
    ∀ᶠ n in atTop, n%2 = 0 → ∀ j : ℕ, j ≤ 6 →
      |remainder S (2^j*(n+1)) - remainder S (2^j*n)| ≤ 180000*windowRate n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((gap_bound S blockBase (primeCenter S)
    block_valid).and block_valid)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 128,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hn h128 hl
  change 1 ≤ log n at hl
  intro he j hj
  let m := 2^j*n
  have hj' : 2^j ≤ (64:ℕ) := Nat.pow_le_pow_right (by decide) hj
  have hm : n ≤ m := Nat.le_mul_of_pos_left n (by positivity)
  have hu : m+2^j ≤ n^2 := by
    unfold m
    nlinarith
  have eq := sameBlock n j (by omega) he (hN n hn).2.2.2
  rw [mul_add,mul_one] at eq ⊢
  change |remainder S (m+2^j)-remainder S m| ≤ _
  obtain ⟨a,hp,hq,_⟩ := hN m (by omega)
  have le : m ≤ m+2^j := Nat.le_add_right _ _
  have b := (hN (m+2^j) (hn.trans (hm.trans le))).1
  have u := compareRate n m (by omega) hl hm (le.trans hu)
  have v := compareRate n (m+2^j) (by omega) hl (hm.trans le) hu
  have t := slide S (primeCenter S) m (Nat.sqrt (blockBase m)) (2^j)
    (by omega) (hl.trans (log_le_log (by positivity) (by exact_mod_cast hm)))
    (Nat.sqrt_pos.mpr hp) ((Nat.sqrt_le' _).trans hq) (by omega)
  have d : ((2^j:ℕ):ℝ) ≤ 64 := by exact_mod_cast hj'
  have r := mul_le_mul d (mul_le_mul_of_nonneg_left u.1 (by norm_num : (0:ℝ) ≤ 24))
    (mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
      (by positivity))) (by norm_num)
  unfold primeAverage at a b
  change blockBase (m+2^j) = blockBase m at eq
  rw [eq] at b
  unfold remainder
  rw [abs_le] at a b t ⊢
  have p : 0 ≤ windowRate n := by unfold windowRate; positivity
  constructor <;> linarith only [a,b,t,r,u.1,v.1,p]

theorem liftOdd (S : Finset ℕ) (P : ℕ → Prop)
    (stable : ∀ n, n%2 = 0 → P n → P (n+1))
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n ∧ n%2 = 1 →
      |obs S n 3 3| ≤ C*windowRate n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, P n → |obs S n 3 3| ≤ D*windowRate n := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (boundary S))
  refine ⟨4*C+720000,by positivity,?_⟩
  filter_upwards [adjacent S,eventually_ge_atTop N,eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n e hn hn4 hl
  intro p
  have w : 0 ≤ windowRate n := by unfold windowRate; positivity
  have u := mul_nonneg hC w
  by_cases he : n%2 = 1
  · linarith [(hN n hn).1 ⟨p,he⟩]
  have ev : n%2 = 0 := by omega
  have a := e ev 0 (by decide)
  have b := e ev 3 (by decide)
  have c := e ev 6 (by decide)
  have r := (compareRate n (n+1) hn4 hl (by omega) (by nlinarith)).2
  have t := ((hN (n+1) (by omega)).1 ⟨stable n ev p,by omega⟩).trans
    (mul_le_mul_of_nonneg_left r hC)
  rw [(hN (n+1) (by omega)).2] at t
  rw [(hN n hn).2]
  norm_num [orbit,abs_le] at a b c t ⊢
  constructor <;> linarith only [a,b,c,t]

theorem odd_iff (S : Finset ℕ) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, n%2 = 1 →
      |obs S n 3 3| ≤ C*windowRate n := by
  constructor
  · intro rh
    obtain ⟨C,hC,t⟩ := uniform S rh
    exact ⟨C,hC,t.mono fun n hn _ => hn 3 3⟩
  intro h
  apply (NativeHopfFixedRH.fixed S 3 3 (by decide) (by decide)).mpr
  simpa [controlled] using (liftOdd S (fun _ => True) (by simp) (by simpa using h))

def sparseOdd (n : ℕ) := firstBand n ∧ n%2 = 1

theorem sparse_iff (S : Finset ℕ) :
    RiemannHypothesis ↔
    controlled (fun n => obs S n (NativeHopfPeriodThree.side n) (NativeHopfPeriodThree.side n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, sparseOdd n → |obs S n 3 3| ≤ C*windowRate n := by
  rw [first_criterion S]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,h.mono fun n hn p => hn p.1⟩
  apply liftOdd S firstBand
  intro n he h
  by_cases hn : n = 0
  · subst n
    exact ⟨0,by decide⟩
  have e : Nat.log 2 (n+1) = Nat.log 2 n := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact (Nat.pow_log_le_self 2 hn).trans (by omega)
    · have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      rw [pow_succ'] at t ⊢
      omega
  unfold firstBand at *
  rw [e]
  exact h

theorem fails_general : ¬ ∀ g : ℕ → ℝ, Tendsto g atTop (nhds 0) →
    controlled (NativeHopfResonance.signal g) → sampled sparseOdd g → controlled g := by
  rw [← NativeHopfCoverage.universal]
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨j,_,p⟩ := hN (2*N) (by omega)
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at p
  omega

#print axioms sparse_iff
#print axioms fails_general
#print axioms odd_iff
#print axioms adjacent
#print axioms sameBlock
#print axioms slide
#print axioms step
end
end NativeHopfOdd
