import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Greedy integer quantization for the constructed model in
`recovery-variation-pro-20261121.txt`, equation (17). -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace IntegerLogQuantization

open Classical in
/-- The logarithmic mass of the positive integer support through the integer cutoff `m`. -/
def logSumThrough (S : Set ℤ) (m : ℤ) : ℝ :=
  ∑ z ∈ Finset.Icc (0 : ℤ) m with z ∈ S, Real.log (z : ℝ)

open Classical in
/-- Advancing the cutoff adds exactly the logarithm of the new integer if it is in `S`. -/
theorem logSumThrough_add_one (S : Set ℤ) {m : ℤ} (hm : 0 ≤ m + 1) :
    logSumThrough S (m + 1) = logSumThrough S m +
      (if m + 1 ∈ S then Real.log ((m + 1 : ℤ) : ℝ) else 0) := by
  have hfresh : m + 1 ∉ (Finset.Icc (0 : ℤ) m).filter (· ∈ S) := by
    intro hz
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    omega
  unfold logSumThrough
  rw [← Finset.insert_Icc_right_eq_Icc_add_one hm, Finset.filter_insert]
  by_cases hz : m + 1 ∈ S
  · simp only [ite_eq_left hz, Finset.sum_insert hfresh, add_comm]
  · simp only [ite_eq_right hz, add_zero]

private abbrev accepts (f : ℝ → ℝ) (N n : ℕ) (previous : ℝ) : Prop :=
  N < n ∧ Real.log (n : ℝ) ≤ f (n : ℝ) - previous

open Classical in
/-- Start with zero mass through `N` and scan each subsequent integer once. -/
private def greedyTotal (f : ℝ → ℝ) (N : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 fun n previous =>
    previous + (if accepts f N (n + 1) previous then Real.log ((n + 1 : ℕ) : ℝ) else 0)

open Classical in
private theorem greedyTotal_succ (f : ℝ → ℝ) (N n : ℕ) :
    greedyTotal f N (n + 1) = greedyTotal f N n +
      (if accepts f N (n + 1) (greedyTotal f N n) then Real.log ((n + 1 : ℕ) : ℝ) else 0) :=
  rfl

private theorem greedyTotal_eq_zero (f : ℝ → ℝ) {N n : ℕ} (hn : n ≤ N) :
    greedyTotal f N n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hreject : ¬ accepts f N (n + 1) (greedyTotal f N n) :=
      fun h => (not_lt_of_ge hn) h.1
    rw [greedyTotal_succ, ite_eq_right hreject, add_zero]
    exact ih ((Nat.le_succ n).trans hn)

private def greedySupport (f : ℝ → ℝ) (N : ℕ) : Set ℤ :=
  {z | 0 < z ∧ accepts f N z.toNat (greedyTotal f N (z.toNat - 1))}

private theorem mem_greedySupport_succ (f : ℝ → ℝ) (N n : ℕ) :
    ((n + 1 : ℕ) : ℤ) ∈ greedySupport f N ↔
      accepts f N (n + 1) (greedyTotal f N n) := by
  have hpos : 0 < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
  change (0 < ((n + 1 : ℕ) : ℤ) ∧
    accepts f N (Int.toNat ((n + 1 : ℕ) : ℤ))
      (greedyTotal f N (Int.toNat ((n + 1 : ℕ) : ℤ) - 1))) ↔ _
  simp only [Int.toNat_natCast, Nat.add_sub_cancel, hpos, true_and]

/-- Extending the integer cutoff inserts exactly the new endpoint when it is accepted. -/
private theorem greedyTotal_eq_sum (f : ℝ → ℝ) (N n : ℕ) :
    greedyTotal f N n = logSumThrough (greedySupport f N) (n : ℤ) := by
  induction n with
  | zero =>
    have hzero : (0 : ℤ) ∉ greedySupport f N := by simp [greedySupport]
    simp [greedyTotal, logSumThrough, Finset.filter_singleton, hzero]
  | succ n ih =>
    have hnext := logSumThrough_add_one (greedySupport f N) (m := (n : ℤ)) (by omega)
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [← hcast] at hnext
    rw [greedyTotal_succ, hnext]
    by_cases ha : accepts f N (n + 1) (greedyTotal f N n)
    · have hz := (mem_greedySupport_succ f N n).2 ha
      rw [ite_eq_left ha, ite_eq_left hz, ih, Int.cast_natCast]
    · have hz : ((n + 1 : ℕ) : ℤ) ∉ greedySupport f N :=
        fun h => ha ((mem_greedySupport_succ f N n).1 h)
      rw [ite_eq_right ha, ite_eq_right hz, ih]

/-- Nonnegative increments encode monotonicity on `[A, ∞)`. One fixed subset of
positive integers approximates `f` at every sufficiently large real argument. -/
theorem exists_integer_log_quantization (f : ℝ → ℝ) {A L : ℝ} (hA : 0 < A)
    (hf : ∀ ⦃x : ℝ⦄, A ≤ x → 0 ≤ f x)
    (hinc : ∀ ⦃x y : ℝ⦄, A ≤ x → x ≤ y →
      0 ≤ f y - f x ∧ f y - f x ≤ L * (y - x)) :
    ∃ S : Set ℤ, (∀ z ∈ S, 1 < z) ∧ ∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x →
      0 ≤ f x - logSumThrough S ⌊x⌋ ∧ f x - logSumThrough S ⌊x⌋ ≤ Real.log x + L := by
  have hL : 0 ≤ L := by
    have hle : A ≤ A + 1 := by linarith
    obtain ⟨hlo, hhi⟩ := hinc (le_refl A) hle
    rw [show A + 1 - A = 1 by ring, mul_one] at hhi
    exact hlo.trans hhi
  obtain ⟨N, hN⟩ := exists_nat_gt (max A (Real.exp (L + 1)))
  have hAN : A ≤ (N : ℝ) := (le_max_left A _).trans hN.le
  have htail {n : ℕ} (hn : N ≤ n) : A ≤ (n : ℝ) :=
    hAN.trans (by exact_mod_cast hn)
  have hlarge {n : ℕ} (hn : N ≤ n) : L + 1 < Real.log (n : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (hA.trans_le (htail hn))).2
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ((le_max_right A _).trans_lt hN).trans_le hNn
  have hsucc_le (n : ℕ) : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ n
  have hunit {n : ℕ} (hn : N ≤ n) :
      0 ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) ≤ L := by
    have hwidth : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simpa only [hwidth, mul_one] using hinc (htail hn) (hsucc_le n)
  let D (n : ℕ) := f (n : ℝ) - greedyTotal f N n
  have haccept {n : ℕ} (ha : accepts f N (n + 1) (greedyTotal f N n)) :
      D (n + 1) = D n + (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) -
        Real.log ((n + 1 : ℕ) : ℝ) := by
    simp only [D, greedyTotal_succ, ite_eq_left ha]
    ring
  have hreject {n : ℕ} (hn : N ≤ n) (hr : ¬ accepts f N (n + 1) (greedyTotal f N n)) :
      D (n + 1) < Real.log ((n + 1 : ℕ) : ℝ) := by
    have hshort : f ((n + 1 : ℕ) : ℝ) - greedyTotal f N n < Real.log ((n + 1 : ℕ) : ℝ) :=
      lt_of_not_ge fun h => hr ⟨Nat.lt_add_one_iff.mpr hn, h⟩
    simpa only [D, greedyTotal_succ, ite_eq_right hr, add_zero] using hshort
  have hnonneg : ∀ n : ℕ, N ≤ n → 0 ≤ D n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      dsimp only [D]
      rw [greedyTotal_eq_zero f (N := N) (n := N) le_rfl, sub_zero]
      exact hf hAN
    | succ n hn ih =>
      by_cases ha : accepts f N (n + 1) (greedyTotal f N n)
      · simp only [D, greedyTotal_succ, ite_eq_left ha]
        linarith only [ha.2]
      · dsimp only [D] at ih
        simp only [D, greedyTotal_succ, ite_eq_right ha, add_zero]
        linarith only [ih, (hunit hn).1]
  have hdrop {n : ℕ} (hn : N ≤ n) (hout : ¬ D (n + 1) < Real.log ((n + 1 : ℕ) : ℝ)) :
      D (n + 1) < D n - 1 := by
    have ha : accepts f N (n + 1) (greedyTotal f N n) := by
      by_contra hr
      exact hout (hreject hn hr)
    linarith only [haccept ha, (hunit hn).2, hlarge (hn.trans (Nat.le_succ n))]
  -- Staying outside for k steps would cost at least k units of the initial deficit.
  have hentry : ∃ m : ℕ, N ≤ m ∧ D m < Real.log (m : ℝ) := by
    by_contra hnone
    have hbound (k : ℕ) : D (N + k) ≤ D N - (k : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hout : ¬ D (N + k + 1) < Real.log ((N + k + 1 : ℕ) : ℝ) :=
          fun h => hnone ⟨N + k + 1, by omega, h⟩
        have hdec := hdrop (n := N + k) (by omega) hout
        change D (N + k + 1) ≤ D N - ((k + 1 : ℕ) : ℝ)
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [ih, hdec]
    obtain ⟨k, hk⟩ := exists_nat_gt (D N)
    have hge := hnonneg (N + k) (by omega)
    linarith only [hbound k, hge, hk]
  obtain ⟨m, hm, hDm⟩ := hentry
  have hstay : ∀ n : ℕ, m ≤ n → D n < Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hDm
    | succ n hn ih =>
      have hNn := hm.trans hn
      by_cases ha : accepts f N (n + 1) (greedyTotal f N n)
      · have hlog := Real.log_le_log (hA.trans_le (htail hNn)) (hsucc_le n)
        linarith only [haccept ha, ih, (hunit hNn).2, hlog, hlarge (hNn.trans (Nat.le_succ n))]
      · exact hreject hNn ha
  have hmpos : 0 < (m : ℝ) := hA.trans_le (htail hm)
  refine ⟨greedySupport f N, ?_, (m : ℝ), hmpos, ?_⟩
  · intro z hz
    change 0 < z ∧ accepts f N z.toNat (greedyTotal f N (z.toNat - 1)) at hz
    have hNpos : 0 < N := by exact_mod_cast (hA.trans_le hAN)
    have hzN : N < z.toNat := hz.2.1
    have hzcast : (N : ℤ) < (z.toNat : ℤ) := by exact_mod_cast hzN
    rw [Int.toNat_of_nonneg hz.1.le] at hzcast
    omega
  · intro x hx
    have hx0 : 0 ≤ x := (hmpos.trans_le hx).le
    have hmfloor : m ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hfloorA : A ≤ (⌊x⌋₊ : ℝ) := htail (hm.trans hmfloor)
    obtain ⟨hlo, hhi⟩ := hinc hfloorA hfloor
    have hwidth : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith only [Nat.lt_floor_add_one x]
    have hLip : f x - f (⌊x⌋₊ : ℝ) ≤ L :=
      hhi.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hwidth hL)
    have hlog := Real.log_le_log (hA.trans_le hfloorA) hfloor
    have hd0 := hnonneg ⌊x⌋₊ (hm.trans hmfloor)
    have hdlog := hstay ⌊x⌋₊ hmfloor
    rw [← Int.natCast_floor_eq_floor hx0, ← greedyTotal_eq_sum f N ⌊x⌋₊]
    dsimp only [D] at hd0 hdlog
    constructor
    · linarith only [hd0, hlo]
    · linarith only [hdlog, hlog, hLip]

end IntegerLogQuantization

run_cmd do
  for name in [``IntegerLogQuantization.logSumThrough_add_one,
      ``IntegerLogQuantization.exists_integer_log_quantization] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom for {name}: {axiomName}"
    Lean.logInfo m!"{name} depends on axioms: {axioms}"
