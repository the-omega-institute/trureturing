/- GID: D5/S3/Algebra/CayleyDicksonNullity/PairNullity
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/PairNullity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed form, support, distribution and sum of the nullity integer of two indices. -/

/-
admission_basis: escape-witness
Indep, nu, digitXor, initialRun: definitions. Their consumers are the statements of this module and
  the rank, zero-divisor, singular-value and matrix modules of the same directory.
nu_symm: content, by induction on the level.  Consumers: `sum_nu`, PlaneSigns, TwoTermRank.
nu_opposite: content.  escape_witness: the bound of the next entry.  It is the case of opposite
  halves used by PlaneSigns and ZeroDivisors.
card_indep: bind-only, the number of off-diagonal pairs of nonzero indices.  Consumers:
  `nu_distribution`, `sum_nu`, ZeroDivisors.
nu_recursion: content.  escape_witness: the bound `2 * nu (n+2) a b + 4 ≤ 2^(n+2)`, proved together
  with the vanishing on dependent pairs, which makes the truncated subtraction exact.
nu_closed_form: content.  escape_witness: complementing every digit parity in the weighted sum is
  the map `v ↦ 2^n - 4 - 2 v`, and the least independent residue level is stable under halving.
nu_ne_zero_iff: content.  escape_witness: the highest separating digit is the last crossing step,
  and the steps above it only double the value.
nu_distribution: content.  escape_witness: the count of ordered pairs with a given value satisfies a
  two-branch recursion whose solution depends on the initial run length alone.
sum_nu: content.  escape_witness: the ordered total satisfies a linear recursion in which the
  contributions of the lower level from equal and from opposite halves cancel.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# The nullity integer of a pair of binary indices

For `a, b < 2^n` the natural number `nu n a b` is defined by halving: indices in the same half
double the value of the lower level, and indices in opposite halves subtract twice that value from
`2^(n-1) - 4`, provided their residues are independent over the field with two elements.  The module
determines `nu` completely: closed form, support, distribution of values and total.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.PairNullity

/-- Two indices are independent when they are distinct and both nonzero.  Equivalently, their binary
digit vectors are linearly independent over the field with two elements. -/
def Indep (a b : ℕ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

instance (a b : ℕ) : Decidable (Indep a b) := by unfold Indep; infer_instance

/-- The nullity integer at level `n`.  Put `h = 2^(n-1)`, `i = a mod h` and `j = b mod h`.  Indices
in the same half of `[0, 2h)` give twice the value of `(i, j)` at level `n - 1`.  Indices in
opposite halves give `h - 4` minus twice that value if `i, j` are independent, and zero otherwise.
By `nu_recursion` the subtraction is exact. -/
def nu : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    if a < 2 ^ n ↔ b < 2 ^ n then 2 * nu n (a % 2 ^ n) (b % 2 ^ n)
    else if Indep (a % 2 ^ n) (b % 2 ^ n) then 2 ^ n - 4 - 2 * nu n (a % 2 ^ n) (b % 2 ^ n)
    else 0

variable {n : ℕ}

private theorem half_facts {i : ℕ} (hi : i < 2 ^ n) :
    (2 ^ n + i) % 2 ^ n = i ∧ i % 2 ^ n = i ∧ ¬ (2 ^ n + i < 2 ^ n) := by
  refine ⟨?_, Nat.mod_eq_of_lt hi, by omega⟩
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]

private theorem nu_bound (n a b : ℕ) : 2 * nu (n + 2) a b + 4 ≤ 2 ^ (n + 2) := by
  induction n generalizing a b with
  | zero =>
    simp [nu]
  | succ n ih =>
    have := ih (a % 2 ^ (n + 2)) (b % 2 ^ (n + 2))
    rw [nu]
    have e : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
    split_ifs <;> omega

private theorem nu_dep (n a b : ℕ) (h : ¬ Indep a b) : nu n a b = 0 := by
  have hz : ∀ n a b : ℕ, (a = 0 ∨ b = 0) ∨ a = b → nu n a b = 0 := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro a b h
      have h' : (a % 2 ^ n = 0 ∨ b % 2 ^ n = 0) ∨ a % 2 ^ n = b % 2 ^ n := by
        rcases h with (h | h) | h <;> simp [h]
      have h'' : ¬ Indep (a % 2 ^ n) (b % 2 ^ n) := by unfold Indep; tauto
      rw [nu, ih _ _ h']; simp [h'']
  apply hz; unfold Indep at h; tauto

private theorem nu_ll {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    nu (n + 1) i j = 2 * nu n i j := by
  simp [nu, hi, hj, Nat.mod_eq_of_lt]
private theorem nu_hh {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    nu (n + 1) (2 ^ n + i) (2 ^ n + j) = 2 * nu n i j := by
  simp [nu, half_facts hi, half_facts hj]
private theorem nu_lh {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    nu (n + 1) i (2 ^ n + j) = if Indep i j then 2 ^ n - 4 - 2 * nu n i j else 0 := by
  simp [nu, hi, half_facts hi, half_facts hj]
private theorem nu_hl {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    nu (n + 1) (2 ^ n + i) j = if Indep i j then 2 ^ n - 4 - 2 * nu n i j else 0 := by
  simp [nu, hj, half_facts hi, half_facts hj]

private theorem Indep.symm {a b : ℕ} (h : Indep a b) : Indep b a := ⟨h.2.1, h.1, h.2.2.symm⟩
private theorem indep_comm {a b : ℕ} : Indep a b ↔ Indep b a := ⟨.symm, .symm⟩

/-- The value does not depend on the order of the two indices. -/
theorem nu_symm (n a b : ℕ) : nu n a b = nu n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [nu, nu, ih (a % 2 ^ n)]
    simp only [indep_comm (a := a % 2 ^ n), Iff.comm (a := a < 2 ^ n)]

private theorem Indep.two_le {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (h : Indep i j) :
    ∃ m, n = m + 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases n with _ | _ | m
  · omega
  · omega
  · exact ⟨m, rfl⟩

/-- The value for an index `i` of the lower half and an index `2^n + j` of the upper half.  For
independent residues the recursion is written without a subtraction. -/
theorem nu_opposite {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (Indep i j → nu (n + 1) i (2 ^ n + j) + 4 + 2 * nu n i j = 2 ^ n) ∧
    (¬ Indep i j → nu (n + 1) i (2 ^ n + j) = 0) := by
  refine ⟨fun h => ?_, fun h => by rw [nu_lh hi hj, ite_eq_right h]⟩
  obtain ⟨m, rfl⟩ := h.two_le hi hj
  rw [nu_lh hi hj, ite_eq_left h]
  have := nu_bound m i j
  omega

private theorem mod_half (n a : ℕ) :
    (a % 2 ^ (n + 1) < 2 ^ n ↔ a.testBit n = false) ∧ a % 2 ^ (n + 1) % 2 ^ n = a % 2 ^ n := by
  refine ⟨?_, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ n))⟩
  have h : (a % 2 ^ (n + 1)).testBit n = a.testBit n := by simp [Nat.testBit_mod_two_pow]
  rw [← h]
  constructor
  · exact Nat.testBit_lt_two_pow
  · intro h'
    refine Nat.lt_pow_two_of_testBit _ fun t ht => ?_
    rcases ht.eq_or_lt with rfl | ht
    · exact h'
    · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le
        (Nat.pow_le_pow_right (by norm_num) ht))

private theorem nu_step (n a b : ℕ) :
    nu (n + 1) (a % 2 ^ (n + 1)) (b % 2 ^ (n + 1)) =
      if a.testBit n = b.testBit n then 2 * nu n (a % 2 ^ n) (b % 2 ^ n)
      else if Indep (a % 2 ^ n) (b % 2 ^ n) then
        2 ^ n - 4 - 2 * nu n (a % 2 ^ n) (b % 2 ^ n) else 0 := by
  rw [nu, (mod_half n a).2, (mod_half n b).2]
  simp only [(mod_half n a).1, (mod_half n b).1]
  cases a.testBit n <;> cases b.testBit n <;> simp

/-- The parity, `0` or `1`, of the number of binary digits `1` of `k` in the positions
`lo ≤ t < hi`. -/
def digitXor (k lo hi : ℕ) : ℕ := (∑ t ∈ Finset.Ico lo hi, (k.testBit t).toNat) % 2

private theorem digitXor_self (k lo hi : ℕ) (h : hi ≤ lo) : digitXor k lo hi = 0 := by
  simp [digitXor, h]

private theorem digitXor_succ (k lo n : ℕ) (h : lo ≤ n) :
    digitXor k lo (n + 1) = if k.testBit n then 1 - digitXor k lo n else digitXor k lo n := by
  unfold digitXor
  rw [Finset.sum_Ico_succ_top h]
  cases k.testBit n
  · simp
  · simp only [Bool.toNat_true, ↓reduceIte]; omega

private theorem digitXor_le (k lo hi : ℕ) : digitXor k lo hi ≤ 1 := by
  unfold digitXor; omega

private def cf (k r n : ℕ) : ℕ := ∑ s ∈ Finset.Ico 3 n, 2 ^ (n - 1 - s) * digitXor k (max s r) n

private theorem geom (n : ℕ) : ∑ s ∈ Finset.Ico 3 (n + 3), 2 ^ (n + 2 - s) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have : ∑ s ∈ Finset.Ico 3 (n + 3), 2 ^ (n + 1 + 2 - s) = 2 * ∑ s ∈ Finset.Ico 3 (n + 3),
        2 ^ (n + 2 - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      rw [show n + 1 + 2 - s = (n + 2 - s) + 1 by omega, pow_succ, mul_comm]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : n + 1 + 2 - (n + 3) = 0 := by omega
    rw [show n + 1 + 2 = n + 3 from rfl] at *
    rw [this, ih, Nat.sub_self, pow_zero, pow_succ]; omega

private theorem cf_double (k r n : ℕ) :
    ∑ s ∈ Finset.Ico 3 (n + 1), 2 ^ (n - s) * digitXor k (max s r) n = 2 * cf k r n := by
  unfold cf
  by_cases h : 3 ≤ n
  · rw [Finset.sum_Ico_succ_top h, digitXor_self _ _ _ (le_max_left _ _), Nat.mul_zero,
        Nat.add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    rw [show n - s = (n - 1 - s) + 1 by omega, pow_succ]; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]; simp

private theorem cf_step (k r n : ℕ) (hr : r ≤ n) (h2 : 2 ≤ n) :
    4 * cf k r (n + 1) =
      if k.testBit n then 2 ^ n - 4 - 2 * (4 * cf k r n) else 2 * (4 * cf k r n) := by
  have hd := cf_double k r n
  have key : cf k r (n + 1) = ∑ s ∈ Finset.Ico 3 (n + 1), 2 ^ (n - s) *
      (if k.testBit n then 1 - digitXor k (max s r) n else digitXor k (max s r) n) := by
    unfold cf
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    rw [digitXor_succ k _ n (by omega), Nat.add_sub_cancel]
  cases hk : k.testBit n
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at key ⊢
    rw [key, hd]; ring
  · simp only [hk, ↓reduceIte] at key ⊢
    have hs : cf k r (n + 1) + 2 * cf k r n = 2 ^ (n - 2) - 1 := by
      rw [key, ← hd, ← Finset.sum_add_distrib]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Nat.add_sub_cancel, ← geom m]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Nat.mul_add]
      have := digitXor_le k (max s r) (m + 2)
      rw [Nat.sub_add_cancel this, Nat.mul_one]
    have : 2 ^ n = 4 * 2 ^ (n - 2) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega

private theorem indep_mod_two_le {a b r : ℕ} (h : Indep (a % 2 ^ r) (b % 2 ^ r)) : 2 ≤ r := by
  obtain ⟨m, rfl⟩ := Indep.two_le (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) h
  omega

private theorem indep_mod_mono {a b r s : ℕ} (hrs : r ≤ s) (h : Indep (a % 2 ^ r) (b % 2 ^ r)) :
    Indep (a % 2 ^ s) (b % 2 ^ s) := by
  have e : ∀ x, x % 2 ^ s % 2 ^ r = x % 2 ^ r := fun x => Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hrs)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [← e, h, Nat.zero_mod]
  · rw [← e, h, Nat.zero_mod]
  · rw [← e, h, e]

private theorem nu_closed_mod {a b r n : ℕ} (hr : IsLeast {r | Indep (a % 2 ^ r) (b % 2 ^ r)} r)
    (hn : r ≤ n) : nu n (a % 2 ^ n) (b % 2 ^ n) = 4 * cf (a ^^^ b) r n := by
  have hr2 := indep_mod_two_le hr.1
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : cf (a ^^^ b) r r = 0 := by
      unfold cf
      exact Finset.sum_eq_zero fun s _ => by rw [digitXor_self _ _ _ (le_max_right _ _),
          Nat.mul_zero]
    rw [h1, Nat.mul_zero]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have h2 : ¬ Indep (a % 2 ^ m) (b % 2 ^ m) := fun h => by
      have := hr.2 h; omega
    rw [nu_step, nu_dep _ _ _ h2, ite_eq_right h2]; simp
  | succ n hn ih =>
    rw [nu_step, ih, cf_step _ _ _ hn (by omega), ite_eq_left (indep_mod_mono hn hr.1),
        Nat.testBit_xor]
    cases a.testBit n <;> cases b.testBit n <;> simp

private theorem nu_closed {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : Indep a b) :
    ∃ r ≤ n, IsLeast {r | Indep (a % 2 ^ r) (b % 2 ^ r)} r ∧
      nu n a b = 4 * ∑ s ∈ Finset.Ico 3 n, 2 ^ (n - 1 - s) * digitXor (a ^^^ b) (max s r) n := by
  have hn : Indep (a % 2 ^ n) (b % 2 ^ n) := by rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  classical
  have hex : ∃ r, Indep (a % 2 ^ r) (b % 2 ^ r) := ⟨n, hn⟩
  have hl : IsLeast {r | Indep (a % 2 ^ r) (b % 2 ^ r)} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun s hs => Nat.find_min' hex hs⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, hl, ?_⟩
  have := nu_closed_mod hl (Nat.find_min' hex hn)
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ### size, divisibility, vanishing -/
private theorem nu_small (a b : ℕ) : nu 3 a b = 0 := by
  have := nu_bound 0 (a % 2 ^ 2) (b % 2 ^ 2)
  have h : nu 2 (a % 2 ^ 2) (b % 2 ^ 2) = 0 := by norm_num at this; omega
  rw [nu, h]; simp

private theorem nu_dvd (n a b : ℕ) : 4 ∣ nu n a b := by
  induction n generalizing a b with
  | zero => simp [nu]
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (a % 2 ^ n) (b % 2 ^ n)
    rw [nu]
    split_ifs with h1 h2
    · omega
    · obtain ⟨m, rfl⟩ := Indep.two_le (Nat.mod_lt _ (by positivity))
          (Nat.mod_lt _ (by positivity)) h2
      rw [hy, pow_add]; omega
    · simp

private theorem nu_le (n a b : ℕ) : nu (n + 3) a b + 4 ≤ 4 * 2 ^ n := by
  induction n generalizing a b with
  | zero => rw [nu_small]; norm_num
  | succ n ih =>
    have := ih (a % 2 ^ (n + 3)) (b % 2 ^ (n + 3))
    rw [show n + 1 + 3 = (n + 3) + 1 from rfl, nu]
    have e : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
    have e' : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    split_ifs <;> omega

private theorem nu_ne_zero_mod (n a b t : ℕ) (htn : t < n) (ht : a.testBit t ≠ b.testBit t)
    (hmax : ∀ s, t < s → a.testBit s = b.testBit s) :
    nu n (a % 2 ^ n) (b % 2 ^ n) ≠ 0 ↔ 3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t) := by
  induction n, htn using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, nu_step, ite_eq_right ht]
    by_cases h : Indep (a % 2 ^ t) (b % 2 ^ t)
    · rw [ite_eq_left h]
      have h2 := indep_mod_two_le h
      rcases Nat.lt_or_ge t 3 with h3 | h3
      · obtain rfl : t = 2 := by omega
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
        have := nu_le m (a % 2 ^ (m + 3)) (b % 2 ^ (m + 3))
        have e : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
        simp only [h, h3, and_self, iff_true]
        omega
    · simp [h]
  | succ n hn ih =>
    rw [nu_step, ite_eq_left (hmax n hn), ← ih]
    omega
/-! ### counting pairs -/
/-- The length of the initial run of equal digits in the `w`-digit binary expansion of `x`
(most significant digit first, leading zeros included). -/
def initialRun (w x : ℕ) : ℕ :=
  ((List.range w).reverse.takeWhile fun t => x.testBit t == x.testBit (w - 1)).length

private theorem initialRun_zero (w : ℕ) : initialRun w 0 = w := by
  unfold initialRun
  rw [List.takeWhile_eq_self_iff.2 (by simp)]
  simp

private theorem initialRun_le (w x : ℕ) : initialRun w x ≤ w := by
  unfold initialRun
  exact (List.takeWhile_prefix _).length_le.trans (by simp)

private theorem initialRun_compl {w x : ℕ} (hx : x < 2 ^ w) :
    initialRun w (2 ^ w - 1 - x) = initialRun w x := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [initialRun]
  unfold initialRun
  congr 1
  have h : ∀ t, t < w → (2 ^ w - 1 - x).testBit t = !x.testBit t := by
    intro t ht
    rw [show 2 ^ w - 1 - x = 2 ^ w - (x + 1) by omega, Nat.testBit_two_pow_sub_succ hx]
    simp [ht]
  rw [h (w - 1) (by omega)]
  have : ∀ l : List ℕ, (∀ t ∈ l, t < w) →
      l.takeWhile (fun t => (2 ^ w - 1 - x).testBit t == !x.testBit (w - 1)) =
      l.takeWhile (fun t => x.testBit t == x.testBit (w - 1)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.takeWhile_cons, List.takeWhile_cons, h t (hl t (by simp)),
        ih fun t ht => hl t (by simp [ht])]
      cases x.testBit t <;> cases x.testBit (w - 1) <;> rfl
  exact this _ (by simp)

private theorem initialRun_double {w y : ℕ} (h0 : y ≠ 0) (hy : y < 2 ^ w) :
    initialRun (w + 1) (2 * y) = initialRun w y := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · exact absurd (Nat.lt_one_iff.mp hy) h0
    · exact hw
  have hb : ∀ t, (2 * y).testBit (t + 1) = y.testBit t := by intro t; simp [Nat.testBit_succ]
  have hb0 : (2 * y).testBit 0 = false := by simp
  have e : (List.range (w + 1)).reverse = (List.range w).reverse.map Nat.succ ++ [0] := by
    rw [List.range_succ_eq_map]; simp
  unfold initialRun
  rw [e, List.takeWhile_append, List.takeWhile_map]
  have e2 : ((fun t => (2 * y).testBit t == (2 * y).testBit (w + 1 - 1)) ∘ Nat.succ) =
      fun t => y.testBit t == y.testBit (w - 1) := by
    funext t
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_sub_cancel, hb]
    rw [show w = (w - 1) + 1 by omega, hb, Nat.add_sub_cancel]
  rw [e2, List.length_map]
  split_ifs with h
  · have htop : y.testBit (w - 1) = true := by
      by_contra hf
      rw [Bool.not_eq_true] at hf
      apply h0
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.zero_testBit]
      by_cases ht : t < w
      · rw [List.length_map] at h
        have h := List.takeWhile_eq_self_iff.1 ((List.takeWhile_prefix _).eq_of_length h)
        have := h t (by simp [ht])
        simpa [hf] using this
      · exact Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have : (2 * y).testBit (w + 1 - 1) = true := by
      rw [show w + 1 - 1 = (w - 1) + 1 by omega, hb, htop]
    rw [List.length_map] at h
    rw [List.takeWhile_cons, hb0, this]
    simp [h]
  · rw [List.length_map]

/-- sums over ordered pairs -/
private def SS (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ a ∈ Finset.range (2 ^ n), ∑ b ∈ Finset.range (2 ^ n), f a b

private theorem SS_succ (n : ℕ) (f : ℕ → ℕ → ℕ) :
    SS (n + 1) f =
      SS n (fun i j => f i j + f i (2 ^ n + j) + f (2 ^ n + i) j + f (2 ^ n + i) (2 ^ n + j)) := by
  unfold SS
  rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem SS_congr {n : ℕ} {f g : ℕ → ℕ → ℕ}
    (h : ∀ i j, i < 2 ^ n → j < 2 ^ n → f i j = g i j) : SS n f = SS n g :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    h a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)

private theorem SS_add (n : ℕ) (f g : ℕ → ℕ → ℕ) :
    SS n (fun i j => f i j + g i j) = SS n f + SS n g := by
  simp [SS, Finset.sum_add_distrib]

private theorem SS_mul (n c : ℕ) (f : ℕ → ℕ → ℕ) :
    SS n (fun i j => c * f i j) = c * SS n f := by
  simp [SS, Finset.mul_sum]

private theorem SS_card (n : ℕ) (p : ℕ → ℕ → Prop) [∀ a b, Decidable (p a b)] :
    SS n (fun a b => if p a b then 1 else 0) =
      ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => p q.1 q.2).card := by
  rw [Finset.card_filter, Finset.sum_product]; rfl

private theorem SS_ne (n : ℕ) : SS n (fun a b => if a ≠ b then 1 else 0) = 2 ^ n * (2 ^ n - 1) := by
  rw [SS_card]
  have : ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => q.1 ≠ q.2) =
      (Finset.range (2 ^ n)).offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [this, Finset.offDiag_card, Finset.card_range, Nat.mul_sub, Nat.mul_one]

/-- Among the ordered pairs of indices below `2^n`, exactly `(2^n - 1)(2^n - 2)` are independent and
`3 * 2^n - 2` are not. -/
theorem card_indep (n : ℕ) :
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => Indep q.1 q.2).card =
      (2 ^ n - 1) * (2 ^ n - 2) ∧
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => ¬ Indep q.1 q.2).card =
      3 * 2 ^ n - 2 := by
  have h1 : ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => Indep q.1 q.2).card =
      (2 ^ n - 1) * (2 ^ n - 2) := by
    have : ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter fun q => Indep q.1 q.2) =
        ((Finset.range (2 ^ n)).erase 0).offDiag := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      simp only [Indep, Finset.mem_range, Finset.mem_erase]; tauto
    rw [this, Finset.offDiag_card, Finset.card_erase_of_mem (by simp), Finset.card_range,
      show 2 ^ n - 2 = (2 ^ n - 1) - 1 by omega, Nat.mul_sub (2 ^ n - 1) (2 ^ n - 1), Nat.mul_one]
  refine ⟨h1, ?_⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)) (fun q => Indep q.1 q.2)
  rw [h1, Finset.card_product, Finset.card_range] at h
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ n = q + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [hq] at h ⊢
  rcases q with _ | q
  · simpa using h
  · rw [show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 + 1 - 2 = q by omega] at h
    have : (q + 1 + 1) * (q + 1 + 1) = (q + 1) * q + (3 * q + 4) := by ring
    omega

private theorem SS_half (n : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) (h0 : ∀ a, f a a = 0) :
    SS n f = 2 * SS n (fun a b => if a < b then f a b else 0) := by
  have h1 : SS n (fun a b => if a < b then f a b else 0) =
      SS n (fun a b => if b < a then f a b else 0) := by
    unfold SS
    rw [Finset.sum_comm]
    simp only [hf]
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← SS_add]
  refine SS_congr fun a b _ _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [h0]
  · simp [h, h.not_gt]

/-- the total over ordered pairs -/
private theorem SS_nu (n : ℕ) : SS (n + 1) (nu (n + 1)) =
    2 * ((2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4)) := by
  have h1 : SS (n + 1) (nu (n + 1)) =
      SS n (fun i j => 2 * ((if Indep i j then 1 else 0) * (2 ^ n - 4))) := by
    rw [SS_succ]
    refine SS_congr fun i j hi hj => ?_
    rw [nu_ll hi hj, nu_hh hi hj, nu_lh hi hj, nu_hl hi hj]
    by_cases h : Indep i j
    · have := (nu_opposite hi hj).1 h
      rw [nu_lh hi hj, ite_eq_left h] at this
      simp only [h, ↓reduceIte]
      omega
    · simp [h, nu_dep n i j h]
  rw [h1, SS_mul]
  congr 1
  have : ∀ i j : ℕ, (if Indep i j then 1 else 0) * (2 ^ n - 4) =
      (2 ^ n - 4) * (if Indep i j then 1 else 0) :=
    fun i j => mul_comm _ _
  simp only [this]
  rw [SS_mul, SS_card, (card_indep n).1]; ring

/-- number of ordered pairs `a ≠ b` with a given value of `nu` -/
private def MM (n v : ℕ) : ℕ := SS n fun a b => if a ≠ b ∧ nu n a b = v then 1 else 0
/-- the same for independent pairs -/
private def II (n v : ℕ) : ℕ := SS n fun a b => if Indep a b ∧ nu n a b = v then 1 else 0

private theorem SS_dep' (n : ℕ) :
    SS n (fun a b => if ¬ Indep a b then 1 else 0) = 3 * 2 ^ n - 2 :=
  (SS_card n fun a b => ¬ Indep a b).trans (card_indep n).2

private theorem SS_dep (n : ℕ) :
    SS n (fun a b => if a ≠ b ∧ ¬ Indep a b then 1 else 0) = 2 * (2 ^ n - 1) := by
  have h2 : SS n (fun a b => if ¬ Indep a b then 1 else 0) =
      SS n (fun a b => (if a ≠ b ∧ ¬ Indep a b then 1 else 0) + (if a = b then 1 else 0)) := by
    refine SS_congr fun a b _ _ => ?_
    by_cases h : a = b
    · subst h; simp [Indep]
    · simp [h]
  have h3 : SS n (fun a b => if a = b then 1 else 0) = 2 ^ n := by
    unfold SS
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro a ha; simp at ha; simp [ha]
  rw [SS_dep', SS_add, h3] at h2
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem MM_II (n v : ℕ) : MM n v = II n v + if v = 0 then 2 * (2 ^ n - 1) else 0 := by
  unfold MM II
  have : (if v = 0 then 2 * (2 ^ n - 1) else 0) =
      SS n (fun a b => (if v = 0 then 1 else 0) * if a ≠ b ∧ ¬ Indep a b then 1 else 0) := by
    rw [SS_mul, SS_dep]; split_ifs <;> simp
  rw [this, ← SS_add]
  refine SS_congr fun a b _ _ => ?_
  by_cases h : Indep a b
  · simp [h, h.2.2]
  · by_cases h' : a = b
    · subst h'; simp [Indep]
    · simp [h, h', nu_dep n a b h, eq_comm]

private theorem MM_even (n y : ℕ) :
    MM (n + 4) (4 * (2 * y)) =
      2 * MM (n + 3) (4 * y) + if y = 0 then 2 * (3 * 2 ^ (n + 3) - 2) else 0 := by
  unfold MM
  have : (if y = 0 then 2 * (3 * 2 ^ (n + 3) - 2) else 0) =
      SS (n + 3) (fun a b => (2 * if y = 0 then 1 else 0) * if ¬ Indep a b then 1 else 0) := by
    rw [SS_mul, SS_dep']; split_ifs <;> simp
  rw [show n + 4 = (n + 3) + 1 from rfl, SS_succ, this, ← SS_mul, ← SS_add]
  refine SS_congr fun i j hi hj => ?_
  rw [nu_ll hi hj, nu_hh hi hj, nu_lh hi hj, nu_hl hi hj]
  have h1 : i ≠ 2 ^ (n + 3) + j := by omega
  have h2 : 2 ^ (n + 3) + i ≠ j := by omega
  have h3 : (2 ^ (n + 3) + i ≠ 2 ^ (n + 3) + j) ↔ i ≠ j := by simp
  have h4 : 2 * nu (n + 3) i j = 4 * (2 * y) ↔ nu (n + 3) i j = 4 * y := by omega
  simp only [h1, h2, h3, h4, ne_eq, not_false_eq_true, true_and]
  by_cases h : Indep i j
  · obtain ⟨z, hz⟩ := nu_dvd (n + 3) i j
    have h5 := nu_le n i j
    have h6 : ¬ (2 ^ (n + 3) - 4 - 2 * nu (n + 3) i j = 4 * (2 * y)) := by
      have e : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
      omega
    simp only [h, h6, ↓reduceIte, not_true]
    omega
  · have h7 : (0 = 4 * (2 * y)) ↔ y = 0 := by omega
    simp only [h, ↓reduceIte, not_false_eq_true, h7]
    omega

private theorem MM_odd (n y : ℕ) (hy : y < 2 ^ n) :
    MM (n + 4) (4 * (2 * y + 1)) = 2 * II (n + 3) (4 * (2 ^ n - 1 - y)) := by
  unfold MM II
  rw [show n + 4 = (n + 3) + 1 from rfl, SS_succ, ← SS_mul]
  refine SS_congr fun i j hi hj => ?_
  rw [nu_ll hi hj, nu_hh hi hj, nu_lh hi hj, nu_hl hi hj]
  have h1 : i ≠ 2 ^ (n + 3) + j := by omega
  have h2 : 2 ^ (n + 3) + i ≠ j := by omega
  obtain ⟨z, hz⟩ := nu_dvd (n + 3) i j
  have h4 : ¬ (2 * nu (n + 3) i j = 4 * (2 * y + 1)) := by omega
  simp only [h1, h2, h4, ne_eq, not_false_eq_true, true_and, and_false, ↓reduceIte]
  by_cases h : Indep i j
  · have h5 := nu_le n i j
    have h6 : (2 ^ (n + 3) - 4 - 2 * nu (n + 3) i j = 4 * (2 * y + 1)) ↔ nu (n + 3) i j =
        4 * (2 ^ n - 1 - y) := by
      have e : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
      omega
    simp only [h, h6, ↓reduceIte, true_and]
    omega
  · have h7 : ¬ (0 = 4 * (2 * y + 1)) := by omega
    simp [h, h7]

private theorem MM_formula (w x : ℕ) (hx : x < 2 ^ w) :
    MM (w + 3) (4 * x) =
      3 * 2 ^ (w + 2) * (2 * initialRun w x + 1) + 3 * 2 ^ (w + 2 - initialRun w x) +
      if x = 0 then 5 * 2 ^ (w + 3) - 8 else 0 := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    have : MM 3 (4 * 0) = SS 3 (fun a b => if a ≠ b then 1 else 0) := by
      unfold MM
      refine SS_congr fun a b _ _ => ?_
      rw [nu_small]; simp
    rw [Nat.zero_add, this, SS_ne, initialRun_zero]; norm_num
  | succ w ih =>
    have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have e3 : 2 ^ (w + 3) = 8 * 2 ^ w := by ring
    have e2 : 2 ^ (w + 2) = 4 * 2 ^ w := by ring
    have e2' : 2 ^ (w + 1 + 2) = 8 * 2 ^ w := by ring
    have e4 : 2 ^ (w + 4) = 16 * 2 ^ w := by ring
    have pz : w + 2 - w = 2 := by omega
    have pz' : w + 1 + 2 - (w + 1) = 2 := by omega
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have hy : y < 2 ^ w := by rw [pow_succ] at hx; omega
      rw [show w + 1 + 3 = w + 4 from rfl, MM_even, ih y hy]
      by_cases h0 : y = 0
      · subst h0
        rw [Nat.mul_zero, initialRun_zero, initialRun_zero, pz, pz', e2, e2', e4]
        simp only [↓reduceIte]
        generalize hA : 2 ^ w = A at *
        have : 3 * (8 * A) * (2 * (w + 1) + 1) = 2 * (3 * (4 * A) * (2 * w + 1)) + 48 * A := by ring
        omega
      · have hl := initialRun_le w y
        rw [initialRun_double h0 hy]
        simp only [h0, ↓reduceIte, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Nat.add_zero]
        rw [show w + 1 + 2 - initialRun w y = (w + 2 - initialRun w y) + 1 by omega,
          show w + 1 + 2 = (w + 2) + 1 from rfl, pow_succ, pow_succ]
        ring
    · have hy : y < 2 ^ w := by rw [pow_succ] at hx; omega
      have hy' : 2 ^ w - 1 - y < 2 ^ w := by omega
      rw [show w + 1 + 3 = w + 4 from rfl, MM_odd w y hy]
      have hII := MM_II (w + 3) (4 * (2 ^ w - 1 - y))
      rw [ih _ hy', initialRun_compl hy] at hII
      have hc : initialRun (w + 1) (2 * y + 1) = initialRun (w + 1) (2 * (2 ^ w - 1 - y)) := by
        rw [← initialRun_compl hx]; congr 1; rw [pow_succ]; omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_zero]
      rw [hc]
      by_cases h0 : 2 ^ w - 1 - y = 0
      · have hr : initialRun w y = w := by rw [← initialRun_compl hy, h0, initialRun_zero]
        rw [h0, Nat.mul_zero] at hII ⊢
        rw [initialRun_zero, pz', e2']
        simp only [↓reduceIte, hr, pz, e2, e3] at hII
        generalize hA : 2 ^ w = A at *
        have : 3 * (8 * A) * (2 * (w + 1) + 1) = 2 * (3 * (4 * A) * (2 * w + 1)) + 48 * A := by ring
        omega
      · have hl := initialRun_le w y
        have h0' : 4 * (2 ^ w - 1 - y) ≠ 0 := by omega
        simp only [h0, h0', ↓reduceIte, Nat.add_zero] at hII
        rw [initialRun_double h0 hy', initialRun_compl hy, ← hII,
          show w + 1 + 2 - initialRun w y = (w + 2 - initialRun w y) + 1 by omega,
          show w + 1 + 2 = (w + 2) + 1 from rfl, pow_succ, pow_succ]
        ring

/-! ### The theorems -/

/-- Every value of `nu` satisfies the halving recursion in the integers.  The subtraction in the
definition is therefore exact. -/
theorem nu_recursion (n a b : ℕ) :
    ((a < 2 ^ n ↔ b < 2 ^ n) → nu (n + 1) a b = 2 * nu n (a % 2 ^ n) (b % 2 ^ n)) ∧
    (¬ (a < 2 ^ n ↔ b < 2 ^ n) → Indep (a % 2 ^ n) (b % 2 ^ n) →
      (nu (n + 1) a b : ℤ) = 2 ^ n - 4 - 2 * nu n (a % 2 ^ n) (b % 2 ^ n)) ∧
    (¬ (a < 2 ^ n ↔ b < 2 ^ n) → ¬ Indep (a % 2 ^ n) (b % 2 ^ n) → nu (n + 1) a b = 0) := by
  refine ⟨fun h1 => by rw [nu, ite_eq_left h1], fun h1 h2 => ?_,
    fun h1 h2 => by rw [nu, ite_eq_right h1, ite_eq_right h2]⟩
  have hi := Nat.mod_lt a (show 0 < 2 ^ n by positivity)
  have hj := Nat.mod_lt b (show 0 < 2 ^ n by positivity)
  have h := (nu_opposite hi hj).1 h2
  rw [nu_lh hi hj, ite_eq_left h2] at h
  have e : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  rw [nu, ite_eq_right h1, ite_eq_left h2, ← e]
  omega

/-- Closed form.  The value vanishes unless the two indices are independent, for all natural numbers
`a, b`.  For independent indices below `2^n` let `r` be the least number of digits at which the
residues are already independent.  Then `r ≤ n`, and `nu n a b` is four times the sum over
`3 ≤ s < n` of `2^(n-1-s)` weighted by the parity of the digits of `a xor b` in the positions
`max s r ≤ t < n`. -/
theorem nu_closed_form {n a b : ℕ} :
    (¬ Indep a b → nu n a b = 0) ∧
    (a < 2 ^ n → b < 2 ^ n → Indep a b →
      ∃ r ≤ n, IsLeast {r | Indep (a % 2 ^ r) (b % 2 ^ r)} r ∧
      nu n a b = 4 * ∑ s ∈ Finset.Ico 3 n, 2 ^ (n - 1 - s) * digitXor (a ^^^ b) (max s r) n) :=
  ⟨nu_dep n a b, nu_closed⟩

/-- Support.  Let `t` be the highest position in which the digits of `a` and `b` differ.  The value
is nonzero exactly when `t ≥ 3` and the residues modulo `2^t` are independent. -/
theorem nu_ne_zero_iff {n a b t : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (ht : a.testBit t ≠ b.testBit t) (hmax : ∀ s, t < s → a.testBit s = b.testBit s) :
    nu n a b ≠ 0 ↔ 3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t) := by
  have htn : t < n := by
    by_contra h
    have h2 : 2 ^ n ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ht (by rw [Nat.testBit_lt_two_pow (ha.trans_le h2), Nat.testBit_lt_two_pow
        (hb.trans_le h2)])
  have := nu_ne_zero_mod n a b t htn ht hmax
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

private theorem card_nu_eq {n x : ℕ} (hn : 3 ≤ n) (hx : x < 2 ^ (n - 3)) :
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 ≠ p.2 ∧ nu n p.1 p.2 = 4 * x).card =
      3 * 2 ^ (n - 1) * (2 * initialRun (n - 3) x + 1) + 3 * 2 ^ (n - 1 - initialRun (n - 3) x) +
        if x = 0 then 5 * 2 ^ n - 8 else 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 3 := ⟨n - 3, by omega⟩
  exact (SS_card (w + 3) (fun a b => a ≠ b ∧ nu (w + 3) a b = 4 * x)).symm.trans (MM_formula w x hx)

private theorem nu_values {n : ℕ} (hn : 3 ≤ n) :
    {v | ∃ a < 2 ^ n, ∃ b < 2 ^ n, a ≠ b ∧ nu n a b = v} = {v | ∃ x < 2 ^ (n - 3), v = 4 * x} := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 3 := ⟨n - 3, by omega⟩
  ext v
  constructor
  · rintro ⟨a, _, b, _, _, rfl⟩
    obtain ⟨x, hx⟩ := nu_dvd (w + 3) a b
    refine ⟨x, ?_, hx⟩
    have := nu_le w a b
    rw [Nat.add_sub_cancel]; omega
  · rintro ⟨x, hx, rfl⟩
    have h := card_nu_eq hn hx
    have hpos : 0 < 3 * 2 ^ (w + 3 - 1) * (2 * initialRun (w + 3 - 3) x + 1) := by positivity
    obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.1 (hpos.trans_le (by rw [h]; omega))
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨a, hp.1.1, b, hp.1.2, hp.2.1, hp.2.2⟩

private theorem card_unordered (n v : ℕ) :
    2 * ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 < p.2 ∧ nu n p.1 p.2 = v).card =
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 ≠ p.2 ∧ nu n p.1 p.2 = v).card := by
  rw [← SS_card n (fun a b => a < b ∧ nu n a b = v), ← SS_card n (fun a b => a ≠ b ∧ nu n a b = v),
    SS_half n (fun a b => if a ≠ b ∧ nu n a b = v then 1 else 0)]
  · congr 1
    refine SS_congr fun a b _ _ => ?_
    by_cases h : a < b
    · simp [h, h.ne]
    · simp [h]
  · intro a b; rw [nu_symm n a b]; simp only [ne_comm (a := a)]
  · intro a; simp

private theorem card_nu_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 < p.2 ∧ nu n p.1 p.2 = 0).card = 2 ^ (n - 2) * (6 * n - 5) + 2 := by
  have h1 := card_unordered n (4 * 0)
  rw [card_nu_eq hn (by positivity), initialRun_zero] at h1
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 3 := ⟨n - 3, by omega⟩
  rw [Nat.mul_zero] at h1
  simp only [↓reduceIte, show w + 3 - 1 = w + 2 by omega, show w + 3 - 3 = w by omega,
    show w + 2 - w = 2 by omega] at h1
  rw [show w + 3 - 2 = w + 1 by omega, show 6 * (w + 3) - 5 = 6 * w + 13 by omega]
  have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have e3 : 2 ^ (w + 3) = 8 * 2 ^ w := by ring
  have : 3 * 2 ^ (w + 2) * (2 * w + 1) + 5 * 2 ^ (w + 3) = 2 * (2 ^ (w + 1) * (6 * w + 13)) := by
    ring
  omega

private theorem card_nu_eq_max {n : ℕ} (hn : 4 ≤ n) :
    ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 < p.2 ∧ nu n p.1 p.2 = 2 ^ (n - 1) - 4).card =
            2 ^ (n - 2) * (6 * n - 15) + 6 := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 4 := ⟨n - 4, by omega⟩
  have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have e1 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have e3 : 2 ^ (w + 3) = 8 * 2 ^ w := by ring
  have hx : 2 ^ (w + 1) - 1 < 2 ^ (w + 4 - 3) := by rw [show w + 4 - 3 = w + 1 by omega]; omega
  have h1 := card_unordered (w + 4) (4 * (2 ^ (w + 1) - 1))
  have hr : initialRun (w + 1) (2 ^ (w + 1) - 1) = w + 1 := by
    have := initialRun_compl (w := w + 1) (x := 0) (by positivity)
    rwa [Nat.sub_zero, initialRun_zero] at this
  have hv : 4 * (2 ^ (w + 1) - 1) = 2 ^ (w + 4 - 1) - 4 := by
    rw [show w + 4 - 1 = w + 3 by omega]; omega
  rw [card_nu_eq (by omega) hx, show w + 4 - 3 = w + 1 by omega, hr, hv] at h1
  have h0 : 2 ^ (w + 1) - 1 ≠ 0 := by omega
  simp only [h0, ↓reduceIte, show w + 4 - 1 - (w + 1) = 2 by omega] at h1
  rw [show w + 4 - 1 = w + 3 by omega] at h1 ⊢
  rw [show w + 4 - 2 = w + 2 by omega, show 6 * (w + 4) - 15 = 6 * w + 9 by omega]
  have : 3 * 2 ^ (w + 3) * (2 * (w + 1) + 1) = 2 * (2 ^ (w + 2) * (6 * w + 9)) := by ring
  omega

/-- Distribution on distinct indices below `2^n`, for `n ≥ 3`.  The values are exactly the
multiples `4x` with `x < 2^(n-3)`.  The number of ordered pairs with value `4x` is governed by the
initial run of equal digits in the `(n-3)`-digit expansion of `x`.  The last two clauses count the
unordered pairs with the least and with the greatest value. -/
theorem nu_distribution {n : ℕ} (hn : 3 ≤ n) :
    {v | ∃ a < 2 ^ n, ∃ b < 2 ^ n, a ≠ b ∧ nu n a b = v} = {v | ∃ x < 2 ^ (n - 3), v = 4 * x} ∧
    (∀ x < 2 ^ (n - 3),
      {p : ℕ × ℕ | p.1 < 2 ^ n ∧ p.2 < 2 ^ n ∧ p.1 ≠ p.2 ∧ nu n p.1 p.2 = 4 * x}.ncard =
        3 * 2 ^ (n - 1) * (2 * initialRun (n - 3) x + 1) + 3 * 2 ^ (n - 1 - initialRun (n - 3) x) +
          if x = 0 then 5 * 2 ^ n - 8 else 0) ∧
    {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 2 ^ n ∧ nu n p.1 p.2 = 0}.ncard =
      2 ^ (n - 2) * (6 * n - 5) + 2 ∧
    (4 ≤ n → {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 2 ^ n ∧ nu n p.1 p.2 = 2 ^ (n - 1) - 4}.ncard =
      2 ^ (n - 2) * (6 * n - 15) + 6) := by
  have hlt : ∀ v, {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 2 ^ n ∧ nu n p.1 p.2 = v}.ncard =
      ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
        fun p => p.1 < p.2 ∧ nu n p.1 p.2 = v).card := fun v => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1.trans h2, h2⟩, h1, h3⟩, fun ⟨⟨_, h2⟩, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
  refine ⟨nu_values hn, fun x hx => ?_, (hlt 0).trans (card_nu_eq_zero hn),
    fun h4 => (hlt _).trans (card_nu_eq_max h4)⟩
  rw [← card_nu_eq hn hx, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq, and_assoc]

/-- Total over the unordered pairs of distinct indices below `2^(n+1)`. -/
theorem sum_nu (n : ℕ) :
    ∑ b ∈ Finset.range (2 ^ (n + 1)), ∑ a ∈ Finset.range b, nu (n + 1) a b =
      (2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4) := by
  have h := SS_nu n
  rw [SS_half _ _ (nu_symm _) (fun a => nu_dep _ _ _ (by simp [Indep]))] at h
  refine Nat.eq_of_mul_eq_mul_left (by norm_num) (Eq.trans ?_ h)
  rw [SS, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  exact ⟨fun h => ⟨h.trans (Finset.mem_range.1 hb), h⟩, fun h => h.2⟩

end D5.S3.Algebra.CayleyDicksonNullity.PairNullity
