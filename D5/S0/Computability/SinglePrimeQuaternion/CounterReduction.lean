/- GID: D5/S0/Computability/SinglePrimeQuaternion/CounterReduction
   generality: G
   mirror-B: D5/B/S0/Computability/SinglePrimeQuaternion/CounterReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Powers of a split quaternion and its conjugate act as two exchangeable counters. -/

import D5.S0.Computability.SinglePrimeQuaternion.Machine
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.NormNum.Prime

/-!
# Split quaternions and two-counter machines

Let `p` be an odd prime and `π` a Hurwitz quaternion of norm `p ^ r` whose trace is prime to `p`. An
element `π ^ s π̄ ^ t` with integer exponents is a Hurwitz quaternion exactly when `s, t ≥ 0`. A
unit `ν` with `π ν = ν π̄` exchanges the two exponents.

* `splitDatum_of_coords` and `exists_splitDatum` construct such pairs `(π, ν)` for every odd prime.
* `splitDatum_mem_hurwitz_iff` is the integrality criterion.
* `haltingTime_eq_counter` identifies the halting time of a program with rules
  `π ^ a π̄ ^ b` and `ν π ^ a π̄ ^ b`, started at `ε π ^ u π̄ ^ w`, with that of the machine on two
  counters that adds `(a, b)`, after an exchange of the counters for the rules with `ν`, whenever
  both counters stay nonnegative.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.SinglePrimeQuaternion.CounterReduction

open scoped Quaternion
open Quaternion (normSq)
open Machine

/-! ### Split elements and the exchange of exponents -/

/-- A split element `π` of the Hurwitz order with reduced norm `p ^ r`, whose reduced trace is prime
to `p`, together with a unit `ν` that conjugates `π` to its conjugate. -/
structure SplitDatum (p r : ℕ) (π ν : ℍ[ℚ]) : Prop where
  pos : 0 < r
  mem : π ∈ hurwitz
  normSq_eq : normSq π = (p : ℚ) ^ r
  trace_ne : ∀ n : ℤ, 2 * π.re ≠ p * n
  unit_mem : ν ∈ hurwitz
  normSq_unit : normSq ν = 1
  swap : π * ν = ν * star π

/-- For an odd prime `p`, integers with `a₀² + a₁² + a₂² = p ^ r` and `p ∤ a₀` give the split
element `π = a₀ + a₁ i + a₂ j`; the unit `ν` can be any of `i, j, k` orthogonal to `a₁ i + a₂ j`. -/
theorem splitDatum_of_coords {p r : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hr : 0 < r) {a₀ a₁ a₂ : ℤ}
    (hN : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℤ) ^ r) (h0 : ¬(p : ℤ) ∣ a₀) {ν : ℍ[ℚ]}
    (hν : ν = ⟨0, 1, 0, 0⟩ ∧ a₁ = 0 ∨ ν = ⟨0, 0, 1, 0⟩ ∧ a₂ = 0 ∨ ν = ⟨0, 0, 0, 1⟩) :
    SplitDatum p r ⟨a₀, a₁, a₂, 0⟩ ν where
  pos := hr
  mem := Or.inl ⟨a₀, a₁, a₂, 0, by ext <;> simp⟩
  normSq_eq := by
    rw [Quaternion.normSq_def']
    have : (a₀ : ℚ) ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℚ) ^ r := by exact_mod_cast hN
    rw [← this]
    ring
  trace_ne := by
    intro n hn
    have hn' : (2 : ℚ) * a₀ = p * n := hn
    have h1 : 2 * a₀ = p * n := by exact_mod_cast hn'
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    rcases hp'.dvd_or_dvd (Dvd.intro n h1.symm) with h | h
    · have h3 : p ∣ 2 := by exact_mod_cast h
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
    · exact h0 h
  unit_mem := by
    rcases hν with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
    · exact Or.inl ⟨0, 1, 0, 0, by ext <;> simp⟩
    · exact Or.inl ⟨0, 0, 1, 0, by ext <;> simp⟩
    · exact Or.inl ⟨0, 0, 0, 1, by ext <;> simp⟩
  normSq_unit := by
    rcases hν with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl <;> rw [Quaternion.normSq_def'] <;> norm_num
  swap := by
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;> ext <;> simp

private theorem exists_split_coords {p : ℕ} (hp : p.Prime) :
    ∃ a₀ a₁ a₂ : ℤ, ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℤ) ^ r ∧
      ¬(p : ℤ) ∣ a₀ ∧ ¬(a₁ = 0 ∧ a₂ = 0) := by
  rcases eq_or_ne p 2 with rfl | h2
  · exact ⟨1, 1, 0, 1, Or.inl rfl, by norm_num, by norm_num, by simp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  -- a nonzero coordinate that is not alone on the right of a square is prime to `p`
  have key : ∀ x s : ℤ, x ≠ 0 → 0 < s → x ^ 2 + s = (p : ℤ) ^ 2 → ¬(p : ℤ) ∣ x := by
    rintro _ s hx hs h ⟨k, rfl⟩
    have hk : k ≠ 0 := by rintro rfl; simp at hx
    have hk2 : 1 ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
    nlinarith [sq_nonneg (p : ℤ), mul_pow (p : ℤ) k 2, mul_le_mul_of_nonneg_left hk2
      (sq_nonneg (p : ℤ))]
  by_cases h4 : p % 4 = 3
  · have hno : ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ p := by
      intro a b h
      have h5 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
      apply h5 a b
      have h6 := congrArg (Int.cast : ℤ → ZMod 4) h
      push_cast at h6
      rw [h6]
      have h7 : ((p : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h4
      simpa using h7
    obtain ⟨b₀, b₁, b₂, b₃, hb⟩ := Nat.sum_four_squares p
    have hb' : (b₀ : ℤ) ^ 2 + b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = p := by exact_mod_cast hb
    set x : ℤ := b₀ ^ 2 + b₁ ^ 2 - b₂ ^ 2 - b₃ ^ 2 with hx
    set y : ℤ := b₁ * b₂ + b₀ * b₃ with hy
    set z : ℤ := b₁ * b₃ - b₀ * b₂ with hz
    have hN : x ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 = (p : ℤ) ^ 2 := by
      rw [← hb', hx, hy, hz]; ring
    have hodd' : ¬(2 : ℤ) ∣ p := by
      omega
    have h1y : ∀ t : ℤ, (2 * t) ^ 2 ≠ (p : ℤ) ^ 2 := by
      intro t ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h <;> omega
    by_cases hx0 : x = 0
    · have hyz : (2 * y) ^ 2 + (2 * z) ^ 2 = (p : ℤ) ^ 2 := by rw [← hN, hx0]; ring
      have hz0 : z ≠ 0 := by
        intro h0
        exact h1y y (by rw [← hyz, h0]; ring)
      have hy0 : y ≠ 0 := by
        intro h0
        exact h1y z (by rw [← hyz, h0]; ring)
      have h2z : 2 * z ≠ 0 := by omega
      have hpos : 0 < (2 * z) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h2z).symm
      exact ⟨2 * y, 2 * z, 0, 2, Or.inr rfl, by rw [← hyz]; ring,
        key (2 * y) ((2 * z) ^ 2) (by omega) hpos hyz, fun h => hz0 (by have := h.1; omega)⟩
    · have hyz : ¬(2 * y = 0 ∧ 2 * z = 0) := by
        rintro ⟨h1, h2⟩
        rw [h1, h2] at hN
        have h3 : x ^ 2 = (p : ℤ) ^ 2 := by rw [← hN]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
        · apply hno b₀ b₁
          have : (b₂ : ℤ) ^ 2 + b₃ ^ 2 = 0 := by linarith
          linarith
        · apply hno b₂ b₃
          have : (b₀ : ℤ) ^ 2 + b₁ ^ 2 = 0 := by linarith
          linarith
      have hs : 0 < (2 * y) ^ 2 + (2 * z) ^ 2 := by
        by_contra hcon
        have h1 := sq_nonneg (2 * y)
        have h2 := sq_nonneg (2 * z)
        exact hyz ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
          pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
      exact ⟨x, 2 * y, 2 * z, 2, Or.inr rfl, hN,
        key x ((2 * y) ^ 2 + (2 * z) ^ 2) hx0 hs (by rw [← hN]; ring), hyz⟩
  · obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) h4
    have hab' : (a : ℤ) ^ 2 + b ^ 2 = p := by exact_mod_cast hab
    have hsq : ∀ c : ℕ, c ^ 2 ≠ p := by
      intro c hc
      have hdvd : c ∣ p := ⟨c, by rw [← hc, sq]⟩
      rcases hp.eq_one_or_self_of_dvd c hdvd with rfl | rfl
      · rw [one_pow] at hc
        exact hp.ne_one hc.symm
      · nlinarith [hp.two_le]
    have ha : a ≠ 0 := by
      rintro rfl
      exact hsq b (by simpa using hab)
    have hb : b ≠ 0 := by
      rintro rfl
      exact hsq a (by simpa using hab)
    refine ⟨a, b, 0, 1, Or.inl rfl, by rw [pow_one, ← hab']; ring, ?_,
      fun h => hb (by exact_mod_cast h.1)⟩
    intro hdvd
    have hdvd' : p ∣ a := by exact_mod_cast hdvd
    have h1 : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd'
    have h3 : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb) 2
    have h4 : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
    omega

/-- Every odd prime has a split pair: there are integers with `a₀² + a₁² + a₂² = p ^ r`,
`r ∈ {1, 2}`, `p ∤ a₀` and `(a₁, a₂) ≠ (0, 0)`, and `ν = k` conjugates `π = a₀ + a₁ i + a₂ j` to its
conjugate. -/
theorem exists_splitDatum {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (a₀ a₁ a₂ : ℤ) (r : ℕ), (r = 1 ∨ r = 2) ∧ a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = (p : ℤ) ^ r ∧
      ¬(p : ℤ) ∣ a₀ ∧ ¬(a₁ = 0 ∧ a₂ = 0) ∧ SplitDatum p r ⟨a₀, a₁, a₂, 0⟩ ⟨0, 0, 0, 1⟩ := by
  obtain ⟨a₀, a₁, a₂, r, hr, hN, h0, h1⟩ := exists_split_coords hp
  exact ⟨a₀, a₁, a₂, r, hr, hN, h0, h1,
    splitDatum_of_coords hp h2 (by omega) hN h0 (Or.inr (Or.inr rfl))⟩

/-! ### Programs on the powers of a split element -/

/-- The effect of the counter rule `c = (s, a, b)` on the pair of counters `x`: if `s` is true the
counters are exchanged, and then `a` and `b` are added. -/
def counterMove (x : ℤ × ℤ) (c : Bool × ℤ × ℤ) : ℤ × ℤ :=
  bif c.1 then (x.2 + c.2.1, x.1 + c.2.2) else (x.1 + c.2.1, x.2 + c.2.2)

/-- One step of the two-counter machine: the first rule that leaves both counters nonnegative is
applied; if there is none, the machine halts. -/
def counterStep (L : List (Bool × ℤ × ℤ)) (x : ℤ × ℤ) : Option (ℤ × ℤ) :=
  (L.map (counterMove x)).find? fun y => 0 ≤ y.1 ∧ 0 ≤ y.2

/-- The quaternion attached to a counter rule: `π ^ a π̄ ^ b` for `(false, a, b)` and
`ν π ^ a π̄ ^ b` for `(true, a, b)`. -/
noncomputable def ruleOf (π ν : ℍ[ℚ]) (c : Bool × ℤ × ℤ) : ℍ[ℚ] :=
  (bif c.1 then ν else 1) * π ^ c.2.1 * star π ^ c.2.2

private def IsHurwitzUnit (ε : ℍ[ℚ]) : Prop := ε ∈ hurwitz ∧ ε⁻¹ ∈ hurwitz ∧ ε ≠ 0

private theorem isHurwitzUnit_coe (ε : hurwitzˣ) : IsHurwitzUnit ((ε : hurwitz) : ℍ[ℚ]) := by
  have h : ((ε : hurwitz) : ℍ[ℚ]) * ((ε⁻¹ : hurwitzˣ) : hurwitz) = 1 :=
    congrArg Subtype.val ε.mul_inv
  have h0 : ((ε : hurwitz) : ℍ[ℚ]) ≠ 0 := left_ne_zero_of_mul_eq_one h
  refine ⟨(ε : hurwitz).2, ?_, h0⟩
  rw [inv_eq_of_mul_eq_one_right h]
  exact ((ε⁻¹ : hurwitzˣ) : hurwitz).2

namespace SplitDatum

variable {p r : ℕ} {π ν : ℍ[ℚ]} (D : SplitDatum p r π ν)
include D

private theorem ne_zero (hp : p.Prime) : π ≠ 0 := by
  rw [← Quaternion.normSq_ne_zero, D.normSq_eq]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)

private theorem star_ne_zero (hp : p.Prime) : star π ≠ 0 := _root_.star_ne_zero.2 (D.ne_zero hp)

omit D in
private theorem comm (_D : SplitDatum p r π ν) : Commute π (star π) := (star_comm_self' π).symm

private theorem self_mul_star : π * star π = (p : ℍ[ℚ]) ^ r := by
  rw [Quaternion.self_mul_star, D.normSq_eq]
  push_cast
  rfl

private theorem pow_succ_eq {t : ℤ} (ht : 2 * π.re = t) (n : ℕ) :
    ∃ z ∈ hurwitz, π ^ (n + 1) = (t : ℍ[ℚ]) ^ n * π + (p : ℍ[ℚ]) * z := by
  have h1 : star π = (t : ℍ[ℚ]) - π := by
    rw [Quaternion.star_eq_two_re_sub, ht]
    rfl
  have h2 : (t : ℍ[ℚ]) * π - π * π = (p : ℍ[ℚ]) ^ r := by
    rw [← D.self_mul_star, h1, mul_sub, (Int.cast_commute t π).eq]
  have hsq : π * π = (t : ℍ[ℚ]) * π - (p : ℍ[ℚ]) ^ r := by rw [← h2, sub_sub_cancel]
  induction n with
  | zero => exact ⟨0, hurwitz.zero_mem, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := ih
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := D.pos; omega⟩
    refine ⟨z * π - (t : ℍ[ℚ]) ^ n * (p : ℍ[ℚ]) ^ s, hurwitz.sub_mem (hurwitz.mul_mem hz D.mem)
      (hurwitz.mul_mem (hurwitz.pow_mem (intCast_mem hurwitz t) n)
        (hurwitz.pow_mem (natCast_mem hurwitz p) s)), ?_⟩
    have hc : (p : ℍ[ℚ]) * (t : ℍ[ℚ]) ^ n = (t : ℍ[ℚ]) ^ n * (p : ℍ[ℚ]) :=
      (Nat.cast_commute p _).eq
    have h3 : (p : ℍ[ℚ]) * ((t : ℍ[ℚ]) ^ n * (p : ℍ[ℚ]) ^ s) = (t : ℍ[ℚ]) ^ n * (p : ℍ[ℚ]) ^ r := by
      rw [← mul_assoc, hc, mul_assoc, ← pow_succ', hs]
    rw [pow_succ, h, add_mul, mul_assoc, hsq, mul_sub, mul_sub, h3, pow_succ (t : ℍ[ℚ]), mul_assoc,
      mul_assoc]
    abel

private theorem pow_ne_mul (hp : p.Prime) {k : ℕ} (hk : 0 < k) {h : ℍ[ℚ]} (hh : h ∈ hurwitz) :
    π ^ k ≠ (p : ℍ[ℚ]) * h := by
  intro heq
  obtain ⟨t, ht⟩ := (hurwitz_integral D.mem).2.2
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z, hz, h1⟩ := D.pow_succ_eq ht n
  obtain ⟨a, ha⟩ := (hurwitz_integral hz).2.2
  obtain ⟨b, hb⟩ := (hurwitz_integral hh).2.2
  have h2 := congrArg (fun x : ℍ[ℚ] => 2 * x.re) (h1.symm.trans heq)
  have h3 : ∀ (m : ℚ) (x : ℍ[ℚ]), (algebraMap ℚ ℍ[ℚ] m * x).re = m * x.re := by
    intro m x
    rw [← Algebra.smul_def]
    rfl
  have h4 : (t : ℍ[ℚ]) ^ n = algebraMap ℚ ℍ[ℚ] ((t : ℚ) ^ n) := by
    rw [map_pow, map_intCast]
  have h5 : (p : ℍ[ℚ]) = algebraMap ℚ ℍ[ℚ] (p : ℚ) := (map_natCast _ p).symm
  simp only [Quaternion.re_add] at h2
  rw [h4, h5, h3, h3, h3] at h2
  have h6 : (t : ℚ) ^ (n + 1) = p * (b - a) := by
    rw [pow_succ]
    linear_combination h2 - (t : ℚ) ^ n * ht - p * ha + p * hb
  have h7 : t ^ (n + 1) = p * (b - a) := by exact_mod_cast h6
  obtain ⟨c, hc⟩ := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (Dvd.intro _ h7.symm)
  exact D.trace_ne c (by rw [ht, hc, Int.cast_mul, Int.cast_natCast])

private theorem not_mem_aux (hp : p.Prime) {a t : ℕ} (ha : 0 < a) {y : ℍ[ℚ]} (hy : y ∈ hurwitz)
    (h : π ^ a * y = star π ^ t) : False := by
  have h1 : star π ^ a * π ^ a = (p : ℍ[ℚ]) ^ (r * a) := by
    rw [← D.comm.symm.mul_pow, ← D.comm.eq, D.self_mul_star, pow_mul]
  have h2 : (p : ℍ[ℚ]) ^ (r * a) * y = star π ^ (a + t) := by
    rw [← h1, mul_assoc, h, pow_add]
  obtain ⟨m, hm⟩ : ∃ m, r * a = m + 1 :=
    ⟨r * a - 1, by have := Nat.mul_pos D.pos ha; omega⟩
  have h3 := congrArg star h2
  rw [star_mul, star_pow, star_pow, star_star, star_natCast, hm, pow_succ, ← mul_assoc] at h3
  refine D.pow_ne_mul hp (k := a + t) (by omega)
    (hurwitz.mul_mem ((hurwitz_integral hy).1) (hurwitz.pow_mem (natCast_mem hurwitz p) m)) ?_
  rw [← h3]
  exact ((Nat.cast_commute p _).eq).symm

end SplitDatum

/-- **Integrality of mixed powers.** `π ^ s π̄ ^ t` is a Hurwitz quaternion exactly when both
exponents are nonnegative. -/
theorem splitDatum_mem_hurwitz_iff {p r : ℕ} {π ν : ℍ[ℚ]} (D : SplitDatum p r π ν)
    (hp : p.Prime) (s t : ℤ) : π ^ s * star π ^ t ∈ hurwitz ↔ 0 ≤ s ∧ 0 ≤ t := by
  constructor
  · intro h
    have hpr : (1 : ℚ) < (p : ℚ) ^ r :=
      one_lt_pow₀ (by exact_mod_cast hp.one_lt) D.pos.ne'
    have hsum : 0 ≤ s + t := by
      obtain ⟨n, hn⟩ := (hurwitz_integral h).2.1
      rw [map_mul, map_zpow₀, map_zpow₀, Quaternion.normSq_star, D.normSq_eq,
        ← zpow_add₀ (by positivity)] at hn
      by_contra hneg
      push Not at hneg
      have h1 : ((p : ℚ) ^ r) ^ (s + t) < 1 := zpow_lt_one_of_neg₀ hpr hneg
      have h2 : 0 < ((p : ℚ) ^ r) ^ (s + t) := zpow_pos (by positivity) _
      rw [hn] at h1 h2
      have h3 : n < 1 := by exact_mod_cast h1
      have h4 : 0 < n := by exact_mod_cast h2
      omega
    have aux : ∀ s t : ℤ, 0 ≤ s + t → π ^ s * star π ^ t ∈ hurwitz → 0 ≤ s := by
      intro s t hst h
      by_contra hs
      push Not at hs
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -s by omega)
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
      refine D.not_mem_aux hp (a := a) (t := b) (by omega) h ?_
      rw [show s = -(a : ℤ) by omega, hb, ← mul_assoc, ← zpow_natCast π a,
        ← zpow_add₀ (D.ne_zero hp), add_neg_cancel, zpow_zero, one_mul, zpow_natCast]
    refine ⟨aux s t hsum h, aux t s (by omega) ?_⟩
    have := (hurwitz_integral h).1
    rwa [star_mul, star_zpow₀, star_zpow₀, star_star] at this
  · rintro ⟨hs, ht⟩
    lift s to ℕ using hs
    lift t to ℕ using ht
    rw [zpow_natCast, zpow_natCast]
    exact hurwitz.mul_mem (hurwitz.pow_mem D.mem s) (hurwitz.pow_mem ((hurwitz_integral D.mem).1) t)

namespace SplitDatum

variable {p r : ℕ} {π ν : ℍ[ℚ]} (D : SplitDatum p r π ν)
include D

private theorem isHurwitzUnit_mul {ε : ℍ[ℚ]} (hε : IsHurwitzUnit ε) : IsHurwitzUnit (ε * ν) := by
  have h : ν * star ν = 1 := by rw [Quaternion.self_mul_star, D.normSq_unit]; rfl
  have h0 : ν ≠ 0 := left_ne_zero_of_mul_eq_one h
  refine ⟨hurwitz.mul_mem hε.1 D.unit_mem, ?_, mul_ne_zero hε.2.2 h0⟩
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right h]
  exact hurwitz.mul_mem ((hurwitz_integral D.unit_mem).1) hε.2.1

private theorem state_mem_iff (hp : p.Prime) {ε : ℍ[ℚ]} (hε : IsHurwitzUnit ε) (s t : ℤ) :
    ε * π ^ s * star π ^ t ∈ hurwitz ↔ 0 ≤ s ∧ 0 ≤ t := by
  rw [← splitDatum_mem_hurwitz_iff D hp, mul_assoc]
  constructor
  · intro h
    have := hurwitz.mul_mem hε.2.1 h
    rwa [inv_mul_cancel_left₀ hε.2.2] at this
  · exact hurwitz.mul_mem hε.1

private theorem state_mul (hp : p.Prime) (ε : ℍ[ℚ]) (u w a b : ℤ) :
    ε * π ^ u * star π ^ w * (π ^ a * star π ^ b) = ε * π ^ (u + a) * star π ^ (w + b) := by
  have hc : star π ^ w * π ^ a = π ^ a * star π ^ w := (D.comm.symm.zpow_zpow₀ w a).eq
  calc ε * π ^ u * star π ^ w * (π ^ a * star π ^ b)
      = ε * π ^ u * (star π ^ w * π ^ a) * star π ^ b := by simp only [mul_assoc]
    _ = ε * π ^ u * (π ^ a * star π ^ w) * star π ^ b := by rw [hc]
    _ = _ := by
      rw [zpow_add₀ (D.ne_zero hp), zpow_add₀ (D.star_ne_zero hp)]
      simp only [mul_assoc]

private theorem state_mul_swap (hp : p.Prime) (ε : ℍ[ℚ]) (u w a b : ℤ) :
    ε * π ^ u * star π ^ w * (ν * π ^ a * star π ^ b) =
      ε * ν * π ^ (w + a) * star π ^ (u + b) := by
  have h1 : SemiconjBy ν (star π) π := D.swap.symm
  have h2 : SemiconjBy ν π (star π) := by
    have h3 : star π = ((2 * π.re : ℚ) : ℍ[ℚ]) - π := Quaternion.star_eq_two_re_sub π
    generalize ((2 * π.re : ℚ)) = c at h3
    have h4 : (c : ℍ[ℚ]) - star π = π := by rw [h3, sub_sub_cancel]
    change ν * π = star π * ν
    calc ν * π = ν * ((c : ℍ[ℚ]) - star π) := by rw [h4]
      _ = (c : ℍ[ℚ]) * ν - π * ν := by rw [mul_sub, D.swap, (Rat.cast_commute c ν).eq]
      _ = star π * ν := by rw [h3, sub_mul]
  have z1 : ν * star π ^ u = π ^ u * ν := (h1.zpow_right₀ u).eq
  have z2 : ν * π ^ w = star π ^ w * ν := (h2.zpow_right₀ w).eq
  have hc : star π ^ u * π ^ (w + a) = π ^ (w + a) * star π ^ u :=
    (D.comm.symm.zpow_zpow₀ u (w + a)).eq
  calc ε * π ^ u * star π ^ w * (ν * π ^ a * star π ^ b)
      = ε * π ^ u * (star π ^ w * ν) * π ^ a * star π ^ b := by simp only [mul_assoc]
    _ = ε * (π ^ u * ν) * (π ^ w * π ^ a) * star π ^ b := by rw [← z2]; simp only [mul_assoc]
    _ = ε * ν * (star π ^ u * π ^ (w + a)) * star π ^ b := by
      rw [← z1, ← zpow_add₀ (D.ne_zero hp)]; simp only [mul_assoc]
    _ = ε * ν * π ^ (w + a) * (star π ^ u * star π ^ b) := by rw [hc]; simp only [mul_assoc]
    _ = _ := by rw [← zpow_add₀ (D.star_ne_zero hp)]

private theorem normSq_zpow_mul (hp : p.Prime) (a b : ℤ) :
    normSq (π ^ a * star π ^ b) = (p : ℚ) ^ ((r : ℤ) * (a + b)) := by
  have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [map_mul, map_zpow₀, map_zpow₀, Quaternion.normSq_star, D.normSq_eq,
    ← zpow_add₀ (pow_ne_zero _ h0), ← zpow_natCast (p : ℚ) r, ← zpow_mul]

private theorem zpow_mul_mem_away (hp : p.Prime) (a b : ℤ) :
    π ^ a * star π ^ b ∈ hurwitzAway p := by
  have hs : ∀ x : ℍ[ℚ], (p : ℚ) ^ r • x = (p : ℍ[ℚ]) ^ r * x := fun x => by
    rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_pow, Quaternion.coe_natCast]
  have hz : ∀ {x : ℍ[ℚ]}, x ∈ hurwitzAway p → x⁻¹ ∈ hurwitzAway p → ∀ n : ℤ,
      x ^ n ∈ hurwitzAway p := by
    intro x h h' n
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact (hurwitzAway p).pow_mem h n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact (hurwitzAway p).pow_mem h' _
  have h1 : π⁻¹ ∈ hurwitzAway p := by
    refine ⟨r, ?_⟩
    rw [hs, ← D.self_mul_star, D.comm.eq,
      mul_inv_cancel_right₀ (D.ne_zero hp)]
    exact (hurwitz_integral D.mem).1
  have h2 : (star π)⁻¹ ∈ hurwitzAway p := by
    refine ⟨r, ?_⟩
    rw [hs, ← D.self_mul_star, mul_inv_cancel_right₀ (D.star_ne_zero hp)]
    exact D.mem
  exact (hurwitzAway p).mul_mem (hz ⟨0, by simpa using D.mem⟩ h1 a)
    (hz ⟨0, by simpa using (hurwitz_integral D.mem).1⟩ h2 b)

private theorem normSq_ruleOf (hp : p.Prime) (c : Bool × ℤ × ℤ) :
    normSq (ruleOf π ν c) = (p : ℚ) ^ ((r : ℤ) * (c.2.1 + c.2.2)) := by
  obtain ⟨s, a, b⟩ := c
  rw [ruleOf, mul_assoc, map_mul, D.normSq_zpow_mul hp a b]
  cases s <;> simp [D.normSq_unit]

private theorem isProgram_ruleOf (hp : p.Prime) (L : List (Bool × ℤ × ℤ)) :
    IsProgram p (L.map (ruleOf π ν)) := by
  intro q hq
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
  refine ⟨?_, _, D.normSq_ruleOf hp c⟩
  obtain ⟨s, a, b⟩ := c
  rw [ruleOf, mul_assoc]
  refine (hurwitzAway p).mul_mem ?_ (D.zpow_mul_mem_away hp a b)
  cases s
  · exact (hurwitzAway p).one_mem
  · exact ⟨0, by simpa using D.unit_mem⟩

private theorem height_state (hp : p.Prime) (ε : hurwitzˣ) (u w : ℕ) :
    height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) = r * (u + w) := by
  have h1 : normSq ((ε : hurwitz) : ℍ[ℚ]) = 1 := by
    obtain ⟨m, hm⟩ := (hurwitz_integral (ε : hurwitz).2).2.1
    obtain ⟨n, hn⟩ := (hurwitz_integral ((ε⁻¹ : hurwitzˣ) : hurwitz).2).2.1
    have h2 : ((ε : hurwitz) : ℍ[ℚ]) * ((ε⁻¹ : hurwitzˣ) : hurwitz) = 1 :=
      congrArg Subtype.val ε.mul_inv
    have h3 := congrArg normSq h2
    rw [map_mul, map_one, hm, hn] at h3
    have h4 : m * n = 1 := by exact_mod_cast h3
    rw [hm, Nat.eq_one_of_mul_eq_one_right h4, Nat.cast_one]
  have h2 := D.normSq_zpow_mul hp u w
  have : Fact p.Prime := ⟨hp⟩
  rw [zpow_natCast, zpow_natCast] at h2
  rw [height, mul_assoc, map_mul, h1, one_mul, h2, padicValRat.zpow, padicValRat.self hp.one_lt,
    mul_one]

private theorem mul_ruleOf (hp : p.Prime) {ε : ℍ[ℚ]} (hε : IsHurwitzUnit ε) (x : ℤ × ℤ)
    (c : Bool × ℤ × ℤ) : ∃ ε', IsHurwitzUnit ε' ∧ ε * π ^ x.1 * star π ^ x.2 * ruleOf π ν c =
      ε' * π ^ (counterMove x c).1 * star π ^ (counterMove x c).2 := by
  obtain ⟨u, w⟩ := x
  obtain ⟨s, a, b⟩ := c
  cases s
  · refine ⟨ε, hε, ?_⟩
    simp only [ruleOf, counterMove, Bool.cond_false, one_mul]
    exact D.state_mul hp ε u w a b
  · refine ⟨ε * ν, D.isHurwitzUnit_mul hε, ?_⟩
    simp only [ruleOf, counterMove, Bool.cond_true]
    exact D.state_mul_swap hp ε u w a b

private theorem step_rel (hp : p.Prime) (L : List (Bool × ℤ × ℤ)) (Ψ : ℍ[ℚ]) (x : ℤ × ℤ)
    (h : ∃ ε, IsHurwitzUnit ε ∧ Ψ = ε * π ^ x.1 * star π ^ x.2) :
    Option.Rel (fun Ψ (x : ℤ × ℤ) => ∃ ε, IsHurwitzUnit ε ∧ Ψ = ε * π ^ x.1 * star π ^ x.2)
      (step (L.map (ruleOf π ν)) Ψ) (counterStep L x) := by
  obtain ⟨ε, hε, rfl⟩ := h
  induction L with
  | nil => simp [step, counterStep]
  | cons c L ih =>
    obtain ⟨ε', hε', h⟩ := D.mul_ruleOf hp hε x c
    have hiff := D.state_mem_iff hp hε' (counterMove x c).1 (counterMove x c).2
    rw [← h] at hiff
    by_cases hc : 0 ≤ (counterMove x c).1 ∧ 0 ≤ (counterMove x c).2
    · have h1 : step ((c :: L).map (ruleOf π ν)) (ε * π ^ x.1 * star π ^ x.2) =
          some (ε * π ^ x.1 * star π ^ x.2 * ruleOf π ν c) := by simp [step, hiff.2 hc]
      have h2 : counterStep (c :: L) x = some (counterMove x c) := by simp [counterStep, hc]
      rw [h1, h2]
      exact .some ⟨ε', hε', h⟩
    · have h1 : step ((c :: L).map (ruleOf π ν)) (ε * π ^ x.1 * star π ^ x.2) =
          step (L.map (ruleOf π ν)) (ε * π ^ x.1 * star π ^ x.2) := by
        rw [List.map_cons, step,
          List.find?_cons_of_neg (by simpa using fun h => hc (hiff.1 h)), step]
      have h2 : counterStep (c :: L) x = counterStep L x := by
        rw [counterStep, List.map_cons, List.find?_cons_of_neg (by simpa using hc), counterStep]
      rw [h1, h2]
      exact ih

end SplitDatum

/-- **Reduction to a two-counter machine.** The quaternions attached to counter rules form a program
over `p`; the rule `(s, a, b)` has reduced norm `p ^ (r (a + b))`, the start `ε π ^ u π̄ ^ w` with
`ε` a unit of the Hurwitz order has height `r (u + w)`, and from there the quaternion machine takes
exactly as many steps as the two-counter machine takes from `(u, w)`. -/
theorem haltingTime_eq_counter {p r : ℕ} {π ν : ℍ[ℚ]} (D : SplitDatum p r π ν) (hp : p.Prime)
    (L : List (Bool × ℤ × ℤ)) (ε : hurwitzˣ) (u w : ℕ) :
    IsProgram p (L.map (ruleOf π ν)) ∧
      (∀ c, normSq (ruleOf π ν c) = (p : ℚ) ^ ((r : ℤ) * (c.2.1 + c.2.2))) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) = r * (u + w) ∧
      haltingTime (step (L.map (ruleOf π ν))) (((ε : hurwitz) : ℍ[ℚ]) * π ^ u * star π ^ w) =
        haltingTime (counterStep L) ((u : ℤ), (w : ℤ)) := by
  refine ⟨D.isProgram_ruleOf hp L, D.normSq_ruleOf hp, D.height_state hp ε u w, ?_⟩
  exact (haltingTime_congr (D.step_rel hp L)
    ⟨_, isHurwitzUnit_coe ε, by rw [zpow_natCast, zpow_natCast]⟩).2

end D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
