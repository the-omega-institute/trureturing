/- GID: D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo
   generality: G
   mirror-B: D5/B/S0/Computability/SinglePrimeQuaternion/PrimeTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Halting of Hurwitz quaternion programs over the prime two is decided by norms. -/

import D5.S0.Computability.SinglePrimeQuaternion.Machine
import Mathlib.Computability.RE
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Programs over the prime two

At the ramified prime `2` an element of `H[1/2]` lies in the Hurwitz order `H` exactly when its
reduced norm is an integer. A rule `q` with `N(q) = 2 ^ e` therefore applies at `Ψ` exactly when
`v₂(N(Ψ)) + e ≥ 0`, whatever the direction of `Ψ` is.

* `mem_hurwitz_iff_normSq` is the norm criterion.
* `haltingTime_two` shows that a program halts from every start or from none, according to whether
  all its norm exponents are negative, and bounds its halting times by `v₂(N(Ψ))`.
* `exists_computable_halting_two` turns this into an algorithm on integer data.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo

open scoped Quaternion
open Quaternion (normSq)
open Machine

/-! ### Heights and steps -/

private theorem height_mul {x y : ℍ[ℚ]} (hx : x ≠ 0) (hy : y ≠ 0) :
    height 2 (x * y) = height 2 x + height 2 y := by
  rw [height, map_mul, padicValRat.mul (Quaternion.normSq_ne_zero.2 hx)
    (Quaternion.normSq_ne_zero.2 hy), height, height]

private theorem height_nonneg {x : ℍ[ℚ]} (hx : x ∈ hurwitz) : 0 ≤ height 2 x := by
  obtain ⟨n, hn⟩ := (hurwitz_integral hx).2.1
  rw [height, hn, padicValRat.of_nat]
  positivity

private theorem normSq_eq {Q : List ℍ[ℚ]} (hQ : IsProgram 2 Q) {q : ℍ[ℚ]} (hq : q ∈ Q) :
    normSq q = 2 ^ height 2 q := by
  obtain ⟨-, e, he⟩ := hQ q hq
  rw [height, he, padicValRat.zpow, padicValRat.self one_lt_two, mul_one, Nat.cast_ofNat]

private theorem ne_zero_of_mem {Q : List ℍ[ℚ]} (hQ : IsProgram 2 Q) {q : ℍ[ℚ]} (hq : q ∈ Q) :
    q ≠ 0 := by
  rw [← Quaternion.normSq_ne_zero, normSq_eq hQ hq]
  exact zpow_ne_zero _ two_ne_zero

private theorem exists_of_step_eq_some {Q : List ℍ[ℚ]} {Ψ Φ : ℍ[ℚ]} (h : step Q Ψ = some Φ) :
    ∃ q ∈ Q, Ψ * q ∈ hurwitz ∧ Φ = Ψ * q := by
  classical
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, rfl⟩

private theorem haltingTime_eq_top_of_invariant {Q : List ℍ[ℚ]} {S : Set ℍ[ℚ]}
    (h : ∀ Ψ ∈ S, ∃ Φ ∈ S, step Q Ψ = some Φ) {Ψ : ℍ[ℚ]} (hΨ : Ψ ∈ S) :
    haltingTime (step Q) Ψ = ⊤ := by
  have h1 : ∀ n : ℕ, ∀ Ψ ∈ S, (n : ℕ∞) ≤ haltingTime (step Q) Ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro Ψ hΨ
      obtain ⟨Φ, hΦ, hs⟩ := h Ψ hΨ
      rw [haltingTime_eq, hs, Option.elim_some]
      push_cast
      gcongr
      exact ih Φ hΦ
  exact ENat.eq_top_iff_forall_ge.2 fun n => h1 n Ψ hΨ

/-! ### Integrality at the prime two -/

private theorem mem_of_two_smul_mem {x : ℍ[ℚ]} (h : (2 : ℚ) • x ∈ hurwitz) {k : ℤ}
    (hk : normSq x = k) : x ∈ hurwitz := by
  obtain ⟨n, a, b, c, hx⟩ := mem_hurwitz_iff.1 h
  have hN : normSq ((2 : ℚ) • x) = 4 * k := by rw [Quaternion.normSq_smul, hk]; norm_num
  rw [hx, Quaternion.normSq_def'] at hN
  have h1 : (n : ℚ) ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 = 4 * k := by
    rw [← hN]; ring
  have h2 : n ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 = 4 * k := by exact_mod_cast h1
  have h3 : ∀ n a b c : ZMod 4, n ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      2 * n = 0 ∧ 2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by decide
  have h4 : (n : ZMod 4) ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at this
    rw [this]
    have h40 : (4 : ZMod 4) = 0 := by decide
    rw [h40, zero_mul]
  obtain ⟨hn, ha, hb, hc⟩ := h3 _ _ _ _ h4
  have h5 : ∀ m : ℤ, 2 * (m : ZMod 4) = 0 → ∃ m' : ℤ, m = 2 * m' := by
    intro m hm
    have : ((2 * m : ℤ) : ZMod 4) = 0 := by push_cast; exact hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by push_cast at hk; omega⟩
  obtain ⟨n', rfl⟩ := h5 n hn
  obtain ⟨a', rfl⟩ := h5 a ha
  obtain ⟨b', rfl⟩ := h5 b hb
  obtain ⟨c', rfl⟩ := h5 c hc
  refine mem_hurwitz_iff.2 ⟨n', a', b', c', ?_⟩
  have h6 : x = (1 / 2 : ℚ) • ((2 : ℚ) • x) := by rw [smul_smul]; norm_num
  rw [h6, hx]
  ext <;> simp <;> ring

/-- At `p = 2`, an element of `H[1/2]` is a Hurwitz quaternion exactly when its reduced norm is an
integer. -/
theorem mem_hurwitz_iff_normSq {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway 2) :
    x ∈ hurwitz ↔ ∃ n : ℤ, normSq x = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (hurwitz_integral h).2.1
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨s, hs⟩ := hx
    induction s with
    | zero => simpa using hs
    | succ s ih =>
      apply ih
      apply mem_of_two_smul_mem (k := 4 ^ s * n)
      · rw [smul_smul]
        convert hs using 2
        push_cast
        ring
      · rw [Quaternion.normSq_smul, hn]
        push_cast
        rw [← pow_mul, mul_comm s 2, pow_mul]
        norm_num

private theorem mul_mem_hurwitz_iff {Ψ q : ℍ[ℚ]} {e : ℤ} (hΨ : Ψ ∈ hurwitz) (h0 : Ψ ≠ 0)
    (hq : q ∈ hurwitzAway 2) (he : normSq q = 2 ^ e) :
    Ψ * q ∈ hurwitz ↔ 0 ≤ height 2 Ψ + e := by
  rw [mem_hurwitz_iff_normSq ((hurwitzAway 2).mul_mem ⟨0, by simpa using hΨ⟩ hq), map_mul, he]
  obtain ⟨m, hm⟩ := (hurwitz_integral hΨ).2.1
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Quaternion.normSq_ne_zero.2 h0 (by simpa using hm)
  have hm0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm0
  rw [height, hm]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : padicValRat 2 ((m : ℚ) * 2 ^ e) = padicValRat 2 (m : ℚ) + e := by
      rw [padicValRat.mul hm0' (zpow_ne_zero _ two_ne_zero), padicValRat.zpow]
      have : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
      rw [this, mul_one]
    rw [← h1, hn, padicValRat.of_int]
    positivity
  · intro h
    rw [padicValRat.of_nat] at h
    obtain ⟨t, ht⟩ := pow_padicValNat_dvd (p := 2) (n := m)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨t * 2 ^ j, ?_⟩
    have h2 : (m : ℚ) = 2 ^ (padicValNat 2 m : ℤ) * t := by
      rw [zpow_natCast]
      exact_mod_cast ht
    rw [h2, mul_right_comm, ← zpow_add₀ two_ne_zero, hj]
    push_cast
    rw [zpow_natCast, mul_comm]

/-- **Programs over the prime two.** At a nonzero Hurwitz quaternion `Ψ` of height
`h(Ψ) = v₂(N(Ψ))` a rule `q` applies exactly when `h(Ψ) + v₂(N(q)) ≥ 0`. The machine halts from `Ψ`
if and only if all the exponents `v₂(N(q))` of the rules are negative, whatever `Ψ` is, and then it
halts after at most `h(Ψ)` steps. -/
theorem haltingTime_two {Q : List ℍ[ℚ]} (hQ : IsProgram 2 Q) {Ψ : ℍ[ℚ]} (hΨ : Ψ ∈ hurwitz)
    (h0 : Ψ ≠ 0) :
    (∀ q ∈ Q, Ψ * q ∈ hurwitz ↔ 0 ≤ height 2 Ψ + height 2 q) ∧
      (haltingTime (step Q) Ψ ≠ ⊤ ↔ ∀ q ∈ Q, height 2 q < 0) ∧
      (haltingTime (step Q) Ψ ≠ ⊤ → haltingTime (step Q) Ψ ≤ ((height 2 Ψ).toNat : ℕ∞)) := by
  have key : ∀ q ∈ Q, ∀ Φ ∈ hurwitz, Φ ≠ 0 → (Φ * q ∈ hurwitz ↔ 0 ≤ height 2 Φ + height 2 q) :=
    fun q hq Φ hΦ hΦ0 => mul_mem_hurwitz_iff hΦ hΦ0 (hQ q hq).1 (normSq_eq hQ hq)
  refine ⟨fun q hq => key q hq Ψ hΨ h0, ?_⟩
  have hstep : ∀ Φ ∈ hurwitz, Φ ≠ 0 → ∀ Φ', step Q Φ = some Φ' →
      ∃ q ∈ Q, Φ' ∈ hurwitz ∧ Φ' ≠ 0 ∧ height 2 Φ' = height 2 Φ + height 2 q := by
    intro Φ _ hΦ0 Φ' h
    obtain ⟨q, hq, hmem, rfl⟩ := exists_of_step_eq_some h
    have hq0 := ne_zero_of_mem hQ hq
    exact ⟨q, hq, hmem, mul_ne_zero hΦ0 hq0, height_mul hΦ0 hq0⟩
  by_cases hneg : ∀ q ∈ Q, height 2 q < 0
  · have hbound : ∀ n : ℕ, ∀ Φ ∈ hurwitz, Φ ≠ 0 → height 2 Φ ≤ n → haltingTime (step Q) Φ ≤ n := by
      intro n
      induction n with
      | zero =>
        intro Φ hΦ hΦ0 hh
        cases hs : step Q Φ with
        | none => rw [haltingTime_eq, hs]; exact zero_le
        | some Φ' =>
          obtain ⟨q, hq, hmem, -, hh'⟩ := hstep Φ hΦ hΦ0 Φ' hs
          have h1 := height_nonneg hmem
          have h2 := hneg q hq
          push_cast at hh
          omega
      | succ n ih =>
        intro Φ hΦ hΦ0 hh
        cases hs : step Q Φ with
        | none => rw [haltingTime_eq, hs]; exact zero_le
        | some Φ' =>
          obtain ⟨q, hq, hmem, hne, hh'⟩ := hstep Φ hΦ hΦ0 Φ' hs
          have h2 := hneg q hq
          rw [haltingTime_eq, hs, Option.elim_some]
          push_cast at hh ⊢
          gcongr
          exact ih Φ' hmem hne (by omega)
    have hb := hbound _ Ψ hΨ h0 (Int.self_le_toNat (height 2 Ψ))
    exact ⟨⟨fun _ => hneg, fun _ => ne_top_of_le_ne_top (ENat.natCast_ne_top _) hb⟩, fun _ => hb⟩
  · have htop : haltingTime (step Q) Ψ = ⊤ := by
      refine haltingTime_eq_top_of_invariant (S := {Φ | Φ ∈ hurwitz ∧ Φ ≠ 0}) ?_ ⟨hΨ, h0⟩
      rintro Φ ⟨hΦ, hΦ0⟩
      push Not at hneg
      obtain ⟨q, hq, hq0⟩ := hneg
      cases hs : step Q Φ with
      | none =>
        exact absurd ((key q hq Φ hΦ hΦ0).2 (add_nonneg (height_nonneg hΦ) hq0))
          (by
            simp only [step, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at hs
            exact hs q hq)
      | some Φ' =>
        obtain ⟨-, -, hmem, hne, -⟩ := hstep Φ hΦ hΦ0 Φ' hs
        exact ⟨Φ', ⟨hmem, hne⟩, rfl⟩
    exact ⟨⟨fun h => absurd htop h, fun h => absurd h hneg⟩, fun h => absurd htop h⟩

/-! ### Decidability at the prime two -/

/-- The dyadic quaternion `(a + b i + c j + d k) / 2 ^ s` attached to the integer data
`((a, b, c, d), s)`. -/
def dyadic (d : (ℤ × ℤ × ℤ × ℤ) × ℕ) : ℍ[ℚ] :=
  ⟨d.1.1 / 2 ^ d.2, d.1.2.1 / 2 ^ d.2, d.1.2.2.1 / 2 ^ d.2, d.1.2.2.2 / 2 ^ d.2⟩

private theorem exists_dyadic_eq {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway 2) : ∃ d, dyadic d = x := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨n, a, b, c, h⟩ := mem_hurwitz_iff.1 hs
  refine ⟨((n, n + 2 * a, n + 2 * b, n + 2 * c), s + 1), ?_⟩
  have h2 : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have h6 : x = ((2 : ℚ) ^ s)⁻¹ • (((2 : ℕ) : ℚ) ^ s • x) := by
    push_cast
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [h6, h]
  ext <;> simp [dyadic, pow_succ] <;> field_simp

private theorem primrec_natAbs : Primrec Int.natAbs := by
  refine (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)).of_eq ?_
  rintro (n | n)
  · change (2 * n + 1) / 2 = n
    omega
  · change (2 * n + 1 + 1) / 2 = n + 1
    omega

/-- **Halting is decidable at `p = 2`.** Integer data describe every element of `H[1/2]`, and a
computable function of the integer data of a program over `2` tells whether the machine halts, from
any nonzero Hurwitz quaternion. -/
theorem exists_computable_halting_two :
    (∀ x ∈ hurwitzAway 2, ∃ d, dyadic d = x) ∧
    ∃ f : List ((ℤ × ℤ × ℤ × ℤ) × ℕ) → Bool, Computable f ∧
      ∀ L, IsProgram 2 (L.map dyadic) → ∀ Ψ ∈ hurwitz, Ψ ≠ 0 →
        (f L = true ↔ haltingTime (step (L.map dyadic)) Ψ ≠ ⊤) := by
  classical
  refine ⟨fun x hx => exists_dyadic_eq hx, ?_⟩
  let P : ((ℤ × ℤ × ℤ × ℤ) × ℕ) → Prop := fun d =>
    d.1.1.natAbs * d.1.1.natAbs + d.1.2.1.natAbs * d.1.2.1.natAbs +
      d.1.2.2.1.natAbs * d.1.2.2.1.natAbs + d.1.2.2.2.natAbs * d.1.2.2.2.natAbs < 4 ^ d.2
  have hpow : Primrec fun n : ℕ => 4 ^ n := by
    refine (Primrec.nat_rec₁ (f := fun _ m => m * 4) 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 4))).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ← ih]
  have hP : PrimrecPred P := by
    have h1 : Primrec fun d : (ℤ × ℤ × ℤ × ℤ) × ℕ => d.1.1.natAbs :=
      primrec_natAbs.comp (Primrec.fst.comp Primrec.fst)
    have h2 : Primrec fun d : (ℤ × ℤ × ℤ × ℤ) × ℕ => d.1.2.1.natAbs :=
      primrec_natAbs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have h3 : Primrec fun d : (ℤ × ℤ × ℤ × ℤ) × ℕ => d.1.2.2.1.natAbs :=
      primrec_natAbs.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have h4 : Primrec fun d : (ℤ × ℤ × ℤ × ℤ) × ℕ => d.1.2.2.2.natAbs :=
      primrec_natAbs.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    exact Primrec.nat_lt.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp h1 h1) (Primrec.nat_mul.comp h2 h2)) (Primrec.nat_mul.comp h3 h3))
      (Primrec.nat_mul.comp h4 h4)) (hpow.comp Primrec.snd)
  refine ⟨fun L => decide (∀ d ∈ L, P d), hP.forall_mem_list.decide.to_comp, ?_⟩
  intro L hL Ψ hΨ h0
  rw [decide_eq_true_iff, (haltingTime_two hL hΨ h0).2.1, List.forall_mem_map]
  refine forall₂_congr fun d hd => ?_
  have h1 := normSq_eq hL (List.mem_map_of_mem hd)
  have h2 : normSq (dyadic d) = ((d.1.1.natAbs * d.1.1.natAbs + d.1.2.1.natAbs * d.1.2.1.natAbs +
      d.1.2.2.1.natAbs * d.1.2.2.1.natAbs + d.1.2.2.2.natAbs * d.1.2.2.2.natAbs : ℕ) : ℚ) /
      ((4 ^ d.2 : ℕ) : ℚ) := by
    have h3 : ∀ z : ℤ, ((z.natAbs * z.natAbs : ℕ) : ℚ) = (z : ℚ) ^ 2 := by
      intro z
      have := Int.natAbs_mul_self (a := z)
      rw [sq, ← Int.cast_mul, ← this, Int.cast_natCast]
    have h4 : ((4 ^ d.2 : ℕ) : ℚ) = (2 ^ d.2) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Quaternion.normSq_def', h4, Nat.cast_add, Nat.cast_add, Nat.cast_add, h3, h3, h3, h3]
    simp only [dyadic]
    field_simp
  have h5 : (0 : ℚ) < ((4 ^ d.2 : ℕ) : ℚ) := by positivity
  rw [← zpow_lt_one_iff_right₀ (a := (2 : ℚ)) (by norm_num), ← h1, h2, div_lt_one h5,
    Nat.cast_lt]

end D5.S0.Computability.SinglePrimeQuaternion.PrimeTwo
