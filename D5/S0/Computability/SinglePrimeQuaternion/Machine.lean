/- GID: D5/S0/Computability/SinglePrimeQuaternion/Machine
   generality: G
   mirror-B: D5/B/S0/Computability/SinglePrimeQuaternion/Machine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-match machines on the Hurwitz order and halting times of partial maps. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Data.ENat.Lattice
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First-match machines on the Hurwitz order

The Hurwitz order `H` consists of the rational quaternions whose coordinates are all integers or all
halves of odd integers. A program is a list of quaternions. One step multiplies the state on the
right by the first entry of the program that keeps the product in `H`; the machine halts when no
entry does. A program over the prime `p` uses elements of `H[1/p]` whose norms are powers of `p`.

* `haltingTime` counts the steps of an arbitrary partial map `f : α → Option α`; `haltingTime_eq`
  is its recursion and `haltingTime_congr` transports whole runs and step counts along a relation
  between two partial maps.
* `mem_hurwitz_iff` describes `H` as the lattice spanned by `(1 + i + j + k) / 2`, `i`, `j`, `k`,
  and `hurwitz_integral` records that it is closed under conjugation with integral norms and traces.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.SinglePrimeQuaternion.Machine

open scoped Quaternion
open Quaternion (normSq)

/-! ### Runs and halting times of partial maps -/

section PartialMaps

variable {α β : Type*}

/-- The state after `n` steps of the partial map `f`, or `none` if `f` has halted before. -/
def run (f : α → Option α) : ℕ → α → Option α
  | 0, a => some a
  | n + 1, a => (f a).bind (run f n)

/-- The number of steps that the partial map `f` performs from `a` before it is undefined; it is `⊤`
if `f` never halts. -/
noncomputable def haltingTime (f : α → Option α) (a : α) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : (run f n a).isSome), (n : ℕ∞)

/-- The recursion for halting times: zero at a halting state, and one more than the halting time of
the next state otherwise. -/
theorem haltingTime_eq (f : α → Option α) (a : α) :
    haltingTime f a = (f a).elim 0 fun b => haltingTime f b + 1 := by
  cases h : f a with
  | none =>
    refine le_antisymm (iSup₂_le fun n hn => ?_) zero_le
    cases n with
    | zero => simp
    | succ n => simp [run, h] at hn
  | some b =>
    apply le_antisymm
    · refine iSup₂_le fun n hn => ?_
      cases n with
      | zero => simp
      | succ n =>
        have : (n : ℕ∞) ≤ haltingTime f b :=
          le_iSup₂_of_le (f := fun (n : ℕ) (_ : (run f n b).isSome) => (n : ℕ∞)) n
            (by simpa [run, h] using hn) le_rfl
        rw [Option.elim_some]
        push_cast
        gcongr
    · rw [Option.elim_some, haltingTime, haltingTime, ENat.iSup_add]
      refine iSup_le fun n => ?_
      by_cases hn : (run f n b).isSome
      · rw [iSup_pos hn]
        exact le_iSup₂_of_le (f := fun (n : ℕ) (_ : (run f n a).isSome) => (n : ℕ∞)) (n + 1)
          (by simpa [run, h] using hn) (by simp)
      · rw [iSup_neg hn]
        exact le_iSup₂_of_le (f := fun (n : ℕ) (_ : (run f n a).isSome) => (n : ℕ∞)) 1
          (by simp [run, h]) (by simp)

/-- If two partial maps are matched step by step by a relation `R`, then related starting points
have related runs and equal halting times. -/
theorem haltingTime_congr {f : α → Option α} {g : β → Option β} {R : α → β → Prop}
    (hR : ∀ a b, R a b → Option.Rel R (f a) (g b)) {a : α} {b : β} (hab : R a b) :
    (∀ n, Option.Rel R (run f n a) (run g n b)) ∧ haltingTime f a = haltingTime g b := by
  have key : ∀ n a b, R a b → Option.Rel R (run f n a) (run g n b) := by
    intro n
    induction n with
    | zero => exact fun a b h => .some h
    | succ n ih =>
      intro a b h
      have hs := hR a b h
      simp only [run]
      revert hs
      generalize f a = x
      generalize g b = y
      intro hs
      cases hs with
      | none => exact .none
      | some h' => exact ih _ _ h'
  refine ⟨fun n => key n a b hab, ?_⟩
  have h : ∀ n, (run f n a).isSome = (run g n b).isSome := by
    intro n
    have := key n a b hab
    revert this
    generalize run f n a = x
    generalize run g n b = y
    intro this
    cases this <;> rfl
  unfold haltingTime
  congr 1
  funext n
  rw [h n]

end PartialMaps

/-! ### The Hurwitz order and its first-match machine -/

private theorem hurwitz_carrier_iff (x : ℍ[ℚ]) : ((∃ a b c d : ℤ, x = ⟨a, b, c, d⟩) ∨
    ∃ a b c d : ℤ, x = ⟨a + 1 / 2, b + 1 / 2, c + 1 / 2, d + 1 / 2⟩) ↔
      ∃ n a b c : ℤ, x = ⟨n / 2, n / 2 + a, n / 2 + b, n / 2 + c⟩ := by
  constructor
  · rintro (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · exact ⟨2 * a, b - a, c - a, d - a, by ext <;> simp⟩
    · exact ⟨2 * a + 1, b - a, c - a, d - a, by ext <;> simp <;> ring⟩
  · rintro ⟨n, a, b, c, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · exact Or.inl ⟨m, m + a, m + b, m + c, by ext <;> simp⟩
    · exact Or.inr ⟨m, m + a, m + b, m + c, by ext <;> simp <;> ring⟩

/-- The Hurwitz order: the rational quaternions whose four coordinates are all integers or all
halves of odd integers. -/
def hurwitz : Subring ℍ[ℚ] where
  carrier := {x | (∃ a b c d : ℤ, x = ⟨a, b, c, d⟩) ∨
    ∃ a b c d : ℤ, x = ⟨a + 1 / 2, b + 1 / 2, c + 1 / 2, d + 1 / 2⟩}
  one_mem' := Or.inl ⟨1, 0, 0, 0, by ext <;> simp⟩
  zero_mem' := Or.inl ⟨0, 0, 0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · exact Or.inl ⟨-a, -b, -c, -d, by ext <;> simp⟩
    · exact Or.inr ⟨-a - 1, -b - 1, -c - 1, -d - 1, by ext <;> simp <;> ring⟩
  add_mem' := by
    rintro _ _ (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
      (⟨a', b', c', d', rfl⟩ | ⟨a', b', c', d', rfl⟩)
    · exact Or.inl ⟨a + a', b + b', c + c', d + d', by ext <;> simp⟩
    · exact Or.inr ⟨a + a', b + b', c + c', d + d', by ext <;> simp <;> ring⟩
    · exact Or.inr ⟨a + a', b + b', c + c', d + d', by ext <;> simp <;> ring⟩
    · exact Or.inl ⟨a + a' + 1, b + b' + 1, c + c' + 1, d + d' + 1, by ext <;> simp <;> ring⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨n, a, b, c, rfl⟩ := (hurwitz_carrier_iff x).1 hx
    obtain ⟨m, a', b', c', rfl⟩ := (hurwitz_carrier_iff y).1 hy
    refine (hurwitz_carrier_iff _).2
      ⟨-n * m - n * (a' + b' + c') - m * (a + b + c) - 2 * (a * a' + b * b' + c * c'),
      n * m + n * a' + a * m + n * c' + m * b + b * c' - c * b' + a * a' + b * b' + c * c',
      n * m + n * b' + b * m + n * a' + m * c + c * a' - a * c' + a * a' + b * b' + c * c',
      n * m + n * c' + c * m + n * b' + m * a + a * b' - b * a' + a * a' + b * b' + c * c', ?_⟩
    ext <;> simp <;> ring

/-- The localisation `H[1/p]`: the quaternions `x` with `p ^ s • x` in the Hurwitz order for
some `s`. -/
def hurwitzAway (p : ℕ) : Subring ℍ[ℚ] where
  carrier := {x | ∃ s : ℕ, (p : ℚ) ^ s • x ∈ hurwitz}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨s, hs⟩
    exact ⟨s, by simpa using hurwitz.neg_mem hs⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    have key : ∀ (n : ℕ) {z : ℍ[ℚ]}, z ∈ hurwitz → (p : ℚ) ^ n • z ∈ hurwitz := by
      intro n z hz
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℚ]
      exact nsmul_mem hz _
    have e : (p : ℚ) ^ (s + t) • (x + y) =
        (p : ℚ) ^ t • ((p : ℚ) ^ s • x) + (p : ℚ) ^ s • ((p : ℚ) ^ t • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm t s]
    rw [e]
    exact hurwitz.add_mem (key t hs) (key s ht)
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    convert hurwitz.mul_mem hs ht using 1
    rw [smul_mul_smul_comm, pow_add]

/-- One step of the machine with program `Q`: the state `Ψ` is multiplied on the right by the first
`q` in `Q` for which the product is a Hurwitz quaternion; if there is none, the machine halts. -/
noncomputable def step (Q : List ℍ[ℚ]) (Ψ : ℍ[ℚ]) : Option ℍ[ℚ] :=
  open Classical in (Q.find? fun q => Ψ * q ∈ hurwitz).map (Ψ * ·)

/-- The exponent `v_p(N(x))` of `p` in the reduced norm. -/
noncomputable def height (p : ℕ) (x : ℍ[ℚ]) : ℤ := padicValRat p (normSq x)

/-- A program over the prime `p`: a list of elements of `H[1/p]` whose norms are powers of `p`. -/
def IsProgram (p : ℕ) (Q : List ℍ[ℚ]) : Prop :=
  ∀ q ∈ Q, q ∈ hurwitzAway p ∧ ∃ e : ℤ, normSq q = (p : ℚ) ^ e

/-- The Hurwitz order is the lattice spanned by `(1 + i + j + k) / 2`, `i`, `j` and `k`. -/
theorem mem_hurwitz_iff {x : ℍ[ℚ]} : x ∈ hurwitz ↔
    ∃ n a b c : ℤ, x = ⟨n / 2, n / 2 + a, n / 2 + b, n / 2 + c⟩ :=
  hurwitz_carrier_iff x

/-- The Hurwitz order is closed under conjugation, and its reduced norms are natural numbers and its
reduced traces integers. -/
theorem hurwitz_integral {x : ℍ[ℚ]} (hx : x ∈ hurwitz) :
    star x ∈ hurwitz ∧ (∃ n : ℕ, normSq x = n) ∧ ∃ t : ℤ, 2 * x.re = t := by
  obtain ⟨n, a, b, c, rfl⟩ := mem_hurwitz_iff.1 hx
  refine ⟨mem_hurwitz_iff.2 ⟨n, -n - a, -n - b, -n - c, by ext <;> simp <;> ring⟩, ?_,
    n, by change (2 : ℚ) * ((n : ℚ) / 2) = n; ring⟩
  have h0 : 0 ≤ n ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (n + 2 * a), sq_nonneg (n + 2 * b), sq_nonneg (n + 2 * c), sq_nonneg n]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨m, ?_⟩
  have h1 : (n : ℚ) ^ 2 + n * (a + b + c) + a ^ 2 + b ^ 2 + c ^ 2 = m := by exact_mod_cast hm
  rw [Quaternion.normSq_def', ← h1]
  ring

end D5.S0.Computability.SinglePrimeQuaternion.Machine
