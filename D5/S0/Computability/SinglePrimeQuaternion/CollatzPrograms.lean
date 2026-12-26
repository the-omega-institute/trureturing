/- GID: D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms
   generality: G
   mirror-B: D5/B/S0/Computability/SinglePrimeQuaternion/CollatzPrograms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hurwitz programs over one odd prime run every common-slope Collatz map. -/

import D5.S0.Computability.SinglePrimeQuaternion.CounterReduction
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Intervals

/-!
# Collatz maps run by programs over one odd prime

Let `g X = A ⌊X / d⌋ + b (X mod d)` be a generalised Collatz map whose branches share the slope
`A / d`. For a split Hurwitz quaternion `π` with exchanging unit `ν`, the program
`(π⁻ᵈ π̄ᴬ, s_{d-1}, …, s_{ρ₀})` with `s_ρ = ν π ^ (b ρ) π̄ ^ (-ρ)` sends `ε π ^ X` to `ε' π ^ (g X)`
and halts when the residue of `X` modulo `d` is below `ρ₀`.

* `haltingTime_collatz` gives the halting criterion and the exact number of steps.
* `haltingTime_power` evaluates the case `d = 2`, `b = A - 1`, whose halting times grow like the
  power `log₂ A` of the height.
* `exists_program_exceeding_degree` concludes that for every odd prime no polynomial degree bounds
  the halting times of all programs of two rules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms

open scoped Quaternion
open Quaternion (normSq)
open Machine CounterReduction

/-- The common-slope Collatz map `X ↦ A ⌊X / d⌋ + b (X mod d)`. -/
def collatzMap (d A : ℕ) (b : ℕ → ℕ) (X : ℕ) : ℕ := A * (X / d) + b (X % d)

/-- The program `(π⁻ᵈ π̄ᴬ, s_{d-1}, …, s_{ρ₀})` with `s_ρ = ν π ^ (b ρ) π̄ ^ (-ρ)`. -/
def collatzProgram (π ν : ℍ[ℚ]) (d A ρ₀ : ℕ) (b : ℕ → ℕ) : List ℍ[ℚ] :=
  (π ^ (-(d : ℤ)) * star π ^ A) ::
    (List.Ico ρ₀ d).reverse.map fun ρ => ν * π ^ b ρ * star π ^ (-(ρ : ℤ))

/-! ### The two-counter machine of a Collatz map -/

private def swaps (ρ₀ d : ℕ) (b : ℕ → ℕ) : List (Bool × ℤ × ℤ) :=
  (List.Ico ρ₀ d).reverse.map fun ρ => (true, (b ρ : ℤ), -(ρ : ℤ))

private def rules (d A ρ₀ : ℕ) (b : ℕ → ℕ) : List (Bool × ℤ × ℤ) :=
  (false, -(d : ℤ), (A : ℤ)) :: swaps ρ₀ d b

private theorem collatzProgram_eq (π ν : ℍ[ℚ]) (d A ρ₀ : ℕ) (b : ℕ → ℕ) :
    collatzProgram π ν d A ρ₀ b = (rules d A ρ₀ b).map (ruleOf π ν) := by
  simp [collatzProgram, rules, swaps, ruleOf, Function.comp_def]

private theorem counterStep_cons (c : Bool × ℤ × ℤ) (L : List (Bool × ℤ × ℤ)) (x : ℤ × ℤ) :
    counterStep (c :: L) x =
      if 0 ≤ (counterMove x c).1 ∧ 0 ≤ (counterMove x c).2 then some (counterMove x c)
      else counterStep L x := by
  by_cases h : 0 ≤ (counterMove x c).1 ∧ 0 ≤ (counterMove x c).2
  · rw [ite_eq_left h, counterStep, List.map_cons, List.find?_cons_of_pos (by simpa using h)]
  · rw [ite_eq_right h, counterStep, List.map_cons, List.find?_cons_of_neg (by simpa using h),
      counterStep]

private theorem step_swaps_some (b : ℕ → ℕ) {ρ W ρ₀ : ℕ} (h0 : ρ₀ ≤ ρ) (d : ℕ) (hd : ρ < d) :
    counterStep (swaps ρ₀ d b) ((ρ : ℤ), (W : ℤ)) = some (((W + b ρ : ℕ) : ℤ), ((0 : ℕ) : ℤ)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [swaps, List.Ico.succ_top (by omega : ρ₀ ≤ d), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, counterStep_cons]
    by_cases h : ρ = d
    · subst h
      have h1 : counterMove ((ρ : ℤ), (W : ℤ)) (true, (b ρ : ℤ), -(ρ : ℤ)) =
          (((W + b ρ : ℕ) : ℤ), ((0 : ℕ) : ℤ)) := by simp [counterMove]
      rw [h1, ite_eq_left ⟨by positivity, by simp⟩]
    · rw [ite_eq_right]
      · exact ih (by omega)
      · simp only [counterMove, Bool.cond_true]
        omega

private theorem step_swaps_none (b : ℕ → ℕ) {ρ W ρ₀ : ℕ} (h0 : ρ < ρ₀) (d : ℕ) :
    counterStep (swaps ρ₀ d b) ((ρ : ℤ), (W : ℤ)) = none := by
  rw [counterStep, List.find?_eq_none]
  intro y hy
  simp only [swaps, List.map_map, List.mem_map, List.mem_reverse, List.Ico.mem] at hy
  obtain ⟨σ, hσ, rfl⟩ := hy
  have h2 : (counterMove ((ρ : ℤ), (W : ℤ)) (true, (b σ : ℤ), -(σ : ℤ))).2 < 0 := by
    simp only [counterMove, Bool.cond_true]
    omega
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact fun h => absurd h.2 (not_le.2 h2)

private theorem haltingTime_transfer (d A ρ₀ : ℕ) (b : ℕ → ℕ) (ρ m : ℕ) : ∀ W : ℕ,
    haltingTime (counterStep (rules d A ρ₀ b)) (((d * m + ρ : ℕ) : ℤ), (W : ℤ)) =
      haltingTime (counterStep (rules d A ρ₀ b)) ((ρ : ℤ), ((W + A * m : ℕ) : ℤ)) + m := by
  induction m with
  | zero => intro W; simp
  | succ m ih =>
    intro W
    have hc : counterMove (((d * (m + 1) + ρ : ℕ) : ℤ), (W : ℤ)) (false, -(d : ℤ), (A : ℤ)) =
        (((d * m + ρ : ℕ) : ℤ), ((W + A : ℕ) : ℤ)) := by
      simp only [counterMove, Bool.cond_false]
      push_cast
      ext <;> ring
    have hs : counterStep (rules d A ρ₀ b) (((d * (m + 1) + ρ : ℕ) : ℤ), (W : ℤ)) =
        some (((d * m + ρ : ℕ) : ℤ), ((W + A : ℕ) : ℤ)) := by
      rw [rules, counterStep_cons, hc, ite_eq_left ⟨by positivity, by positivity⟩]
    rw [haltingTime_eq, hs, Option.elim_some, ih (W + A),
      show W + A + A * m = W + A * (m + 1) by ring, add_assoc]
    push_cast
    rfl

private theorem haltingTime_round {d : ℕ} (hd : 0 < d) (A ρ₀ : ℕ) (b : ℕ → ℕ) (X : ℕ) :
    (X % d < ρ₀ → haltingTime (counterStep (rules d A ρ₀ b)) ((X : ℤ), ((0 : ℕ) : ℤ)) =
      ((X / d : ℕ) : ℕ∞)) ∧
    (ρ₀ ≤ X % d → haltingTime (counterStep (rules d A ρ₀ b)) ((X : ℤ), ((0 : ℕ) : ℤ)) =
      haltingTime (counterStep (rules d A ρ₀ b)) ((collatzMap d A b X : ℤ), ((0 : ℕ) : ℤ)) +
        ((X / d + 1 : ℕ) : ℕ∞)) := by
  have h1 := haltingTime_transfer d A ρ₀ b (X % d) (X / d) 0
  rw [Nat.div_add_mod, zero_add] at h1
  have hlt := Nat.mod_lt X hd
  have hfirst : ∀ W : ℕ, counterStep (rules d A ρ₀ b) (((X % d : ℕ) : ℤ), (W : ℤ)) =
      counterStep (swaps ρ₀ d b) (((X % d : ℕ) : ℤ), (W : ℤ)) := by
    intro W
    rw [rules, counterStep_cons, ite_eq_right]
    simp only [counterMove, Bool.cond_false]
    omega
  constructor
  · intro h
    rw [h1, haltingTime_eq, hfirst, step_swaps_none b h d, Option.elim_none, zero_add]
  · intro h
    rw [h1, haltingTime_eq, hfirst, step_swaps_some b h d hlt, Option.elim_some, add_assoc]
    push_cast
    rw [add_comm (1 : ℕ∞)]
    rfl

private theorem haltingTime_orbit {d : ℕ} (hd : 0 < d) (A ρ₀ : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    ∀ X : ℕ, (∀ t < n, ρ₀ ≤ (collatzMap d A b)^[t] X % d) →
      (collatzMap d A b)^[n] X % d < ρ₀ →
      haltingTime (counterStep (rules d A ρ₀ b)) ((X : ℤ), ((0 : ℕ) : ℤ)) =
        ((∑ t ∈ Finset.range n, ((collatzMap d A b)^[t] X / d + 1) +
          (collatzMap d A b)^[n] X / d : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    intro X _ h2
    rw [(haltingTime_round hd A ρ₀ b X).1 h2]
    simp
  | succ n ih =>
    intro X h1 h2
    rw [(haltingTime_round hd A ρ₀ b X).2 (h1 0 (Nat.succ_pos n)),
      ih (collatzMap d A b X) (fun t ht => h1 (t + 1) (by omega)) h2,
      ← Nat.cast_add, Finset.sum_range_succ']
    congr 1
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    ring

private theorem haltingTime_ne_top_iff {d : ℕ} (hd : 0 < d) (A ρ₀ : ℕ) (b : ℕ → ℕ) (X : ℕ) :
    haltingTime (counterStep (rules d A ρ₀ b)) ((X : ℤ), ((0 : ℕ) : ℤ)) ≠ ⊤ ↔
      ∃ n, (collatzMap d A b)^[n] X % d < ρ₀ := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    have key : ∀ N : ℕ, ∀ X : ℕ, (∀ n, ρ₀ ≤ (collatzMap d A b)^[n] X % d) → (N : ℕ∞) ≤
        haltingTime (counterStep (rules d A ρ₀ b)) ((X : ℤ), ((0 : ℕ) : ℤ)) := by
      intro N
      induction N with
      | zero => intro X _; simp
      | succ N ih =>
        intro X h
        rw [(haltingTime_round hd A ρ₀ b X).2 (h 0)]
        push_cast
        gcongr
        · exact ih _ fun n => h (n + 1)
        · exact le_add_self
    exact ENat.eq_top_iff_forall_ge.2 fun N => key N X hcon
  · intro h
    classical
    rw [haltingTime_orbit hd A ρ₀ b (Nat.find h) X (fun t ht => not_lt.1 (Nat.find_min h ht))
      (Nat.find_spec h)]
    exact ENat.natCast_ne_top _

variable {p r : ℕ} {π ν : ℍ[ℚ]}

/-- **The machine runs every common-slope Collatz map.** Let `g X = A ⌊X / d⌋ + b (X mod d)` with
`d ≥ 1`. The rules `π⁻ᵈ π̄ᴬ, s_{d-1}, …, s_{ρ₀}` form a program over `p`, of norms `p ^ (r (A - d))`
and `p ^ (r (b ρ - ρ))`. Started at `ε π ^ X` it halts exactly when some term of the orbit of `X`
under `g` has residue modulo `d` below `ρ₀`; if `X_n` is the first such term, then it halts after
exactly `∑_{t < n} (⌊X_t / d⌋ + 1) + ⌊X_n / d⌋` steps. -/
theorem haltingTime_collatz (D : SplitDatum p r π ν) (hp : p.Prime) {d : ℕ} (hd : 0 < d) (A ρ₀ : ℕ)
    (b : ℕ → ℕ) (ε : hurwitzˣ) (X : ℕ) :
    IsProgram p (collatzProgram π ν d A ρ₀ b) ∧
      normSq (π ^ (-(d : ℤ)) * star π ^ A) = (p : ℚ) ^ ((r : ℤ) * (A - d)) ∧
      (∀ ρ : ℕ, normSq (ν * π ^ b ρ * star π ^ (-(ρ : ℤ))) = (p : ℚ) ^ ((r : ℤ) * (b ρ - ρ))) ∧
      (haltingTime (step (collatzProgram π ν d A ρ₀ b)) (((ε : hurwitz) : ℍ[ℚ]) * π ^ X) ≠ ⊤ ↔
        ∃ n, (collatzMap d A b)^[n] X % d < ρ₀) ∧
      ∀ n, (∀ t < n, ρ₀ ≤ (collatzMap d A b)^[t] X % d) → (collatzMap d A b)^[n] X % d < ρ₀ →
        haltingTime (step (collatzProgram π ν d A ρ₀ b)) (((ε : hurwitz) : ℍ[ℚ]) * π ^ X) =
          ((∑ t ∈ Finset.range n, ((collatzMap d A b)^[t] X / d + 1) +
            (collatzMap d A b)^[n] X / d : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2, -, h4⟩ := haltingTime_eq_counter D hp (rules d A ρ₀ b) ε X 0
  rw [← collatzProgram_eq] at h1 h4
  rw [pow_zero, mul_one] at h4
  refine ⟨h1, ?_, fun ρ => ?_, ?_, fun n hn hn' => ?_⟩
  · have h := h2 (false, -(d : ℤ), (A : ℤ))
    rw [ruleOf, Bool.cond_false, one_mul, zpow_natCast] at h
    rw [h]
    congr 1
    ring
  · have h := h2 (true, (b ρ : ℤ), -(ρ : ℤ))
    rw [ruleOf, Bool.cond_true, zpow_natCast] at h
    rw [h]
    congr 1
  · rw [h4]
    exact haltingTime_ne_top_iff hd A ρ₀ b X
  · rw [h4]
    exact haltingTime_orbit hd A ρ₀ b n X hn hn'

/-! ### Halting times of arbitrarily large polynomial degree -/

private theorem natCast_div_two_of_odd {m : ℕ} (hm : Odd m) :
    (((m - 1) / 2 : ℕ) : ℝ) = ((m : ℝ) - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hm
  rw [show (2 * k + 1 - 1) / 2 = k by omega]
  push_cast
  ring

/-- The orbit of `2 ^ n - 1` under `X ↦ A ⌊X / 2⌋ + (A - 1)`. -/
private theorem iterate_power {A : ℕ} (hA : 1 ≤ A) (n : ℕ) : ∀ j ≤ n,
    (collatzMap 2 A fun _ => A - 1)^[j] (2 ^ n - 1) = A ^ j * 2 ^ (n - j) - 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), collatzMap]
    obtain ⟨M, hM⟩ : ∃ M, A ^ j * 2 ^ (n - (j + 1)) = M + 1 :=
      ⟨A ^ j * 2 ^ (n - (j + 1)) - 1, by
        have : 0 < A ^ j * 2 ^ (n - (j + 1)) := by positivity
        omega⟩
    have h1 : A ^ j * 2 ^ (n - j) = 2 * (M + 1) := by
      rw [← hM, show n - j = n - (j + 1) + 1 by omega, pow_succ]; ring
    have h2 : A ^ (j + 1) * 2 ^ (n - (j + 1)) = A * M + A := by
      rw [pow_succ, mul_assoc, mul_comm A, ← mul_assoc, hM]; ring
    rw [h1, h2, show (2 * (M + 1) - 1) / 2 = M by omega]
    omega

/-- **Halting times of degree `log₂ A`.** For odd `A` the two rules `π⁻² π̄ᴬ` and `ν πᴬ⁻¹ π̄⁻¹` form
a program over `p`, both of norm `p ^ (r (A - 2))`. From `ε π ^ (2 ^ n - 1)`, a start of height
`h = r (2 ^ n - 1)`, it halts after exactly `∑_{j < n} A ^ j 2 ^ (n - 1 - j) + (A ^ n - 1) / 2`
steps, where the sum equals `(A ^ n - 2 ^ n) / (A - 2)` for `A ≥ 3`. This number is at least
`((1 + h / r) ^ log₂ A - 1) / 2`. -/
theorem haltingTime_power (D : SplitDatum p r π ν) (hp : p.Prime) {A : ℕ} (hA : Odd A)
    (ε : hurwitzˣ) (n : ℕ) :
    IsProgram p [π ^ (-2 : ℤ) * star π ^ A, ν * π ^ (A - 1) * star π ^ (-1 : ℤ)] ∧
      normSq (π ^ (-2 : ℤ) * star π ^ A) = (p : ℚ) ^ ((r : ℤ) * (A - 2)) ∧
      normSq (ν * π ^ (A - 1) * star π ^ (-1 : ℤ)) = (p : ℚ) ^ ((r : ℤ) * (A - 2)) ∧
      height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) = r * (2 ^ n - 1) ∧
      haltingTime (step [π ^ (-2 : ℤ) * star π ^ A, ν * π ^ (A - 1) * star π ^ (-1 : ℤ)])
        (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) =
          ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) + (A ^ n - 1) / 2 : ℕ) : ℕ∞) ∧
      (3 ≤ A → ∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) = (A ^ n - 2 ^ n) / (A - 2)) ∧
      ((1 + (height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) : ℝ) / r) ^ Real.logb 2 A - 1) / 2
        ≤ ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) + (A ^ n - 1) / 2 : ℕ) : ℝ) := by
  have hprog : [π ^ (-2 : ℤ) * star π ^ A, ν * π ^ (A - 1) * star π ^ (-1 : ℤ)] =
      collatzProgram π ν 2 A 1 fun _ => A - 1 := rfl
  have hA1 : 1 ≤ A := hA.pos
  have horb := iterate_power hA1 n
  have hterm : ∀ j < n, ∃ M, A ^ j * 2 ^ (n - j) = 2 * (M + 1) ∧
      A ^ j * 2 ^ (n - 1 - j) = M + 1 := by
    intro j hj
    have hpos : 0 < A ^ j * 2 ^ (n - 1 - j) := by positivity
    refine ⟨A ^ j * 2 ^ (n - 1 - j) - 1, ?_, by omega⟩
    rw [Nat.sub_add_cancel hpos, show n - j = n - 1 - j + 1 by omega, pow_succ]
    ring
  obtain ⟨h1, h2, h3, -, h5⟩ :=
    haltingTime_collatz D hp two_pos A 1 (fun _ => A - 1) ε (2 ^ n - 1)
  have hheight : height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) = r * (2 ^ n - 1) := by
    have h := (haltingTime_eq_counter D hp [] ε (2 ^ n - 1) 0).2.2.1
    rw [pow_zero, mul_one] at h
    rw [h]
    push_cast [Nat.one_le_two_pow]
    ring
  refine ⟨hprog ▸ h1, h2, ?_, hheight, ?_, fun hA3 => ?_, ?_⟩
  · have h := h3 1
    rw [Nat.cast_one] at h
    rw [h]
    congr 2
    push_cast [hA1]
    ring
  · rw [hprog, h5 n]
    · congr 2
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        obtain ⟨M, h1, h2⟩ := hterm j hj
        rw [horb j hj.le, h1, h2]
        omega
      · rw [horb n le_rfl]
        simp
    · intro t ht
      obtain ⟨M, h1, -⟩ := hterm t ht
      rw [horb t ht.le, h1]
      omega
    · rw [horb n le_rfl, Nat.sub_self, pow_zero, mul_one]
      obtain ⟨k, hk⟩ := hA.pow (n := n)
      omega
  · symm
    apply Nat.div_eq_of_eq_mul_left (by omega)
    have h6 := geom_sum₂_mul (A : ℤ) 2 n
    have h7 : 2 ^ n ≤ A ^ n := Nat.pow_le_pow_left (by omega) n
    zify [h7, show 2 ≤ A by omega]
    linarith
  · have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 D.pos.ne'
    have h6 : (1 + (height p (((ε : hurwitz) : ℍ[ℚ]) * π ^ (2 ^ n - 1)) : ℝ) / r) = 2 ^ n := by
      rw [hheight]
      push_cast
      field_simp
      ring
    have h7 : ((2 : ℝ) ^ n) ^ Real.logb 2 A = (A : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hA.pos), Real.rpow_natCast]
    rw [h6, h7, Nat.cast_add, natCast_div_two_of_odd hA.pow, Nat.cast_pow]
    have : (0 : ℝ) ≤ ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- **No uniform polynomial degree.** For every odd prime `p` and every real `γ` there is a program
of two rules over `p`, both of norm a positive power of `p`, whose halting times violate every bound
`T(Ψ) ≤ C (1 + h(Ψ)) ^ γ`. -/
theorem exists_program_exceeding_degree {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (γ : ℝ) :
    ∃ q₁ q₂ : ℍ[ℚ], IsProgram p [q₁, q₂] ∧ 0 < height p q₁ ∧ 0 < height p q₂ ∧
      ∀ C : ℝ, ∃ Ψ ∈ hurwitz, Ψ ≠ 0 ∧ ∃ T : ℕ, haltingTime (step [q₁, q₂]) Ψ = T ∧
        C * (1 + height p Ψ) ^ γ < T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₀, a₁, a₂, r, -, -, -, -, D⟩ := exists_splitDatum hp h2
  generalize (⟨a₀, a₁, a₂, 0⟩ : ℍ[ℚ]) = π at D
  generalize (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) = ν at D
  have hπ : π ≠ 0 := by
    rw [← Quaternion.normSq_ne_zero, D.normSq_eq]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  set G : ℝ := max γ 0 with hG
  have hG0 : 0 ≤ G := le_max_right _ _
  set B : ℝ := 2 ^ G with hB
  have hB1 : 1 ≤ B := Real.one_le_rpow one_le_two hG0
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = 2 * (⌈B⌉₊ + 1) + 1 := ⟨_, rfl⟩
  have hA : Odd A := ⟨_, hAdef⟩
  have hA3 : 3 ≤ A := by omega
  have hAB : 2 * B ≤ A := by
    have := Nat.le_ceil B
    rw [hAdef]
    push_cast
    linarith
  have hr0 : 0 < r := D.pos
  have hpos : 0 < (r : ℤ) * (A - 2) := mul_pos (by exact_mod_cast hr0) (by omega)
  have hheight : ∀ {q : ℍ[ℚ]} {e : ℤ}, normSq q = (p : ℚ) ^ e → height p q = e := by
    intro q e he
    rw [height, he, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]
  obtain ⟨h1, h3, h4, -⟩ := haltingTime_power D hp hA 1 0
  refine ⟨_, _, h1, by rwa [hheight h3], by rwa [hheight h4], fun C => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (|C| * (r : ℝ) ^ G) + 1) one_lt_two
  obtain ⟨-, -, -, hh, hT, -, -⟩ := haltingTime_power D hp hA 1 n
  simp only [Units.val_one, OneMemClass.coe_one, one_mul] at hT hh
  refine ⟨π ^ (2 ^ n - 1), hurwitz.pow_mem D.mem _, pow_ne_zero _ hπ, _, hT, ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hcast : ((height p (π ^ (2 ^ n - 1)) : ℤ) : ℝ) = r * (2 ^ n - 1) := by
    rw [hh]
    push_cast
    ring
  rw [hcast]
  have hbase : (1 : ℝ) ≤ 1 + r * (2 ^ n - 1) := by nlinarith
  have hbase' : 1 + (r : ℝ) * (2 ^ n - 1) ≤ r * 2 ^ n := by linarith
  have h5 : (1 + (r : ℝ) * (2 ^ n - 1)) ^ γ ≤ (r : ℝ) ^ G * B ^ n := by
    calc (1 + (r : ℝ) * (2 ^ n - 1)) ^ γ ≤ (1 + (r : ℝ) * (2 ^ n - 1)) ^ G :=
          Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)
      _ ≤ (r * 2 ^ n) ^ G := Real.rpow_le_rpow (by linarith) hbase' hG0
      _ = (r : ℝ) ^ G * B ^ n := by
        rw [Real.mul_rpow (by linarith) (by positivity), hB, ← Real.rpow_natCast 2 n,
          ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) G, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
  have hBn : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB1
  have hrG : (0 : ℝ) ≤ (r : ℝ) ^ G := Real.rpow_nonneg (by linarith) _
  have h6 : C * (1 + (r : ℝ) * (2 ^ n - 1)) ^ γ ≤ |C| * ((r : ℝ) ^ G * B ^ n) := by
    have h7 : (0 : ℝ) ≤ (1 + (r : ℝ) * (2 ^ n - 1)) ^ γ := Real.rpow_nonneg (by linarith) _
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) h7).trans
      (mul_le_mul_of_nonneg_left h5 (abs_nonneg C))
  have h8 : (2 : ℝ) ^ n * B ^ n ≤ (A : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hAB n
  have h9 : ((A : ℝ) ^ n - 1) / 2 ≤
      ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) + (A ^ n - 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, natCast_div_two_of_odd hA.pow, Nat.cast_pow]
    have : (0 : ℝ) ≤ ((∑ j ∈ Finset.range n, A ^ j * 2 ^ (n - 1 - j) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have h10 : 1 < (2 ^ n - 2 * (|C| * (r : ℝ) ^ G)) * B ^ n := by
    have : 1 < 2 ^ n - 2 * (|C| * (r : ℝ) ^ G) := by linarith
    nlinarith
  nlinarith

end D5.S0.Computability.SinglePrimeQuaternion.CollatzPrograms
