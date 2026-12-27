/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact range of the sum of the innovations at a fixed length and Gram ratio. -/

/-
admission_basis: escape-witness
sum_prod_bounds: content.  escape_witness: `(1 - t)(1 - ∏ tᵢ)` is the gap added by one more factor,
  and Bernoulli's inequality compares the powers of two successive means.
clock_id_bounds: bind-only, from sum_prod_bounds and the product formula.
  Consumer: clock_id_values.
clock_id_values: content.  escape_witness: the sequences with one entry `D^(1 - m s / n)` and
  `m = n - 1` entries `D^(s / n)` have product `D`, and their sums join the two bounds.
Direct frozen dependencies: none.  The first inequality of sum_prod_bounds is known over the reals,
  without the case of equality: JordanCototientRecordLimitInfinity.one_sub_prod_le_sum.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The plain sum of the innovations

For `f t = t` the clock `T(L) = ∑ tᵢ` is the sum of the innovations.  It depends on the order of the
list.  With `D = ∏ tᵢ` the Gram ratio of the list and `n` its length, `T ≤ n - 1 + D` with equality
exactly if at most one `tᵢ` differs from `1`, and `D ≤ (T / n) ^ n` with equality exactly if all
`tᵢ` are equal.  Over the reals, linearly independent lists of length `n` exist for `dim V ≥ n + 1`.
Their Gram ratios `D` fill the interval `(0, 1]`, and for a fixed `D` the values of `T` fill the
interval from `n D^(1/n)` to `n - 1 + D`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum

open Submodule Module Set
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks

section lists
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma prod_Icc {l : List K} (h : ∀ t ∈ l, t ∈ Icc (0 : K) 1) :
    l.prod ∈ Icc (0 : K) 1 ∧ (l.prod = 1 ↔ l.countP (· ≠ 1) = 0) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih h.2
    obtain ⟨h4, h5⟩ := h.1
    have h6 : t * l.prod ≤ t := mul_le_of_le_one_right h4 h2
    refine ⟨by rw [List.prod_cons]; exact ⟨mul_nonneg h4 h1, h6.trans h5⟩, ?_⟩
    rw [List.prod_cons, List.countP_cons]
    constructor
    · intro h7
      have h8 : t = 1 := le_antisymm h5 (h7 ▸ h6)
      subst h8
      simpa using h3.1 (by simpa using h7)
    · intro h7
      have h8 : t = 1 := by
        by_contra h8
        simp [h8] at h7
      subst h8
      rw [one_mul]
      exact h3.2 (by simpa using h7)

private lemma sum_le_of_mem_Icc {l : List K} (h : ∀ t ∈ l, t ∈ Icc (0 : K) 1) :
    l.sum ≤ l.length - 1 + l.prod ∧
      (l.sum = l.length - 1 + l.prod ↔ l.countP (· ≠ 1) ≤ 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h1, h2⟩ := ih h.2
    obtain ⟨⟨h3, h4⟩, h5⟩ := prod_Icc h.2
    obtain ⟨h6, h7⟩ := h.1
    have h8 : 0 ≤ (1 - t) * (1 - l.prod) := mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h4)
    simp only [List.sum_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.countP_cons]
    refine ⟨by nlinarith, ?_⟩
    by_cases ht : t = 1
    · subst ht
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, add_zero,
        one_mul]
      rw [← h2]
      constructor <;> intro h <;> linarith
    · simp only [ne_eq, ht, not_false_eq_true, decide_true, ite_true, Nat.le_zero,
        add_le_iff_nonpos_left]
      rw [← h5]
      constructor
      · intro h9
        have h10 : (1 - t) * (1 - l.prod) = 0 := le_antisymm (by nlinarith) h8
        rcases mul_eq_zero.1 h10 with h | h
        · exact absurd (sub_eq_zero.1 h).symm ht
        · exact (sub_eq_zero.1 h).symm
      · intro h9
        have h10 : l.sum = l.length - 1 + l.prod := h2.2 (by
          have := h5.1 h9
          simp only [ne_eq] at this ⊢
          omega)
        rw [h10, h9]
        ring

private lemma bernoulli {y m : K} (hy : 0 ≤ y) (hm : 0 < m) (n : ℕ) :
    (n + 1) * y * m ^ n ≤ y ^ (n + 1) + n * m ^ (n + 1) ∧
      (1 ≤ n → y ≠ m → (n + 1) * y * m ^ n < y ^ (n + 1) + n * m ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih.1 hy
    have h2 : (0 : K) ≤ n := Nat.cast_nonneg n
    have h3 : 0 < m ^ n := pow_pos hm n
    have h4 : 0 ≤ (n + 1) * m ^ n * (m - y) ^ 2 := by positivity
    have e : y ^ (n + 1 + 1) + (↑(n + 1) : K) * m ^ (n + 1 + 1) -
        (↑(n + 1) + 1) * y * m ^ (n + 1) =
        (y * (y ^ (n + 1) + n * m ^ (n + 1)) - y * ((n + 1) * y * m ^ n)) +
          (n + 1) * m ^ n * (m - y) ^ 2 := by
      push_cast
      ring
    refine ⟨by linarith, fun _ hne => ?_⟩
    have h5 : 0 < (n + 1) * m ^ n * (m - y) ^ 2 := by
      have : 0 < (m - y) ^ 2 := by
        have := sub_ne_zero.2 hne.symm
        positivity
      positivity
    linarith

private lemma prod_le_mean_pow_of_pos {l : List K} (h : ∀ t ∈ l, 0 < t) :
    l.prod ≤ (l.sum / l.length) ^ l.length ∧
      (l.prod = (l.sum / l.length) ^ l.length ↔ ∀ s ∈ l, ∀ t ∈ l, s = t) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · simp
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h1, h2⟩ := ih h.2
    have hn : 1 ≤ l.length := List.length_pos_iff.2 hl'
    have hn0 : (0 : K) < l.length := by exact_mod_cast hn
    have hs : 0 < l.sum := List.sum_pos _ h.2 hl'
    set n := l.length with hnd
    set m := l.sum / n with hm
    have hm0 : 0 < m := div_pos hs hn0
    set y := (t + l.sum) / (n + 1) with hy
    have hn1 : (0 : K) < n + 1 := by linarith
    have hy0 : 0 < y := div_pos (add_pos h.1 hs) hn1
    have ht : t = (n + 1) * y - n * m := by
      rw [hy, hm, mul_div_cancel₀ _ hn1.ne', mul_div_cancel₀ _ hn0.ne']
      ring
    obtain ⟨h3, h4⟩ := bernoulli hy0.le hm0 n
    have e : t * m ^ n = (n + 1) * y * m ^ n - n * m ^ (n + 1) := by
      rw [ht]; ring
    have h5 : t * l.prod ≤ t * m ^ n := mul_le_mul_of_nonneg_left h1 h.1.le
    have hmean : ∀ c : K, (∀ s ∈ l, s = c) → m = c := fun c hc => by
      rw [hm, List.eq_replicate_of_mem hc, List.sum_replicate, nsmul_eq_mul, ← hnd]
      field_simp
    simp only [List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ← hnd,
      ← hy]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h6
      have h7 : y = m := by
        by_contra hne
        have := h4 hn hne
        linarith
      have h8 : t = m := by rw [ht, h7]; ring
      have h9 : l.prod = m ^ n := by
        refine le_antisymm h1 (le_of_mul_le_mul_left ?_ h.1)
        linarith
      have h10 := h2.1 h9
      have h11 : ∀ s ∈ l, s = m := fun s hs => (hmean s fun r hr => h10 r hr s hs).symm
      simp only [List.mem_cons]
      rintro a (rfl | ha) b (rfl | hb)
      · rfl
      · rw [h8, h11 b hb]
      · rw [h8, h11 a ha]
      · exact h10 a ha b hb
    · intro h6
      have h7 : ∀ s ∈ l, s = t := fun s hs =>
        h6 s (List.mem_cons_of_mem _ hs) t List.mem_cons_self
      have h8 : m = t := hmean t h7
      have h9 : y = t := by
        have : (n + 1) * y = (n + 1) * t := by linarith [h8 ▸ ht]
        exact mul_left_cancel₀ hn1.ne' this
      rw [h2.2 fun a ha b hb => (h7 a ha).trans (h7 b hb).symm, h8, h9]
      ring

private lemma prod_le_mean_pow {l : List K} (h : ∀ t ∈ l, 0 ≤ t) :
    l.prod ≤ (l.sum / l.length) ^ l.length ∧
      (l.prod = (l.sum / l.length) ^ l.length ↔ ∀ s ∈ l, ∀ t ∈ l, s = t) := by
  by_cases h0 : (0 : K) ∈ l
  · have hl : l.length ≠ 0 := (List.length_pos_of_mem h0).ne'
    have hl' : (l.length : K) ≠ 0 := Nat.cast_ne_zero.2 hl
    have h1 : 0 ≤ l.sum / l.length := div_nonneg (List.sum_nonneg h) (Nat.cast_nonneg _)
    rw [List.prod_eq_zero_iff.2 h0]
    refine ⟨pow_nonneg h1 _, ?_⟩
    rw [eq_comm, pow_eq_zero_iff hl, div_eq_zero_iff, or_iff_left hl']
    constructor
    · intro h2 s hs t ht
      rw [List.all_zero_of_le_zero_le_of_sum_eq_zero h h2 hs,
        List.all_zero_of_le_zero_le_of_sum_eq_zero h h2 ht]
    · intro h2
      exact List.sum_eq_zero fun t ht => h2 t ht 0 h0
  · exact prod_le_mean_pow_of_pos fun t ht =>
      lt_of_le_of_ne (h t ht) fun h1 => h0 (h1 ▸ ht)

/-- **Two inequalities for a sum and a product.** Let `t₁, …, tₙ` be elements of an ordered field.
If they lie in `[0, 1]`, then `∑ tᵢ ≤ n - 1 + ∏ tᵢ`, with equality iff at most one `tᵢ` differs
from `1`. If they are nonnegative, then `∏ tᵢ ≤ ((∑ tᵢ) / n) ^ n`, with equality iff all `tᵢ` are
equal. For `n = 0` both sides of the second inequality are `1`. -/
theorem sum_prod_bounds (l : List K) :
    ((∀ t ∈ l, t ∈ Icc (0 : K) 1) → l.sum ≤ l.length - 1 + l.prod ∧
      (l.sum = l.length - 1 + l.prod ↔ l.countP (· ≠ 1) ≤ 1)) ∧
    ((∀ t ∈ l, 0 ≤ t) → l.prod ≤ (l.sum / l.length) ^ l.length ∧
      (l.prod = (l.sum / l.length) ^ l.length ↔ ∀ s ∈ l, ∀ t ∈ l, s = t)) :=
  ⟨sum_le_of_mem_Icc, prod_le_mean_pow⟩

end lists

private lemma innovations_length {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (U : Submodule K V) (L : List V) :
    (innovations B U L).length = L.length := by
  induction L generalizing U with
  | nil => rfl
  | cons x L ih => simp [innovations, ih]

/-- **Bounds for the sum of the innovations.** For every list of length `n`, `T(L) ≤ n - 1 + D(L)`,
with equality iff at most one innovation differs from `1`, and `D(L) ≤ (T(L) / n) ^ n`, with
equality iff all innovations are equal. -/
theorem clock_id_bounds {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {o : V} (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0) (L : List V) :
    (clock B o id L ≤ L.length - 1 + gramRatio B o L ∧
      (clock B o id L = L.length - 1 + gramRatio B o L ↔
        (innovations B (span K {o}) L).countP (· ≠ 1) ≤ 1)) ∧
    gramRatio B o L ≤ (clock B o id L / L.length) ^ L.length ∧
      (gramRatio B o L = (clock B o id L / L.length) ^ L.length ↔
        ∀ s ∈ innovations B (span K {o}) L, ∀ t ∈ innovations B (span K {o}) L, s = t) := by
  have h1 := (innovations_mem_Icc hs hp ho L).1
  rw [clock, List.map_id, ← (prod_innovations hs (fun x hx => (hp x hx).ne') ho L).1,
    ← innovations_length B (span K {o}) L]
  exact ⟨(sum_prod_bounds _).1 h1, (sum_prod_bounds _).2 fun t ht => (h1 t ht).1⟩

section real
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V} {o : V}

private lemma exists_admissible (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0)
    {c : List ℝ} (hc : ∀ t ∈ c, t ∈ Ioc (0 : ℝ) 1)
    (hV : ((c.length + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V) :
    ∃ L : List V, L.length = c.length ∧ Admissible ℝ o L ∧ gramRatio B o L = c.prod ∧
      clock B o id L = c.sum := by
  obtain ⟨L, hL, hLc⟩ := ((exists_innovations_eq_iff hs hp ho fun a ha =>
    ⟨√a, (Real.mul_self_sqrt ha).symm⟩).1 c).2 ⟨hV, hc⟩
  exact ⟨L, by rw [← hLc, innovations_length], hL,
    by rw [← (prod_innovations hs (fun x hx => (hp x hx).ne') ho L).1, hLc],
    by rw [clock, hLc, List.map_id]⟩

/-- **Values.** Over `ℝ` there is an admissible list of length `n` with Gram ratio `D` and with
`T(L) = ∑ tᵢ` equal to `T` exactly if `dim V ≥ n + 1`, `D ∈ (0, 1]` and
`T ∈ [n D^(1/n), n - 1 + D]`. -/
theorem clock_id_values (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0) (n : ℕ)
    (D T : ℝ) :
    (∃ L : List V, L.length = n ∧ Admissible ℝ o L ∧ gramRatio B o L = D ∧ clock B o id L = T) ↔
      ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V ∧ D ∈ Ioc (0 : ℝ) 1 ∧
        T ∈ Icc (n * D ^ (1 / n : ℝ)) (n - 1 + D) := by
  suffices h : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V → D ∈ Ioc (0 : ℝ) 1 →
      ((∃ L : List V, L.length = n ∧ Admissible ℝ o L ∧ gramRatio B o L = D ∧
        clock B o id L = T) ↔ T ∈ Icc (n * D ^ (1 / n : ℝ)) (n - 1 + D)) by
    refine ⟨fun h1 => ?_, fun ⟨h1, h2, h3⟩ => (h h1 h2).2 h3⟩
    obtain ⟨L, hL, hA, hDL, -⟩ := id h1
    have hV : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V := by
      simpa [hL] using LinearIndependent.cardinal_lift_le_rank hA
    obtain ⟨h2, h3⟩ := innovations_mem_Icc hs hp ho L
    have hD : D ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨hDL ▸ h3.2 hA, ?_⟩
      rw [← hDL, ← (prod_innovations hs (fun x hx => (hp x hx).ne') ho L).1]
      exact (prod_Icc h2).1.2
    exact ⟨hV, hD, (h hV hD).1 h1⟩
  rintro hV ⟨hD0, hD1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · rintro ⟨L, hL, -, hDL, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hL
      rw [← (prod_innovations hs (fun x hx => (hp x hx).ne') ho []).1] at hDL
      simp only [innovations, List.prod_nil] at hDL
      simp [clock, innovations, ← hDL]
    · rintro ⟨h1, h2⟩
      simp only [Nat.cast_zero, zero_mul, zero_sub] at h1 h2
      have h3 : D = 1 := by linarith
      have h4 : T = 0 := by linarith
      obtain ⟨L, h⟩ := exists_admissible hs hp ho (c := []) (by simp) (by simpa using hV)
      exact ⟨L, by simpa [h3, h4] using h⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨L, hL, -, hDL, rfl⟩
    obtain ⟨⟨h1, -⟩, h2⟩ := clock_id_bounds hs hp ho L
    have h3 := h2.1
    rw [hL, hDL] at h1 h3
    refine ⟨?_, h1⟩
    have hT : 0 ≤ clock B o id L := by
      rw [clock, List.map_id]
      exact List.sum_nonneg fun t ht => ((innovations_mem_Icc hs hp ho L).1 t ht).1
    have h4 := Real.rpow_le_rpow hD0.le h3 (one_div_nonneg.2 hn0.le)
    rw [one_div, Real.pow_rpow_inv_natCast (div_nonneg hT hn0.le) hn.ne', ← one_div,
      le_div_iff₀ hn0] at h4
    linarith
  · intro hT
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm] at hT hn0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    let g : ℝ → ℝ := fun s => D ^ (1 - m * (s / (m + 1))) + m * D ^ (s / (m + 1))
    have hg : ContinuousOn g (Icc 0 1) := by
      refine Continuous.continuousOn ?_
      refine (continuous_const.rpow (by fun_prop) fun _ => Or.inl hD0.ne').add
        (continuous_const.mul (continuous_const.rpow (by fun_prop) fun _ => Or.inl hD0.ne'))
    have g0 : g 0 = m + 1 - 1 + D := by simp [g]; ring
    have g1 : g 1 = (m + 1) * D ^ (1 / (m + 1) : ℝ) := by
      have : (1 : ℝ) - m * (1 / (m + 1)) = 1 / (m + 1) := by field_simp; ring
      simp only [g, this]
      ring
    have h1 := intermediate_value_Icc' zero_le_one hg
    rw [g0, g1] at h1
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h1 hT
    have e1 : 0 ≤ s / (m + 1) := div_nonneg hs0 hn0.le
    have e2 : 0 ≤ 1 - m * (s / (m + 1)) := by
      rw [sub_nonneg, ← mul_div_assoc, div_le_one hn0]
      nlinarith
    obtain ⟨L, h2, h3, h4, h5⟩ := exists_admissible hs hp ho
      (c := D ^ (1 - m * (s / (m + 1))) :: List.replicate m (D ^ (s / (m + 1)))) (by
        simp only [List.mem_cons, List.mem_replicate]
        rintro t (rfl | ⟨-, rfl⟩)
        · exact ⟨Real.rpow_pos_of_pos hD0 _, Real.rpow_le_one hD0.le hD1 e2⟩
        · exact ⟨Real.rpow_pos_of_pos hD0 _, Real.rpow_le_one hD0.le hD1 e1⟩)
      (by simpa using hV)
    refine ⟨L, by simpa using h2, h3, ?_, ?_⟩
    · rw [h4, List.prod_cons, List.prod_replicate, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le,
        ← Real.rpow_add hD0]
      have : 1 - m * (s / (m + 1)) + s / (m + 1) * m = 1 := by ring
      rw [this, Real.rpow_one]
    · rw [h5]
      simp [g]

end real

end D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationSum
