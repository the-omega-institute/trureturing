import D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Ring

/-!
# The Fibonacci fibre of Hida's additive Euclid coding

The digit at zero-based index `i` is `Nat.fib (i + 1)`. The first five
branches are inverted explicitly, and the remaining orbit is a fixed point
of a contraction on bounded real sequences.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HidaFibonacciPrefix

open D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation (Realizes)

/-- Inverting the five affine branches with digits `1, 1, 2, 3, 5` fixes each
preceding coordinate in terms of `t` and `u`. -/
theorem firstFiveBranches_iff (x₀ x₁ x₂ x₃ x₄ t u : ℝ) :
    (x₂ = x₀ + x₁ - 1 ∧ x₃ = x₁ + x₂ - 1 ∧ x₄ = x₂ + 2 * x₃ - 1 ∧
      t = x₃ + 3 * x₄ - 1 ∧ u = x₄ + 5 * t - 1) ↔
    (x₀ = 14 - 90 * t + 17 * u ∧ x₁ = -7 + 53 * t - 10 * u ∧
      x₂ = 6 - 37 * t + 7 * u ∧ x₃ = -2 + 16 * t - 3 * u ∧ x₄ = 1 - 5 * t + u) := by
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, h₄⟩
    have hx₄ : x₄ = 1 - 5 * t + u := by linarith only [h₄]
    have hx₃ : x₃ = -2 + 16 * t - 3 * u := by linarith only [h₃, hx₄]
    have hx₂ : x₂ = 6 - 37 * t + 7 * u := by linarith only [h₂, hx₃, hx₄]
    have hx₁ : x₁ = -7 + 53 * t - 10 * u := by linarith only [h₁, hx₂, hx₃]
    have hx₀ : x₀ = 14 - 90 * t + 17 * u := by linarith only [h₀, hx₁, hx₂]
    exact ⟨hx₀, hx₁, hx₂, hx₃, hx₄⟩
  · rintro ⟨hx₀, hx₁, hx₂, hx₃, hx₄⟩
    rw [hx₀, hx₁, hx₂, hx₃, hx₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Given the branch equations and `0 < u ≤ 3/20`, the two affine inequalities
are equivalent to the entire initial ordering, including the junction `u < t`. -/
theorem initialOrdering_iff {x₀ x₁ x₂ x₃ x₄ t u : ℝ}
    (hu : 0 < u) (huMax : u ≤ 3 / 20)
    (hsteps : x₂ = x₀ + x₁ - 1 ∧ x₃ = x₁ + x₂ - 1 ∧ x₄ = x₂ + 2 * x₃ - 1 ∧
      t = x₃ + 3 * x₄ - 1 ∧ u = x₄ + 5 * t - 1) :
    (0 < u ∧ u < t ∧ t < x₄ ∧ x₄ < x₃ ∧ x₃ < x₂ ∧ x₂ < x₁ ∧ x₁ ≤ x₀ ∧ x₀ < 1) ↔
      (13 < 90 * t - 17 * u ∧ 143 * t - 27 * u ≤ 21) := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hx₄⟩ :=
    (firstFiveBranches_iff x₀ x₁ x₂ x₃ x₄ t u).mp hsteps
  rw [hx₀, hx₁, hx₂, hx₃, hx₄]
  constructor
  · rintro ⟨_, _, _, _, _, _, h₁₀, h₀⟩
    exact ⟨by linarith only [h₀], by linarith only [h₁₀]⟩
  · rintro ⟨hR, hS⟩
    refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [hR, huMax]
    · linarith only [hS, huMax]
    · linarith only [hR, huMax]
    · linarith only [hS, huMax]
    · linarith only [hR]
    · linarith only [hS]
    · linarith only [hR]

/-- Every realized Fibonacci orbit has its entire tail from `x 5` in `(0, 1/5)`.
The digit `8` at index `5` also bounds `x 6` by `3/20`. -/
theorem tailBox_of_realizes {x : ℕ → ℝ}
    (hx : Realizes (fun i => Nat.fib (i + 1)) x) :
    (∀ j : ℕ, 0 < x (j + 5) ∧ x (j + 5) < 1 / 5) ∧ x 6 ≤ 3 / 20 := by
  unfold Realizes at hx
  obtain ⟨_, h₁₀, _, step⟩ := hx
  have h₀ := (step 0).2.2.1
  have h₁ := (step 1).2.2.1
  have h₂ := (step 2).2.2.1
  have h₃ := (step 3).2.2.1
  have h₄ := (step 4).2.2.1
  have h₅ := (step 5).2.2.1
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  obtain ⟨hx₀, hx₁, _, _, _⟩ :=
    (firstFiveBranches_iff (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)).mp
      ⟨h₀, h₁, h₂, h₃, h₄⟩
  have h₆₅ : x 6 < x 5 := (step 4).2.1
  have h116 : 116 * x 5 < 21 := by linarith only [hx₀, hx₁, h₁₀, h₆₅]
  have ht : x 5 < (1 / 5 : ℝ) := by linarith only [h116]
  constructor
  · intro j
    induction j with
    | zero => exact ⟨(step 3).1, ht⟩
    | succ j ih =>
      have next := step (j + 4)
      exact ⟨next.1, next.2.1.trans ih.2⟩
  · have h₇₅ : x 7 < x 5 := (step 5).2.1.trans h₆₅
    linarith only [h₅, h₇₅]

end HidaFibonacciPrefix

namespace HidaFibonacciTail

open scoped BoundedContinuousFunction

abbrev Parameter := ↥(Set.Icc (0 : ℝ) (1 / 5))
abbrev Sequences := ℕ →ᵇ Parameter

/-- A real sequence in the closed tail box with the prescribed zeroth coordinate. -/
def IsTail (t : ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, z j ∈ Set.Icc (0 : ℝ) (1 / 5)) ∧ z 0 = t ∧
    ∀ j : ℕ, z (j + 1) = (1 - z j + z (j + 2)) / (Nat.fib (j + 6) : ℝ)

private theorem digit_ge_eight (j : ℕ) : (8 : ℝ) ≤ (Nat.fib (j + 6) : ℝ) := by
  have h₆ : 8 = Nat.fib 6 := by norm_num
  have h : 8 ≤ Nat.fib (j + 6) := h₆.le.trans (Nat.fib_mono (Nat.le_add_left 6 j))
  exact_mod_cast h

private theorem digit_pos (j : ℕ) : (0 : ℝ) < (Nat.fib (j + 6) : ℝ) :=
  lt_of_lt_of_le (by norm_num) (digit_ge_eight j)

private theorem interval_dist_le (p q : Parameter) : dist p q ≤ (1 / 5 : ℝ) := by
  change dist (p : ℝ) (q : ℝ) ≤ _
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [p.property.1, q.property.2],
    by linarith only [p.property.2, q.property.1]⟩

private noncomputable def sequenceOf (z : ℕ → Parameter) : Sequences :=
  BoundedContinuousFunction.mkOfDiscrete z (1 / 5) (fun i j => interval_dist_le (z i) (z j))

private noncomputable def coordinate (t : Parameter) (z : Sequences) : ℕ → Parameter
  | 0 => t
  | j + 1 =>
    ⟨(1 - (z j : ℝ) + (z (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ), by
      have hj := (z j).property
      have hk := (z (j + 2)).property
      change 0 ≤ (1 - (z j : ℝ) + (z (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ) ∧
        (1 - (z j : ℝ) + (z (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ) ≤ 1 / 5
      constructor
      · exact div_nonneg (by linarith only [hj.2, hk.1]) (digit_pos j).le
      · apply (div_le_iff₀ (digit_pos j)).mpr
        linarith only [hj.1, hk.2, digit_ge_eight j]⟩

private noncomputable def operator (t : Parameter) (z : Sequences) : Sequences :=
  sequenceOf (coordinate t z)

/-- The update at each successor coordinate contracts uniformly, even for different parameters. -/
private theorem successor_dist_le (s t : Parameter) (z w : Sequences) (j : ℕ) :
    dist (operator s z (j + 1)) (operator t w (j + 1)) ≤ (1 / 4 : ℝ) * dist z w := by
  have pointwise (i : ℕ) : |(z i : ℝ) - (w i : ℝ)| ≤ dist z w := by
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) i
    change dist (z i : ℝ) (w i : ℝ) ≤ dist z w at h
    simpa only [Real.dist_eq] using h
  change dist
    ((1 - (z j : ℝ) + (z (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ))
    ((1 - (w j : ℝ) + (w (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ)) ≤ _
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (digit_pos j)]
  apply (div_le_iff₀ (digit_pos j)).mpr
  obtain ⟨hlo, hhi⟩ := abs_le.mp (pointwise j)
  obtain ⟨klo, khi⟩ := abs_le.mp (pointwise (j + 2))
  calc
    |(1 - (z j : ℝ) + (z (j + 2) : ℝ)) - (1 - (w j : ℝ) + (w (j + 2) : ℝ))| ≤
        2 * dist z w := by
      exact abs_le.mpr ⟨by linarith only [hhi, klo], by linarith only [hlo, khi]⟩
    _ = (1 / 4 : ℝ) * dist z w * 8 := by ring
    _ ≤ (1 / 4 : ℝ) * dist z w * (Nat.fib (j + 6) : ℝ) :=
      mul_le_mul_of_nonneg_left (digit_ge_eight j) (mul_nonneg (by norm_num) dist_nonneg)

private theorem operator_contracts (t : Parameter) :
    ContractingWith (1 / 4 : NNReal) (operator t) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  change dist (operator t z) (operator t w) ≤ (1 / 4 : ℝ) * dist z w
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro j
  cases j with
  | zero =>
    change dist t t ≤ (1 / 4 : ℝ) * dist z w
    rw [dist_self]
    exact mul_nonneg (by norm_num) dist_nonneg
  | succ j => exact successor_dist_le t t z w j

local instance : CompleteSpace Parameter :=
  (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) (1 / 5))).isComplete.completeSpace_coe

local instance : Nonempty Sequences :=
  ⟨BoundedContinuousFunction.const ℕ ⟨0, by constructor <;> norm_num⟩⟩

/-- The fixed point of the tail update in the sup metric. -/
noncomputable def tail (t : Parameter) : Sequences :=
  ContractingWith.fixedPoint (operator t) (operator_contracts t)

private theorem tail_fixed (t : Parameter) : operator t (tail t) = tail t :=
  (operator_contracts t).fixedPoint_isFixedPt

private theorem tail_zero (t : Parameter) : tail t 0 = t :=
  (congrArg (fun z : Sequences => z 0) (tail_fixed t)).symm

theorem tail_isTail (t : Parameter) : IsTail (t : ℝ) (fun j => (tail t j : ℝ)) := by
  refine ⟨fun j => (tail t j).property, congrArg (fun p : Parameter => (p : ℝ)) (tail_zero t), ?_⟩
  intro j
  exact (congrArg (fun z : Sequences => (z (j + 1) : ℝ)) (tail_fixed t)).symm

theorem eq_tail_of_isTail (t : Parameter) {z : ℕ → ℝ} (hz : IsTail (t : ℝ) z) :
    z = fun j => (tail t j : ℝ) := by
  let w : Sequences := sequenceOf (fun j => ⟨z j, hz.1 j⟩)
  have hw : Function.IsFixedPt (operator t) w := by
    change operator t w = w
    apply BoundedContinuousFunction.ext
    intro j
    apply Subtype.ext
    cases j with
    | zero =>
      change (t : ℝ) = z 0
      exact hz.2.1.symm
    | succ j =>
      change (1 - z j + z (j + 2)) / (Nat.fib (j + 6) : ℝ) = z (j + 1)
      exact (hz.2.2 j).symm
  have h := (operator_contracts t).fixedPoint_unique' hw (tail_fixed t)
  exact congrArg (fun f : Sequences => fun j => (f j : ℝ)) h

/-- Every parameter in the closed interval has exactly one real tail in the box. -/
theorem existsUnique_tail {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 5)) :
    ∃! z : ℕ → ℝ, IsTail t z := by
  let b : Parameter := ⟨t, ht⟩
  exact ⟨(fun j => (tail b j : ℝ)), tail_isTail b, fun _ hz => eq_tail_of_isTail b hz⟩

theorem tail_succ_bounds (t : Parameter) (j : ℕ) :
    (4 / 5 : ℝ) / (Nat.fib (j + 6) : ℝ) ≤ (tail t (j + 1) : ℝ) ∧
      (tail t (j + 1) : ℝ) ≤ (6 / 5 : ℝ) / (Nat.fib (j + 6) : ℝ) := by
  have h := tail_isTail t
  have hstep : (tail t (j + 1) : ℝ) =
      (1 - (tail t j : ℝ) + (tail t (j + 2) : ℝ)) / (Nat.fib (j + 6) : ℝ) := h.2.2 j
  rw [hstep]
  constructor
  · apply (div_le_div_iff_of_pos_right (digit_pos j)).mpr
    linarith only [(h.1 j).2, (h.1 (j + 2)).1]
  · apply (div_le_div_iff_of_pos_right (digit_pos j)).mpr
    linarith only [(h.1 j).1, (h.1 (j + 2)).2]

theorem tail_one_bounds (t : Parameter) : 0 < (tail t 1 : ℝ) ∧ (tail t 1 : ℝ) ≤ 3 / 20 := by
  have h := tail_succ_bounds t 0
  norm_num at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The full tail preserves parameter distance in the sup metric. -/
theorem dist_tail_eq (s t : Parameter) : dist (tail s) (tail t) = dist s t := by
  have h₀ : dist (tail s 0) (tail t 0) = dist s t := by rw [tail_zero s, tail_zero t]
  have hmax : dist (tail s) (tail t) ≤
      max (dist s t) ((1 / 4 : ℝ) * dist (tail s) (tail t)) := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro j
    cases j with
    | zero => exact h₀.le.trans (le_max_left _ _)
    | succ j =>
      have h := successor_dist_le s t (tail s) (tail t) j
      rw [tail_fixed s, tail_fixed t] at h
      exact h.trans (le_max_right _ _)
  apply le_antisymm
  · rcases le_max_iff.mp hmax with h | h
    · exact h
    · linarith only [h, (dist_nonneg : 0 ≤ dist s t)]
  · rw [← h₀]
    exact BoundedContinuousFunction.dist_coe_le_dist 0

theorem tail_lipschitz : LipschitzWith 1 tail :=
  LipschitzWith.mk_one fun s t => (dist_tail_eq s t).le

theorem tail_apply_lipschitz (s t : Parameter) (j : ℕ) :
    |(tail s j : ℝ) - (tail t j : ℝ)| ≤ |(s : ℝ) - (t : ℝ)| := by
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := tail s) (g := tail t) j
  rw [dist_tail_eq] at h
  change dist (tail s j : ℝ) (tail t j : ℝ) ≤ dist (s : ℝ) (t : ℝ) at h
  simpa only [Real.dist_eq] using h

/-- Taking a convex combination of parameters takes the same combination of all tail entries. -/
theorem tail_affine (s t b : Parameter) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hb : (b : ℝ) = (1 - r) * (s : ℝ) + r * (t : ℝ)) (j : ℕ) :
    (tail b j : ℝ) = (1 - r) * (tail s j : ℝ) + r * (tail t j : ℝ) := by
  let z : ℕ → ℝ := fun k => (1 - r) * (tail s k : ℝ) + r * (tail t k : ℝ)
  have hs := tail_isTail s
  have ht := tail_isTail t
  have h₁ : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  have hz : IsTail (b : ℝ) z := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      change 0 ≤ z k ∧ z k ≤ (1 / 5 : ℝ)
      dsimp only [z]
      refine ⟨add_nonneg (mul_nonneg h₁ (hs.1 k).1) (mul_nonneg hr₀ (ht.1 k).1), ?_⟩
      calc
        _ ≤ (1 - r) * (1 / 5) + r * (1 / 5) :=
          add_le_add (mul_le_mul_of_nonneg_left (hs.1 k).2 h₁)
            (mul_le_mul_of_nonneg_left (ht.1 k).2 hr₀)
        _ = 1 / 5 := by ring
    · change (1 - r) * (tail s 0 : ℝ) + r * (tail t 0 : ℝ) = (b : ℝ)
      rw [tail_zero s, tail_zero t]
      exact hb.symm
    · intro k
      let d : ℝ := Nat.fib (k + 6)
      have hd : d ≠ 0 := (digit_pos k).ne'
      have hsMul : (tail s (k + 1) : ℝ) * d = 1 - (tail s k : ℝ) + (tail s (k + 2) : ℝ) :=
        (eq_div_iff hd).mp (hs.2.2 k)
      have htMul : (tail t (k + 1) : ℝ) * d = 1 - (tail t k : ℝ) + (tail t (k + 2) : ℝ) :=
        (eq_div_iff hd).mp (ht.2.2 k)
      change z (k + 1) = (1 - z k + z (k + 2)) / d
      apply (eq_div_iff hd).mpr
      dsimp only [z]
      calc
        _ = (1 - r) * ((tail s (k + 1) : ℝ) * d) + r * ((tail t (k + 1) : ℝ) * d) :=
          by ring
        _ = _ := by rw [hsMul, htMul]; ring
  exact congrFun (eq_tail_of_isTail b hz).symm j

/-- Each coordinate, in particular `u(t) = z_1(t)`, has an affine formula on the interval. -/
theorem tail_exists_affine (j : ℕ) :
    ∃ c m : ℝ, |m| ≤ 1 ∧ ∀ t : Parameter, (tail t j : ℝ) = c + m * (t : ℝ) := by
  let left : Parameter := ⟨0, by constructor <;> norm_num⟩
  let right : Parameter := ⟨1 / 5, by constructor <;> norm_num⟩
  let c : ℝ := tail left j
  let e : ℝ := tail right j
  refine ⟨c, 5 * (e - c), ?_, ?_⟩
  · have h := tail_apply_lipschitz right left j
    change |e - c| ≤ |(1 / 5 : ℝ) - 0| at h
    rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] at h
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    linarith only [h]
  · intro t
    have hr₀ : 0 ≤ 5 * (t : ℝ) := by linarith only [t.property.1]
    have hr₁ : 5 * (t : ℝ) ≤ 1 := by linarith only [t.property.2]
    have hb : (t : ℝ) = (1 - 5 * (t : ℝ)) * (left : ℝ) + 5 * (t : ℝ) * (right : ℝ) := by
      change (t : ℝ) = (1 - 5 * (t : ℝ)) * 0 + 5 * (t : ℝ) * (1 / 5)
      ring
    calc
      (tail t j : ℝ) = (1 - 5 * (t : ℝ)) * c + 5 * (t : ℝ) * e :=
        tail_affine left right t hr₀ hr₁ hb j
      _ = c + (5 * (e - c)) * (t : ℝ) := by ring

end HidaFibonacciTail
