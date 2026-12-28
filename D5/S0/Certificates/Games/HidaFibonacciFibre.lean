/- GID: D5/S0/Certificates/Games/HidaFibonacciFibre
   generality: I
   mirror-B: D5/B/S0/Certificates/Games/HidaFibonacciFibre
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Hida's infinite Fibonacci code has a nondegenerate half-open segment as its fibre. -/

/- result: proof_shape: content; escape_witness: exists_level_roots.
   admission_basis: open-problem-resolution (#47918; Proved)
   Direct frozen dependency: D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes
     statement_id: sha256:6b215221ccca52da3f3865ed360890ec6ce775e78f2ae4a67251f05ae4ba809e. -/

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

namespace D5.S0.Certificates.Games.HidaFibonacciFibre

open scoped BoundedContinuousFunction
open D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation (Realizes)

/-- Inverting the five affine branches with digits `1, 1, 2, 3, 5` fixes each
preceding coordinate in terms of `t` and `u`. -/
private theorem firstFiveBranches_iff (x₀ x₁ x₂ x₃ x₄ t u : ℝ) :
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

/-- The affine bounds give the entire initial ordering, including the junction `u < t`. -/
private theorem initialOrdering_of_bounds {x₀ x₁ x₂ x₃ x₄ t u : ℝ}
    (hu : 0 < u) (huMax : u ≤ 3 / 20)
    (hsteps : x₂ = x₀ + x₁ - 1 ∧ x₃ = x₁ + x₂ - 1 ∧ x₄ = x₂ + 2 * x₃ - 1 ∧
      t = x₃ + 3 * x₄ - 1 ∧ u = x₄ + 5 * t - 1)
    (hbounds : 13 < 90 * t - 17 * u ∧ 143 * t - 27 * u ≤ 21) :
    0 < u ∧ u < t ∧ t < x₄ ∧ x₄ < x₃ ∧ x₃ < x₂ ∧ x₂ < x₁ ∧ x₁ ≤ x₀ ∧ x₀ < 1 := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hx₄⟩ :=
    (firstFiveBranches_iff x₀ x₁ x₂ x₃ x₄ t u).mp hsteps
  rw [hx₀, hx₁, hx₂, hx₃, hx₄]
  obtain ⟨hR, hS⟩ := hbounds
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hR, huMax]
  · linarith only [hS, huMax]
  · linarith only [hR, huMax]
  · linarith only [hS, huMax]
  · linarith only [hR]
  · linarith only [hS]
  · linarith only [hR]

/-- Every realized Fibonacci orbit has its entire tail from `x 5` in `(0, 1/5)`. -/
private theorem tailBox_of_realizes {x : ℕ → ℝ}
    (hx : Realizes (fun i => Nat.fib (i + 1)) x) :
    ∀ j : ℕ, 0 < x (j + 5) ∧ x (j + 5) < 1 / 5 := by
  unfold Realizes at hx
  obtain ⟨_, h₁₀, _, step⟩ := hx
  have h₀ := (step 0).2.2.1
  have h₁ := (step 1).2.2.1
  have h₂ := (step 2).2.2.1
  have h₃ := (step 3).2.2.1
  have h₄ := (step 4).2.2.1
  norm_num at h₀ h₁ h₂ h₃ h₄
  obtain ⟨hx₀, hx₁, _, _, _⟩ :=
    (firstFiveBranches_iff (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)).mp
      ⟨h₀, h₁, h₂, h₃, h₄⟩
  have h₆₅ : x 6 < x 5 := (step 4).2.1
  have h116 : 116 * x 5 < 21 := by linarith only [hx₀, hx₁, h₁₀, h₆₅]
  have ht : x 5 < (1 / 5 : ℝ) := by linarith only [h116]
  intro j
  induction j with
  | zero => exact ⟨(step 3).1, ht⟩
  | succ j ih =>
    have next := step (j + 4)
    exact ⟨next.1, next.2.1.trans ih.2⟩

private abbrev Parameter := ↥(Set.Icc (0 : ℝ) (1 / 5))
private abbrev Sequences := ℕ →ᵇ Parameter

/-- A real sequence in the closed tail box with the prescribed zeroth coordinate. -/
private def IsTail (t : ℝ) (z : ℕ → ℝ) : Prop :=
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

private local instance parameterComplete : CompleteSpace Parameter :=
  (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) (1 / 5))).isComplete.completeSpace_coe

private local instance sequencesNonempty : Nonempty Sequences :=
  ⟨BoundedContinuousFunction.const ℕ ⟨0, by constructor <;> norm_num⟩⟩

/-- The fixed point of the tail update in the sup metric. -/
private noncomputable def tail (t : Parameter) : Sequences :=
  ContractingWith.fixedPoint (operator t) (operator_contracts t)

private theorem tail_fixed (t : Parameter) : operator t (tail t) = tail t :=
  (operator_contracts t).fixedPoint_isFixedPt

private theorem tail_zero (t : Parameter) : tail t 0 = t :=
  (congrArg (fun z : Sequences => z 0) (tail_fixed t)).symm

private theorem tail_isTail (t : Parameter) : IsTail (t : ℝ) (fun j => (tail t j : ℝ)) := by
  refine ⟨fun j => (tail t j).property, congrArg (fun p : Parameter => (p : ℝ)) (tail_zero t), ?_⟩
  intro j
  exact (congrArg (fun z : Sequences => (z (j + 1) : ℝ)) (tail_fixed t)).symm

private theorem eq_tail_of_isTail (t : Parameter) {z : ℕ → ℝ} (hz : IsTail (t : ℝ) z) :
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
private theorem existsUnique_tail {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 5)) :
    ∃! z : ℕ → ℝ, IsTail t z := by
  let b : Parameter := ⟨t, ht⟩
  exact ⟨(fun j => (tail b j : ℝ)), tail_isTail b, fun _ hz => eq_tail_of_isTail b hz⟩

private theorem tail_succ_bounds (t : Parameter) (j : ℕ) :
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

private theorem tail_one_bounds (t : Parameter) : 0 < (tail t 1 : ℝ) ∧ (tail t 1 : ℝ) ≤ 3 / 20 := by
  have h := tail_succ_bounds t 0
  norm_num at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The full tail preserves parameter distance in the sup metric. -/
private theorem dist_tail_eq (s t : Parameter) : dist (tail s) (tail t) = dist s t := by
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

private theorem tail_apply_lipschitz (s t : Parameter) (j : ℕ) :
    |(tail s j : ℝ) - (tail t j : ℝ)| ≤ |(s : ℝ) - (t : ℝ)| := by
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := tail s) (g := tail t) j
  rw [dist_tail_eq] at h
  change dist (tail s j : ℝ) (tail t j : ℝ) ≤ dist (s : ℝ) (t : ℝ) at h
  simpa only [Real.dist_eq] using h

/-- Taking a convex combination of parameters takes the same combination of all tail entries. -/
private theorem tail_affine (s t b : Parameter) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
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
private theorem tail_exists_affine (j : ℕ) :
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

/-- Every successor coordinate is positive, and the tail strictly decreases from `z₁`. -/
private theorem tail_succ_pos_and_decreases (t : Parameter) (j : ℕ) :
    0 < (tail t (j + 1) : ℝ) ∧ (tail t (j + 2) : ℝ) < (tail t (j + 1) : ℝ) := by
  have hprev : Nat.fib (j + 4) < Nat.fib (j + 5) := Nat.fib_lt_fib_succ (by omega)
  have h₆ : Nat.fib (j + 6) = Nat.fib (j + 4) + Nat.fib (j + 5) :=
    Nat.fib_add_two (n := j + 4)
  have h₇ : Nat.fib (j + 7) = Nat.fib (j + 5) + Nat.fib (j + 6) :=
    Nat.fib_add_two (n := j + 5)
  have hgrowth : 3 * Nat.fib (j + 6) < 2 * Nat.fib (j + 7) := by omega
  have hgrowth' : 3 * (Nat.fib (j + 6) : ℝ) < 2 * (Nat.fib (j + 7) : ℝ) := by
    exact_mod_cast hgrowth
  have hj := tail_succ_bounds t j
  have hk := tail_succ_bounds t (j + 1)
  refine ⟨(div_pos (by norm_num) (digit_pos j)).trans_le hj.1, ?_⟩
  refine hk.2.trans_lt (lt_of_lt_of_le ?_ hj.1)
  apply (div_lt_div_iff₀ (digit_pos (j + 1)) (digit_pos j)).mpr
  change (6 / 5 : ℝ) * (Nat.fib (j + 6) : ℝ) < (4 / 5 : ℝ) * (Nat.fib (j + 7) : ℝ)
  linarith only [hgrowth']

/-- The two level roots of the prefix inequalities bound precisely the admissible parameters. -/
private theorem exists_level_roots :
    ∃ α β : Parameter,
      0 < (α : ℝ) ∧ (α : ℝ) < 1 / 6 ∧ (1 / 6 : ℝ) < β ∧ (β : ℝ) < 1 / 5 ∧
      90 * (α : ℝ) - 17 * (tail α 1 : ℝ) = 13 ∧
      143 * (β : ℝ) - 27 * (tail β 1 : ℝ) = 21 ∧
      ∀ t : Parameter,
        (13 < 90 * (t : ℝ) - 17 * (tail t 1 : ℝ) ∧
          143 * (t : ℝ) - 27 * (tail t 1 : ℝ) ≤ 21) ↔
          (α : ℝ) < t ∧ (t : ℝ) ≤ β := by
  obtain ⟨c, m, hm, hu⟩ := tail_exists_affine 1
  let left : Parameter := ⟨0, by constructor <;> norm_num⟩
  let mid : Parameter := ⟨1 / 6, by constructor <;> norm_num⟩
  let right : Parameter := ⟨1 / 5, by constructor <;> norm_num⟩
  let A : ℝ := 90 - 17 * m
  let B : ℝ := 143 - 27 * m
  have hA : 0 < A := by dsimp only [A]; linarith only [(abs_le.mp hm).2]
  have hB : 0 < B := by dsimp only [B]; linarith only [(abs_le.mp hm).2]
  let a := (13 + 17 * c) / A
  let b := (21 + 27 * c) / B
  have ha : a * A = 13 + 17 * c := (eq_div_iff hA.ne').mp rfl
  have hb : b * B = 21 + 27 * c := (eq_div_iff hB.ne').mp rfl
  have hR (t : Parameter) : 90 * (t : ℝ) - 17 * (tail t 1 : ℝ) = (t : ℝ) * A - 17 * c := by
    rw [hu t]
    dsimp only [A]
    ring
  have hS (t : Parameter) : 143 * (t : ℝ) - 27 * (tail t 1 : ℝ) = (t : ℝ) * B - 27 * c := by
    rw [hu t]
    dsimp only [B]
    ring
  have hc := (tail_one_bounds left).1
  rw [hu left] at hc
  change 0 < c + m * 0 at hc
  have ha₀ : 0 < a := div_pos (by linarith only [hc]) hA
  have huMid : (349 / 3120 : ℝ) ≤ (tail mid 1 : ℝ) ∧ (tail mid 1 : ℝ) ≤ 361 / 3120 := by
    have h₂ := tail_succ_bounds mid 1
    have h₀ : (tail mid 0 : ℝ) = 1 / 6 := (tail_isTail mid).2.1
    have h₁ : (tail mid 1 : ℝ) = (1 - (tail mid 0 : ℝ) + (tail mid 2 : ℝ)) /
        (Nat.fib 6 : ℝ) := (tail_isTail mid).2.2 0
    rw [h₀] at h₁
    norm_num at h₁ h₂
    exact ⟨by linarith only [h₁, h₂.1], by linarith only [h₁, h₂.2]⟩
  have hRmid := hR mid
  have hSmid := hS mid
  have hSright := hS right
  change 90 * (1 / 6 : ℝ) - 17 * (tail mid 1 : ℝ) = (1 / 6 : ℝ) * A - 17 * c at hRmid
  change 143 * (1 / 6 : ℝ) - 27 * (tail mid 1 : ℝ) = (1 / 6 : ℝ) * B - 27 * c at hSmid
  change 143 * (1 / 5 : ℝ) - 27 * (tail right 1 : ℝ) = (1 / 5 : ℝ) * B - 27 * c at hSright
  have haMid : a < 1 / 6 := (mul_lt_mul_iff_left₀ hA).mp (by linarith only [ha, hRmid, huMid.2])
  have hMidb : 1 / 6 < b := (mul_lt_mul_iff_left₀ hB).mp (by linarith only [hb, hSmid, huMid.1])
  have hbMax : b < 1 / 5 := (mul_lt_mul_iff_left₀ hB).mp
    (by linarith only [hb, hSright, (tail_one_bounds right).2])
  have hb₀ : 0 < b := lt_trans (by norm_num) hMidb
  let α : Parameter := ⟨a, ⟨ha₀.le, haMid.le.trans (by norm_num)⟩⟩
  let β : Parameter := ⟨b, ⟨hb₀.le, hbMax.le⟩⟩
  refine ⟨α, β, ha₀, haMid, hMidb, hbMax, ?_, ?_, ?_⟩
  · rw [hR α]
    change a * A - 17 * c = 13
    linarith only [ha]
  · rw [hS β]
    change b * B - 27 * c = 21
    linarith only [hb]
  · intro t
    change _ ↔ a < (t : ℝ) ∧ (t : ℝ) ≤ b
    rw [hR t, hS t, ← (mul_lt_mul_iff_left₀ hA : a * A < (t : ℝ) * A ↔ a < t),
      ← (mul_le_mul_iff_left₀ hB : (t : ℝ) * B ≤ b * B ↔ (t : ℝ) ≤ b), ha, hb]
    constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private noncomputable def orbit (t : Parameter) : ℕ → ℝ
  | 0 => 14 - 90 * (t : ℝ) + 17 * (tail t 1 : ℝ)
  | 1 => -7 + 53 * (t : ℝ) - 10 * (tail t 1 : ℝ)
  | 2 => 6 - 37 * (t : ℝ) + 7 * (tail t 1 : ℝ)
  | 3 => -2 + 16 * (t : ℝ) - 3 * (tail t 1 : ℝ)
  | 4 => 1 - 5 * (t : ℝ) + (tail t 1 : ℝ)
  | j + 5 => (tail t j : ℝ)

private theorem orbit_eq_of_realizes {x : ℕ → ℝ}
    (hx : Realizes (fun i => Nat.fib (i + 1)) x) :
    ∃ t : Parameter, x = orbit t ∧
      13 < 90 * (t : ℝ) - 17 * (tail t 1 : ℝ) ∧
      143 * (t : ℝ) - 27 * (tail t 1 : ℝ) ≤ 21 := by
  have hbox := tailBox_of_realizes hx
  let t : Parameter := ⟨x 5, ⟨(hbox 0).1.le, (hbox 0).2.le⟩⟩
  obtain ⟨_, h₁₀, h₀, step⟩ := hx
  have hz : IsTail (t : ℝ) (fun j => x (j + 5)) := by
    refine ⟨fun j => ⟨(hbox j).1.le, (hbox j).2.le⟩, rfl, ?_⟩
    intro j
    change x (j + 1 + 5) = (1 - x (j + 5) + x (j + 2 + 5)) / (Nat.fib (j + 6) : ℝ)
    have hstep : x (j + 2 + 5) =
        x (j + 5) + (Nat.fib (j + 6) : ℝ) * x (j + 1 + 5) - 1 :=
      (step (j + 5)).2.2.1
    apply (eq_div_iff (digit_pos j).ne').mpr
    rw [mul_comm (x (j + 1 + 5))]
    linarith only [hstep]
  have htail (j : ℕ) : x (j + 5) = (tail t j : ℝ) := congrFun (eq_tail_of_isTail t hz) j
  have hstep₀ := (step 0).2.2.1
  have hstep₁ := (step 1).2.2.1
  have hstep₂ := (step 2).2.2.1
  have hstep₃ := (step 3).2.2.1
  have hstep₄ := (step 4).2.2.1
  norm_num at hstep₀ hstep₁ hstep₂ hstep₃ hstep₄
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hx₄⟩ :=
    (firstFiveBranches_iff (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)).mp
      ⟨hstep₀, hstep₁, hstep₂, hstep₃, hstep₄⟩
  have hx₆ : x 6 = (tail t 1 : ℝ) := htail 1
  rw [hx₆] at hx₀ hx₁ hx₂ hx₃ hx₄
  refine ⟨t, ?_, ?_⟩
  · funext i
    match i with
    | 0 => exact hx₀
    | 1 => exact hx₁
    | 2 => exact hx₂
    | 3 => exact hx₃
    | 4 => exact hx₄
    | j + 5 => exact htail j
  · change 13 < 90 * x 5 - 17 * (tail t 1 : ℝ) ∧
        143 * x 5 - 27 * (tail t 1 : ℝ) ≤ 21
    exact ⟨by linarith only [hx₀, h₀], by linarith only [hx₀, hx₁, h₁₀]⟩

private theorem realizes_orbit (t : Parameter)
    (h : 13 < 90 * (t : ℝ) - 17 * (tail t 1 : ℝ) ∧
      143 * (t : ℝ) - 27 * (tail t 1 : ℝ) ≤ 21) :
    Realizes (fun i => Nat.fib (i + 1)) (orbit t) := by
  let x : ℕ → ℝ := orbit t
  have hx₅ : x 5 = (t : ℝ) := (tail_isTail t).2.1
  have hx₆ : x 6 = (tail t 1 : ℝ) := rfl
  have hbranches :
      x 2 = x 0 + x 1 - 1 ∧ x 3 = x 1 + x 2 - 1 ∧ x 4 = x 2 + 2 * x 3 - 1 ∧
        x 5 = x 3 + 3 * x 4 - 1 ∧ x 6 = x 4 + 5 * x 5 - 1 := by
    apply (firstFiveBranches_iff (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)).mpr
    rw [hx₅]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hu : 0 < x 6 ∧ x 6 ≤ 3 / 20 := tail_one_bounds t
  obtain ⟨h₆, h₆₅, h₅₄, h₄₃, h₃₂, h₂₁, h₁₀, h₀⟩ :=
    initialOrdering_of_bounds hu.1 hu.2 hbranches (by simpa only [hx₅, hx₆] using h)
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := hbranches
  have h₅ := h₆.trans h₆₅
  have h₄ := h₅.trans h₅₄
  have h₃ := h₄.trans h₄₃
  have h₂ := h₃.trans h₃₂
  have step (i : ℕ) :
      0 < x (i + 2) ∧ x (i + 2) < x (i + 1) ∧
        x (i + 2) = x i + (Nat.fib (i + 1) : ℝ) * x (i + 1) - 1 := by
    match i with
    | 0 =>
      norm_num
      exact ⟨h₂, h₂₁, e₀⟩
    | 1 =>
      norm_num
      exact ⟨h₃, h₃₂, e₁⟩
    | 2 =>
      norm_num
      exact ⟨h₄, h₄₃, e₂⟩
    | 3 =>
      norm_num
      exact ⟨h₅, h₅₄, e₃⟩
    | 4 =>
      norm_num
      exact ⟨h₆, h₆₅, e₄⟩
    | j + 5 =>
      refine ⟨(tail_succ_pos_and_decreases t (j + 1)).1, (tail_succ_pos_and_decreases t j).2, ?_⟩
      have he := (eq_div_iff (digit_pos j).ne').mp ((tail_isTail t).2.2 j)
      change (tail t (j + 2) : ℝ) = (tail t j : ℝ) +
        (Nat.fib (j + 6) : ℝ) * (tail t (j + 1) : ℝ) - 1
      rw [mul_comm (Nat.fib (j + 6) : ℝ), he]
      ring
  change Realizes (fun i => Nat.fib (i + 1)) x
  refine ⟨h₂.trans h₂₁, h₁₀, h₀, fun i => ?_⟩
  obtain ⟨hpos, hlt, hrecur⟩ := step i
  have hprev := hpos.trans hlt
  refine ⟨hpos, hlt, hrecur, ?_⟩
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor
  · apply (lt_div_iff₀ hprev).mpr
    nlinarith only [hrecur, hlt]
  · apply (div_le_iff₀ hprev).mpr
    linarith only [hrecur, hpos]

/-- Hida's positive Fibonacci fibre is the nondegenerate half-open segment whose
excluded end has `x₀ = 1` and whose included end has `x₀ = x₁`. The two ends
are the explicit starting pairs at the two level roots, with `uα` and `uβ`
given by the first successor coordinates of their unique boxed tails. -/
theorem result :
    ∃ (α β uα uβ : ℝ) (pα pβ : ℝ × ℝ),
      let boxedTail (t : ℝ) (z : ℕ → ℝ) : Prop :=
        (∀ j : ℕ, z j ∈ Set.Icc (0 : ℝ) (1 / 5)) ∧ z 0 = t ∧
          ∀ j : ℕ, z (j + 1) = (1 - z j + z (j + 2)) / (Nat.fib (j + 6) : ℝ)
      0 < α ∧ α < 1 / 6 ∧ 1 / 6 < β ∧ β < 1 / 5 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), ∃! z : ℕ → ℝ, boxedTail t z) ∧
      (∀ z : ℕ → ℝ, boxedTail α z → z 1 = uα) ∧
      (∀ z : ℕ → ℝ, boxedTail β z → z 1 = uβ) ∧
      90 * α - 17 * uα = 13 ∧ 143 * β - 27 * uβ = 21 ∧
      pα = (14 - 90 * α + 17 * uα, -7 + 53 * α - 10 * uα) ∧
      pβ = (14 - 90 * β + 17 * uβ, -7 + 53 * β - 10 * uβ) ∧
      pα.1 = 1 ∧ pβ.1 = pβ.2 ∧ pβ.1 < pα.1 ∧
      ∀ q : ℝ × ℝ,
        (∃ x : ℕ → ℝ, Realizes (fun i => Nat.fib (i + 1)) x ∧ (x 0, x 1) = q) ↔
        ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          q = ((1 - r) * pα.1 + r * pβ.1, (1 - r) * pα.2 + r * pβ.2) := by
  obtain ⟨α, β, ha₀, haMid, hMidb, hbMax, hR, hS, hroots⟩ := exists_level_roots
  let p (t : Parameter) : ℝ × ℝ := (orbit t 0, orbit t 1)
  let segmentPoint (r : ℝ) : ℝ × ℝ :=
    ((1 - r) * (p α).1 + r * (p β).1, (1 - r) * (p α).2 + r * (p β).2)
  have hab : (α : ℝ) < (β : ℝ) := haMid.trans hMidb
  have hwidth : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hab
  have hα : (p α).1 = 1 := by
    change 14 - 90 * (α : ℝ) + 17 * (tail α 1 : ℝ) = 1
    linarith only [hR]
  have hβ : (p β).1 = (p β).2 := by
    change 14 - 90 * (β : ℝ) + 17 * (tail β 1 : ℝ) =
      -7 + 53 * (β : ℝ) - 10 * (tail β 1 : ℝ)
    linarith only [hS]
  have first_decreases (s t : Parameter) (hst : (s : ℝ) < (t : ℝ)) : (p t).1 < (p s).1 := by
    obtain ⟨c, m, hm, hu⟩ := tail_exists_affine 1
    have hslope : 0 < 90 - 17 * m := by linarith only [(abs_le.mp hm).2]
    have hmul := mul_lt_mul_of_pos_right hst hslope
    simp only [p, orbit, hu]
    nlinarith only [hmul]
  have interpolate (t : Parameter) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
      (ht : (t : ℝ) = (1 - r) * (α : ℝ) + r * (β : ℝ)) : p t = segmentPoint r := by
    have hu := tail_affine α β t hr₀ hr₁ ht 1
    apply Prod.ext <;> simp only [p, segmentPoint, orbit, hu, ht] <;> ring
  refine ⟨(α : ℝ), (β : ℝ), (tail α 1 : ℝ), (tail β 1 : ℝ), p α, p β,
    ha₀, haMid, hMidb, hbMax, ?_, ?_, ?_, hR, hS, rfl, rfl, hα, hβ,
    first_decreases α β hab, ?_⟩
  · intro t ht
    change ∃! z : ℕ → ℝ, IsTail t z
    exact existsUnique_tail ht
  · intro z hz
    change IsTail (α : ℝ) z at hz
    exact congrFun (eq_tail_of_isTail α hz) 1
  · intro z hz
    change IsTail (β : ℝ) z at hz
    exact congrFun (eq_tail_of_isTail β hz) 1
  intro q
  change (∃ x : ℕ → ℝ, Realizes (fun i => Nat.fib (i + 1)) x ∧ (x 0, x 1) = q) ↔
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, q = segmentPoint r
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl, ht⟩ := orbit_eq_of_realizes hx
    obtain ⟨ht₀, ht₁⟩ := (hroots t).mp ht
    let r : ℝ := ((t : ℝ) - (α : ℝ)) / ((β : ℝ) - (α : ℝ))
    have hr₀ : 0 < r := div_pos (sub_pos.mpr ht₀) hwidth
    have hr₁ : r ≤ 1 := (div_le_iff₀ hwidth).mpr (by linarith only [ht₁])
    have hmul : r * ((β : ℝ) - (α : ℝ)) = (t : ℝ) - (α : ℝ) :=
      (eq_div_iff hwidth.ne').mp rfl
    have htAff : (t : ℝ) = (1 - r) * (α : ℝ) + r * (β : ℝ) := by
      nlinarith only [hmul]
    exact ⟨r, ⟨hr₀, hr₁⟩, interpolate t r hr₀.le hr₁ htAff⟩
  · rintro ⟨r, hr, rfl⟩
    have hr₀ : 0 < r := hr.1
    have hr₁ : r ≤ 1 := hr.2
    let v : ℝ := (1 - r) * (α : ℝ) + r * (β : ℝ)
    have hlower : (α : ℝ) < v := by
      dsimp only [v]
      nlinarith only [mul_pos hr₀ hwidth]
    have hupper : v ≤ (β : ℝ) := by
      dsimp only [v]
      nlinarith only [mul_le_mul_of_nonneg_right hr₁ hwidth.le]
    let t : Parameter := ⟨v, ⟨(ha₀.trans hlower).le, hupper.trans hbMax.le⟩⟩
    exact ⟨orbit t, realizes_orbit t ((hroots t).mpr ⟨hlower, hupper⟩),
      interpolate t r hr₀.le hr₁ rfl⟩

end D5.S0.Certificates.Games.HidaFibonacciFibre
