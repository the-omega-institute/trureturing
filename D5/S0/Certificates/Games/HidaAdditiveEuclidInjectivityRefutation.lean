/- GID: D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.claim; result=D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result; claim=D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.claim
   digest: Two distinct real positions share the infinite additive Euclid code of successive powers of four. -/

import D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Certificates.Games.HidaAdditiveEuclidInjectivityRefutation

open scoped BoundedContinuousFunction
open D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation (Realizes)

/-- The affirmative answer to the injectivity question in Hida, §4, p. 19. -/
def claim : Prop :=
  ∀ a : ℕ → ℕ, (∀ i : ℕ, 0 < a i) → Monotone a →
    ∀ x y : ℕ → ℝ, Realizes a x → Realizes a y →
      (x 0, x 1) = (y 0, y 1)

private def digit (i : ℕ) : ℕ := 4 ^ (i + 1)

private theorem digit_succ (i : ℕ) : digit (i + 1) = 4 * digit i := by
  unfold digit
  rw [pow_succ, Nat.mul_comm]

private theorem digit_ge_four (i : ℕ) : 4 ≤ digit i := by
  induction i with
  | zero => norm_num [digit]
  | succ i ih =>
    rw [digit_succ]
    omega

private theorem digit_ge_four_real (i : ℕ) : (4 : ℝ) ≤ (digit i : ℝ) := by
  exact_mod_cast digit_ge_four i

private theorem digit_pos_real (i : ℕ) : 0 < (digit i : ℝ) :=
  lt_of_lt_of_le (by norm_num) (digit_ge_four_real i)

private theorem digit_succ_real (i : ℕ) :
    (digit (i + 1) : ℝ) = 4 * (digit i : ℝ) := by
  exact_mod_cast digit_succ i

private abbrev Interval := ↥(Set.Icc (0 : ℝ) (1 / 2))
private abbrev Sequences := ℕ →ᵇ Interval

private theorem interval_dist_le (p q : Interval) : dist p q ≤ (1 / 2 : ℝ) := by
  change dist (p : ℝ) (q : ℝ) ≤ _
  rw [Real.dist_eq]
  have hp := p.property
  have hq := q.property
  exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩

/-- The numerator lies in [1/2, 3/2], and the digit is at least four. -/
private noncomputable def coordinate (b : Interval) (u : Sequences) : ℕ → Interval
  | 0 => b
  | i + 1 =>
    ⟨(1 - (u i : ℝ) + (u (i + 2) : ℝ)) / (digit i : ℝ), by
      have hi := (u i).property
      have hj := (u (i + 2)).property
      change 0 ≤ (1 - (u i : ℝ) + (u (i + 2) : ℝ)) / (digit i : ℝ) ∧
        (1 - (u i : ℝ) + (u (i + 2) : ℝ)) / (digit i : ℝ) ≤ 1 / 2
      constructor
      · exact div_nonneg (by linarith [hi.2, hj.1]) (digit_pos_real i).le
      · apply (div_le_iff₀ (digit_pos_real i)).mpr
        linarith [hi.1, hj.2, digit_ge_four_real i]⟩

private noncomputable def operator (b : Interval) (u : Sequences) : Sequences :=
  BoundedContinuousFunction.mkOfDiscrete (coordinate b u) (1 / 2)
    (fun i j => interval_dist_le (coordinate b u i) (coordinate b u j))

private theorem operator_contracts (b : Interval) :
    ContractingWith (1 / 2 : NNReal) (operator b) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (operator b u) (operator b v) ≤ (1 / 2 : ℝ) * dist u v
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro n
  have pointwise (j : ℕ) : |(u j : ℝ) - (v j : ℝ)| ≤ dist u v := by
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) j
    change dist (u j : ℝ) (v j : ℝ) ≤ dist u v at h
    simpa only [Real.dist_eq] using h
  cases n with
  | zero =>
    change dist b b ≤ (1 / 2 : ℝ) * dist u v
    rw [dist_self]
    exact mul_nonneg (by norm_num) dist_nonneg
  | succ i =>
    change dist
      ((1 - (u i : ℝ) + (u (i + 2) : ℝ)) / (digit i : ℝ))
      ((1 - (v i : ℝ) + (v (i + 2) : ℝ)) / (digit i : ℝ)) ≤
        (1 / 2 : ℝ) * dist u v
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (digit_pos_real i)]
    apply (div_le_iff₀ (digit_pos_real i)).mpr
    obtain ⟨hlo, hhi⟩ := abs_le.mp (pointwise i)
    obtain ⟨klo, khi⟩ := abs_le.mp (pointwise (i + 2))
    calc
      |(1 - (u i : ℝ) + (u (i + 2) : ℝ)) -
          (1 - (v i : ℝ) + (v (i + 2) : ℝ))| ≤ 2 * dist u v := by
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ (1 / 2 : ℝ) * dist u v * (digit i : ℝ) := by
        have h := mul_nonneg (sub_nonneg.mpr (digit_ge_four_real i))
          (dist_nonneg : 0 ≤ dist u v)
        nlinarith

/-- Construct an admissible orbit for each first coordinate in [3/8, 1/2]. -/
private theorem exists_orbit (b : Interval) (hb : (3 / 8 : ℝ) ≤ (b : ℝ)) :
    ∃ x : ℕ → ℝ, x 0 = (b : ℝ) ∧ Realizes digit x := by
  letI : CompleteSpace Interval :=
    (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) (1 / 2))).isComplete.completeSpace_coe
  letI : Nonempty Sequences := ⟨BoundedContinuousFunction.const ℕ b⟩
  let u := ContractingWith.fixedPoint (operator b) (operator_contracts b)
  have hu : operator b u = u := (operator_contracts b).fixedPoint_isFixedPt
  let x : ℕ → ℝ := fun i => (u i : ℝ)
  have xzero : x 0 = (b : ℝ) :=
    (congrArg (fun s : Sequences => (s 0 : ℝ)) hu).symm
  have step (i : ℕ) : x (i + 1) = (1 - x i + x (i + 2)) / (digit i : ℝ) :=
    (congrArg (fun s : Sequences => (s (i + 1) : ℝ)) hu).symm
  have bounds (i : ℕ) : 0 ≤ x i ∧ x i ≤ 1 / 2 := (u i).property
  have product (i : ℕ) : x (i + 1) * (digit i : ℝ) = 1 - x i + x (i + 2) :=
    (eq_div_iff (ne_of_gt (digit_pos_real i))).mp (step i)
  have lower (i : ℕ) : (1 / 2 : ℝ) ≤ x (i + 1) * (digit i : ℝ) := by
    rw [product i]
    linarith [(bounds i).2, (bounds (i + 2)).1]
  have upper (i : ℕ) : x (i + 1) * (digit i : ℝ) ≤ (3 / 2 : ℝ) := by
    rw [product i]
    linarith [(bounds i).1, (bounds (i + 2)).2]
  have positive (i : ℕ) : 0 < x (i + 1) := by
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (lower i)) (digit_pos_real i).le
  have descending (i : ℕ) : x (i + 2) < x (i + 1) := by
    have h := upper (i + 1)
    rw [digit_succ_real i] at h
    change x (i + 2) * (4 * (digit i : ℝ)) ≤ 3 / 2 at h
    apply (mul_lt_mul_iff_left₀ (digit_pos_real i)).mp
    nlinarith [lower i]
  have initialOrdered : x 1 ≤ x 0 := by
    have h := upper 0
    norm_num [digit] at h
    rw [xzero]
    linarith
  have initialLtOne : x 0 < 1 := by linarith [(bounds 0).2]
  have recurrence (i : ℕ) : x (i + 2) = x i + (digit i : ℝ) * x (i + 1) - 1 := by
    nlinarith [product i]
  refine ⟨x, xzero, ?_⟩
  unfold Realizes
  refine ⟨positive 0, initialOrdered, initialLtOne, ?_⟩
  intro i
  refine ⟨positive (i + 1), descending i, recurrence i, ?_⟩
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor
  · apply (lt_div_iff₀ (positive i)).mpr
    nlinarith [recurrence i, descending i]
  · apply (div_le_iff₀ (positive i)).mpr
    linarith [recurrence i, positive (i + 1)]

/-- The two endpoint choices produce distinct initial pairs with exactly the
same positive nondecreasing infinite digit sequence. -/
theorem result : ¬ claim := by
  intro injective
  let left : Interval := ⟨3 / 8, by constructor <;> norm_num⟩
  let right : Interval := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨x, hx, hxOrbit⟩ := exists_orbit left (by norm_num [left])
  obtain ⟨y, hy, hyOrbit⟩ := exists_orbit right (by norm_num [right])
  have positiveDigits (i : ℕ) : 0 < digit i := by
    have := digit_ge_four i
    omega
  have orderedDigits : Monotone digit := by
    apply monotone_nat_of_le_succ
    intro i
    rw [digit_succ]
    have hi := digit_ge_four i
    omega
  have samePair := injective digit positiveDigits orderedDigits x y hxOrbit hyOrbit
  have sameFirst := congrArg Prod.fst samePair
  change x 0 = y 0 at sameFirst
  rw [hx, hy] at sameFirst
  change (3 / 8 : ℝ) = 1 / 2 at sameFirst
  norm_num at sameFirst

end D5.S0.Certificates.Games.HidaAdditiveEuclidInjectivityRefutation
