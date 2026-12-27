/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffinePrediction
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffinePrediction
   mirror-E: none(waiver:symbolic-query-bound)
   anchors: []
   utility: none
   digest: Exact weighted prediction from fixed coordinatewise linear coefficient observations. -/

import D5.S3.Algebra.AxiswiseAffineIdempotents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction

open D5.S3.Algebra.AxiswiseAffineIdempotents (act)

variable {I K : Type*} [Field K]

/-- The whole-vector linear observation of the slope and offset at each axis. -/
def observe (u v : I → K) (p : I → K × K) : I → K :=
  fun i => u i * (p i).1 + v i * (p i).2

/-- Axes where the observation row is a nonzero multiple of the evaluation row. -/
def matched (u v x : I → K) (i : I) : Prop :=
  v i ≠ 0 ∧ u i = v i * x i

private def residual (u v x : I → K) (i : I) : K :=
  u i - v i * x i

private theorem residual_eq_zero {u v x : I → K} {i : I} :
    residual u v x i = 0 ↔ u i = v i * x i :=
  sub_eq_zero

private theorem observe_from_evaluation (u v x : I → K) (p : I → K × K) (i : I) :
    observe u v p i = residual u v x i * (p i).1 + v i * act p x i := by
  simp only [residual, act, observe]
  ring

/-- The available matches at a query, counted over the axes. -/
noncomputable def matchCount [Fintype I] (u v x : I → K) : ℕ := by
  classical
  exact (Finset.univ.filter (matched u v x)).card

private theorem card_matched [Fintype I] (u v x : I → K) :
    (by classical exact Fintype.card {i // matched u v x i}) = matchCount u v x := by
  classical
  simp [matchCount, Fintype.card_subtype]

/-- The number of correct whole-vector answers at one query for a deterministic decoder. -/
noncomputable def hitCount [Fintype I] [Fintype K] (u v x : I → K)
    (decode : (I → K) → I → K) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : I → K × K => decode (observe u v p) = act p x).card

private noncomputable def keyOf (u v x : I → K) (p : I → K × K) :
    (I → K) × ({i // matched u v x i} → K) := by
  classical
  exact (fun i => if residual u v x i = 0 then (p i).1 else observe u v p i,
    fun i => act p x i)

private noncomputable def observationOf (u v x : I → K)
    (key : (I → K) × ({i // matched u v x i} → K)) : I → K := by
  classical
  exact fun i =>
    if h : matched u v x i then v i * key.2 ⟨i, h⟩
    else if residual u v x i = 0 then 0 else key.1 i

private theorem observationOf_keyOf (u v x : I → K) (p : I → K × K) :
    observationOf u v x (keyOf u v x p) = observe u v p := by
  classical
  funext i
  by_cases hm : matched u v x i
  · have hd := residual_eq_zero.mpr hm.2
    rw [observe_from_evaluation u v x]
    simp [observationOf, keyOf, hm, hd]
  · by_cases hd : residual u v x i = 0
    · have hv : v i = 0 := not_ne_iff.mp (fun hv => hm ⟨hv, residual_eq_zero.mp hd⟩)
      rw [observe_from_evaluation u v x]
      simp [observationOf, hm, hd, hv]
    · simp [observationOf, keyOf, hm, hd]

private noncomputable def pairOf (u v x : I → K) (decode : (I → K) → I → K)
    (key : (I → K) × ({i // matched u v x i} → K)) : I → K × K := by
  classical
  let o := observationOf u v x key
  let y := decode o
  exact fun i =>
    let a := if residual u v x i = 0 then key.1 i
      else (o i - v i * y i) / residual u v x i
    (a, y i - a * x i)

private theorem pairOf_keyOf (u v x : I → K) (decode : (I → K) → I → K) (p : I → K × K)
    (hp : decode (observe u v p) = act p x) :
    pairOf u v x decode (keyOf u v x p) = p := by
  classical
  funext i
  have ha : (pairOf u v x decode (keyOf u v x p) i).1 = (p i).1 := by
    by_cases hd : residual u v x i = 0
    · simp [pairOf, keyOf, hd]
    · simp only [pairOf, hd, ↓reduceIte, observationOf_keyOf, hp]
      apply (div_eq_iff hd).mpr
      rw [observe_from_evaluation]
      ring
  apply Prod.ext ha
  change decode (observationOf u v x (keyOf u v x p)) i -
    (pairOf u v x decode (keyOf u v x p) i).1 * x i = (p i).2
  rw [ha, observationOf_keyOf, hp]
  simp [act]

private noncomputable def decodeMatched (u v x : I → K) (o : I → K) : I → K := by
  classical
  exact fun i => if matched u v x i then o i / v i else 0

private theorem evaluate_pairOf (u v x : I → K) (decode : (I → K) → I → K)
    (key : (I → K) × ({i // matched u v x i} → K)) :
    act (pairOf u v x decode key) x = decode (observationOf u v x key) := by
  classical
  funext i
  simp only [act]
  change (pairOf u v x decode key i).1 * x i +
    (decode (observationOf u v x key) i - (pairOf u v x decode key i).1 * x i) = _
  ring

private theorem observe_pairOf_matched (u v x : I → K)
    (key : (I → K) × ({i // matched u v x i} → K)) :
    observe u v (pairOf u v x (decodeMatched u v x) key) = observationOf u v x key := by
  classical
  funext i
  rw [observe_from_evaluation, evaluate_pairOf]
  by_cases hd : residual u v x i = 0
  · simp only [hd, zero_mul, zero_add]
    by_cases hm : matched u v x i
    · simp only [decodeMatched, hm, ↓reduceIte, mul_div_cancel₀ _ hm.1]
    · simp [decodeMatched, hm, observationOf, hd]
  · have hm : ¬ matched u v x i := fun h => hd (residual_eq_zero.mpr h.2)
    simp only [pairOf, hd, ↓reduceIte, decodeMatched, hm, mul_zero, sub_zero, add_zero]
    rw [mul_div_cancel₀ _ hd]

private theorem keyOf_pairOf_matched (u v x : I → K)
    (key : (I → K) × ({i // matched u v x i} → K)) :
    keyOf u v x (pairOf u v x (decodeMatched u v x) key) = key := by
  classical
  apply Prod.ext
  · funext i
    by_cases hd : residual u v x i = 0
    · simp [keyOf, pairOf, hd]
    · have hm : ¬ matched u v x i := fun h => hd (residual_eq_zero.mpr h.2)
      simp [keyOf, hd, observe_pairOf_matched, observationOf, hm]
  · funext i
    change act (pairOf u v x (decodeMatched u v x) key) x i = key.2 i
    rw [evaluate_pairOf]
    simp [decodeMatched, observationOf, i.2, i.2.1]

private theorem hitCount_le_and_attained [Fintype I] [Fintype K] (u v x : I → K) :
    (∀ decode, hitCount u v x decode ≤ Fintype.card K ^ Fintype.card I *
      Fintype.card K ^ matchCount u v x) ∧
    hitCount u v x (decodeMatched u v x) = Fintype.card K ^ Fintype.card I *
      Fintype.card K ^ matchCount u v x := by
  classical
  let Key := (I → K) × ({i // matched u v x i} → K)
  have countKey : Fintype.card Key = Fintype.card K ^ Fintype.card I *
      Fintype.card K ^ matchCount u v x := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, card_matched]
  let Hit (decode : (I → K) → I → K) :=
    {p : I → K × K // decode (observe u v p) = act p x}
  have countHit (decode : (I → K) → I → K) : Fintype.card (Hit decode) =
      hitCount u v x decode := by
    simp [Hit, hitCount, Fintype.card_subtype]
  let f (decode : (I → K) → I → K) : Hit decode → Key := fun p => keyOf u v x p
  have hf (decode : (I → K) → I → K) : Function.Injective (f decode) := by
    intro p p' h
    apply Subtype.ext
    have := congrArg (pairOf u v x decode) h
    simpa only [f, pairOf_keyOf u v x decode p p.2, pairOf_keyOf u v x decode p' p'.2]
      using this
  refine ⟨fun decode => ?_, ?_⟩
  · rw [← countHit, ← countKey]
    exact Fintype.card_le_of_injective _ (hf decode)
  · rw [← countHit, ← countKey]
    apply Fintype.card_congr (Equiv.ofBijective _ ⟨hf _, ?_⟩)
    intro key
    let p := pairOf u v x (decodeMatched u v x) key
    refine ⟨⟨p, ?_⟩, keyOf_pairOf_matched u v x key⟩
    dsimp [p]
    rw [observe_pairOf_matched, evaluate_pairOf]

/-- The total weighted number of correct answers, summed over all query points. -/
noncomputable def score [Fintype I] [Fintype K] (u v : I → K) (w : (I → K) → ℕ)
    (decode : (I → K) → (I → K) → I → K) : ℕ := by
  classical
  exact ∑ x, w x * hitCount u v x (decode x)

/-- The sharp score for the fixed observation, including any zero rows. -/
noncomputable def bound [Fintype I] [Fintype K] (u v : I → K) (w : (I → K) → ℕ) : ℕ := by
  classical
  exact Fintype.card K ^ Fintype.card I * ∑ x, w x * Fintype.card K ^ matchCount u v x

/-- Every joint decoder obeys the fixed-observation bound and a single decoder attains
the per-query bound at every query. -/
theorem optimal_fixed [Fintype I] [Fintype K] (u v : I → K) (w : (I → K) → ℕ) :
    (∀ decode, score u v w decode ≤ bound u v w) ∧
    ∃ decode, score u v w decode = bound u v w ∧ ∀ x, hitCount u v x (decode x) =
      Fintype.card K ^ Fintype.card I * Fintype.card K ^ matchCount u v x := by
  classical
  have reshape : bound u v w =
      ∑ x, w x * (Fintype.card K ^ Fintype.card I * Fintype.card K ^ matchCount u v x) := by
    rw [bound, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ac_rfl
  constructor
  · intro decode
    rw [score, reshape]
    exact Finset.sum_le_sum fun x _ =>
      Nat.mul_le_mul_left _ ((hitCount_le_and_attained u v x).1 (decode x))
  · refine ⟨decodeMatched u v, ?_, fun x => (hitCount_le_and_attained u v x).2⟩
    rw [score, reshape]
    simp_rw [(hitCount_le_and_attained u v _).2]

#print axioms optimal_fixed

private noncomputable def fillPoint (u v x₀ : I → K) : I → K := by
  classical
  exact fun i => if v i = 0 then x₀ i else u i / v i

private theorem matches_fillPoint (u v x₀ x : I → K) (i : I)
    (h : matched u v x i) : matched (fillPoint u v x₀) (fun _ => 1) x i := by
  refine ⟨one_ne_zero, ?_⟩
  simp only [fillPoint, ite_eq_right h.1, one_mul]
  exact (div_eq_iff h.1).mpr (h.2.trans (mul_comm _ _))

private theorem fillPoint_counts [Fintype I] (u v x₀ : I → K) :
    (∀ x, matchCount u v x ≤ matchCount (fillPoint u v x₀) (fun _ => 1) x) ∧
    ((∃ i, v i = 0) → matchCount u v x₀ < matchCount (fillPoint u v x₀) (fun _ => 1) x₀) := by
  classical
  have subset (x : I → K) :
      (Finset.univ.filter (matched u v x)) ⊆
        (Finset.univ.filter (matched (fillPoint u v x₀) (fun _ => 1) x)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact matches_fillPoint u v x₀ x i hi
  refine ⟨fun x => Finset.card_le_card (subset x), ?_⟩
  rintro ⟨i, hi⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset x₀, ?_⟩
  intro heq
  have hmem : i ∈ Finset.univ.filter (matched (fillPoint u v x₀) (fun _ => 1) x₀) := by
    simp [matched, fillPoint, hi]
  rw [← heq] at hmem
  exact (Finset.mem_filter.mp hmem).2.1 hi

private theorem fillPoint_dominates [Fintype I] [Fintype K] (u v x₀ : I → K) (w : (I → K) → ℕ) :
    bound u v w ≤ bound (fillPoint u v x₀) (fun _ => 1) w ∧
    (0 < w x₀ → (∃ i, v i = 0) → bound u v w < bound (fillPoint u v x₀) (fun _ => 1) w) := by
  classical
  have q_pos : 0 < Fintype.card K := Fintype.card_pos
  have q_gt_one : 1 < Fintype.card K := Fintype.one_lt_card
  have le_term (x : I → K) :
      w x * Fintype.card K ^ matchCount u v x ≤
        w x * Fintype.card K ^ matchCount (fillPoint u v x₀) (fun _ => 1) x :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right q_pos ((fillPoint_counts u v x₀).1 x))
  constructor
  · exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => le_term x)
  · intro hw hzero
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos q_pos _)
    apply Finset.sum_lt_sum (fun x _ => le_term x)
    exact ⟨x₀, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right q_gt_one ((fillPoint_counts u v x₀).2 hzero)) hw⟩

private theorem bound_eq_evaluation [Fintype I] [Fintype K] (u v : I → K) (w : (I → K) → ℕ)
    (hv : ∀ i, v i ≠ 0) :
    bound u v w = bound (fun i => u i / v i) (fun _ => 1) w := by
  classical
  unfold bound
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  unfold matchCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, matched, one_mul]
  simp [div_eq_iff (hv i), hv i, mul_comm (x i) (v i)]

/-- A maximizing observation can be taken to be evaluation at a single point. For positive
weight at any query, exactly the rowwise rescalings of maximizing evaluations are optimal. -/
theorem optimal_observation [Fintype I] [Fintype K] (w : (I → K) → ℕ) :
    (∃ z, (∀ u v, bound u v w ≤ bound z (fun _ => 1) w) ∧
      ∃ decode, score z (fun _ => 1) w decode = bound z (fun _ => 1) w) ∧
    ∀ u v, (∀ u' v', bound u' v' w ≤ bound u v w) ↔
      (∀ x, w x = 0) ∨ ((∀ i, v i ≠ 0) ∧
        ∀ z, bound z (fun _ => 1) w ≤ bound (fun i => u i / v i) (fun _ => 1) w) := by
  classical
  constructor
  · let value := fun z : I → K => bound z (fun _ => 1) w
    obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty : (Finset.univ : Finset (I → K)).Nonempty) value
    obtain ⟨decode, hscore, _⟩ := (optimal_fixed z (fun _ => 1) w).2
    refine ⟨z, fun u v => ?_, decode, hscore⟩
    calc
      bound u v w ≤ value (fillPoint u v (fun _ => 0)) :=
        (fillPoint_dominates u v (fun _ => 0) w).1
      _ ≤ Finset.univ.sup value := Finset.le_sup (Finset.mem_univ _)
      _ = value z := hmax
  · intro u v
    constructor
    · intro hopt
      by_cases hw : ∀ x, w x = 0
      · exact Or.inl hw
      · push Not at hw
        obtain ⟨x₀, hx₀⟩ := hw
        have hv (i : I) : v i ≠ 0 := by
          intro hi
          exact (not_lt_of_ge (hopt (fillPoint u v x₀) (fun _ => 1)))
            ((fillPoint_dominates u v x₀ w).2 (Nat.pos_of_ne_zero hx₀) ⟨i, hi⟩)
        exact Or.inr ⟨hv, fun z => (hopt z (fun _ => 1)).trans_eq (bound_eq_evaluation u v w hv)⟩
    · rintro (hw | ⟨hv, hmax⟩) u' v'
      · simp [bound, hw]
      · rw [bound_eq_evaluation u v w hv]
        exact (fillPoint_dominates u' v' (fun _ => 0) w).1.trans (hmax _)

#print axioms optimal_observation

end D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
