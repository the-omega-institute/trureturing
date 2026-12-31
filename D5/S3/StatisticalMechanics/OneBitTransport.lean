/- GID: D5/S3/StatisticalMechanics/OneBitTransport
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A backward bound on work gives a uniform guarantee for the forward tape fold. -/

import D5.S3.StatisticalMechanics.OneBitImprovement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! A backward bound on work gives a uniform guarantee for the forward tape fold.
Part of the finite-time construction for trureturing-research #495 and
trureturing-requests #4432, based on Merhav, arXiv:2611.33984v1, §7.3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.StatisticalMechanics.OneBitImprovement

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitTransport

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
  {L : ℕ} (s : Fin L → ℕ)

/-- Summing over all joint states with fixed inactive coordinates amounts
to summing over the outgoing block and the active memory coordinate. -/
private theorem sum_inactive_eq_sum_active (r : Fin L) (u : Joint s)
    (f : B × Fin (s r) → ℝ) :
    (∑ y : B × Joint s,
      if ∀ j, j ≠ r → u j = y.2 j then f (y.1, y.2 r) else 0) =
      ∑ a : B × Fin (s r), f a := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun a _ => (a.1, Function.update u r a.2)) ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro j hj
    exact (Function.update_of_ne hj a.2 u).symm
  · intro a _ b _ hab
    apply Prod.ext
    · exact congrArg (fun y : B × Joint s => y.1) hab
    · have he := congrArg (fun y : B × Joint s => y.2 r) hab
      simpa only [Function.update_self] using he
  · intro y hy
    have hinactive := (Finset.mem_filter.mp hy).2
    refine ⟨(y.1, y.2 r), Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = r
      · subst j
        exact Function.update_self r (y.2 r) u
      · exact (Function.update_of_ne hj (y.2 r) u).trans (hinactive j hj)
  · intro a _
    simp only [Function.update_self, Prod.mk.eta]

/-- Each lifted stage is nonnegative and preserves total probability,
for arbitrary positive memory sizes and nonnegative interaction times. -/
theorem liftedKernel_stochastic (h_s : ∀ r, 0 < s r)
    (g : ∀ r, Generator (B × Fin (s r))) (t : Fin L → ℝ)
    (ht : ∀ r, 0 ≤ t r) (r : Fin L) :
    Matrix.of (liftedKernel s g t r) ∈
      Matrix.rowStochastic ℝ (B × Joint s) := by
  letI : Nonempty (Fin (s r)) := ⟨⟨0, h_s r⟩⟩
  let C := (g r).cycle (t r) (ht r)
  obtain ⟨hnonneg, hsum⟩ :=
    Matrix.mem_rowStochastic_iff_sum.mp C.stochastic
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  constructor
  · intro x y
    change 0 ≤ liftedKernel s g t r x y
    unfold liftedKernel
    split
    · exact hnonneg (x.1, x.2 r) (y.1, y.2 r)
    · exact le_refl 0
  · intro x
    change (∑ y : B × Joint s, liftedKernel s g t r x y) = 1
    exact (sum_inactive_eq_sum_active s r x.2
      (C.kernel (x.1, x.2 r))).trans (hsum (x.1, x.2 r))

end D5.S3.StatisticalMechanics.OneBitTransport

end

namespace D5.S3.StatisticalMechanics.OneBitTransport

open scoped BigOperators

noncomputable section

variable {X Stage : Type*} [Fintype X]

/-- Nonnegative transition weights preserve pointwise continuation bounds. -/
private theorem beforeStage_mono
    (P : Stage → X → X → ℝ) (E : Stage → X → ℝ)
    (r : Stage) (hp : ∀ x y, 0 ≤ P r x y)
    {U W : X → ℝ} (hUW : U ≤ W) :
    beforeStage P E r U ≤ beforeStage P E r W := by
  intro x
  unfold beforeStage
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (hUW y) _) (hp x y)

/-- Peel the initial stage from a backwards fold over an indexed list. -/
private theorem beforeStage_foldr_ofFn_succ
    {n : ℕ} (P : Stage → X → X → ℝ) (E : Stage → X → ℝ)
    (f : Fin (n + 1) → Stage) (W : X → ℝ) :
    (List.ofFn f).foldr (beforeStage P E) W =
      beforeStage P E (f 0)
        ((List.ofFn (fun i : Fin n => f i.succ)).foldr
          (beforeStage P E) W) := by
  rw [List.ofFn_succ, List.foldr_cons]

/-- Local Bellman lower bounds telescope through any finite sequence
of stages with nonnegative transition weights. -/
theorem bellman_le_foldr_ofFn
    {n : ℕ} (P : Stage → X → X → ℝ) (E : Stage → X → ℝ)
    (f : Fin n → Stage) (V : ℕ → X → ℝ)
    (hp : ∀ i : Fin n, ∀ x y, 0 ≤ P (f i) x y)
    (hV : ∀ i : Fin n, ∀ x,
      V i.val x ≤ beforeStage P E (f i) (V (i.val + 1)) x) :
    V 0 ≤ (List.ofFn f).foldr (beforeStage P E) (V n) := by
  induction n generalizing V with
  | zero =>
    simp
  | succ n ih =>
    rw [beforeStage_foldr_ofFn_succ]
    have htail :
        V 1 ≤
          (List.ofFn (fun i : Fin n => f i.succ)).foldr
            (beforeStage P E) (V (n + 1)) := by
      exact ih (fun i : Fin n => f i.succ) (fun k => V (k + 1))
        (fun i x y => hp i.succ x y)
        (fun i x => hV i.succ x)
    exact le_trans (show V 0 ≤ beforeStage P E (f 0) (V 1) from hV 0)
      (beforeStage_mono P E (f 0) (hp 0) htail)

end

end D5.S3.StatisticalMechanics.OneBitTransport

namespace D5.S3.StatisticalMechanics.OneBitTransport

open scoped BigOperators

noncomputable section

variable {State Stage : Type*} [Fintype State]

private theorem refreshStageStep_nonneg
    (kernel : Stage → State → State → ℝ)
    (energy : Stage → State → ℝ)
    (acc : (State → ℝ) × ℝ) (r : Stage)
    (hacc : ∀ x, 0 ≤ acc.1 x)
    (hkernel : ∀ x y, 0 ≤ kernel r x y) :
    ∀ y, 0 ≤ (refreshStageStep kernel energy acc r).1 y := by
  intro y
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hacc x) (hkernel x y)

/-- A row-stochastic stage preserves total mass. -/
private theorem refreshStageStep_sum
    (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (acc : (State → ℝ) × ℝ) (r : Stage)
    (hs : ∀ x, ∑ y, P r x y = 1) :
    (∑ y, (refreshStageStep P E acc r).1 y) = ∑ x, acc.1 x := by
  change (∑ y, ∑ x, acc.1 x * P r x y) = ∑ x, acc.1 x
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hs, mul_one]

/-- A finite sequence of row-stochastic stages preserves a probability law. -/
private theorem refreshStageStep_fold_law
    (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y)
    (hs : ∀ r x, ∑ y, P r x y = 1)
    (rs : List Stage) (acc : (State → ℝ) × ℝ)
    (ha : ∀ x, 0 ≤ acc.1 x) (hm : ∑ x, acc.1 x = 1) :
    (∀ y, 0 ≤ (rs.foldl (refreshStageStep P E) acc).1 y) ∧
      (∑ y, (rs.foldl (refreshStageStep P E) acc).1 y) = 1 := by
  induction rs generalizing acc with
  | nil => exact ⟨ha, hm⟩
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    · exact refreshStageStep_nonneg P E acc r ha (hp r)
    · exact (refreshStageStep_sum P E acc r (hs r)).trans hm

variable {B Joint : Type*} [Fintype B] [DecidableEq B] [Fintype Joint]

/-- Load the incoming block, run the stages in order, and retain the
outgoing memory marginal together with the accumulated work. -/
def segmentStep
    (P : Stage → B × Joint → B × Joint → ℝ)
    (E : Stage → B × Joint → ℝ)
    (rs : List Stage) (acc : (Joint → ℝ) × ℝ) (b : B) :
    (Joint → ℝ) × ℝ :=
  let loaded : B × Joint → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
  let result := rs.foldl (refreshStageStep P E) (loaded, acc.2)
  (fun u => ∑ b' : B, result.1 (b', u), result.2)

/-- Loading a deterministic block evaluates any joint observable on that
block against the incoming memory law. -/
private theorem segment_loaded_sum
    (μ : Joint → ℝ) (b : B) (V : B × Joint → ℝ) :
    (∑ z : B × Joint, (if z.1 = b then μ z.2 else 0) * V z) =
      ∑ u : Joint, μ u * V (b, u) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [ite_mul]

/-- Marginalizing the outgoing block preserves every memory observable. -/
private theorem segment_marginal_sum
    (μ : B × Joint → ℝ) (terminal : Joint → ℝ) :
    (∑ u : Joint, (∑ c : B, μ (c, u)) * terminal u) =
      ∑ z : B × Joint, μ z * terminal z.2 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The outgoing memory marginal is a probability law whenever the incoming
memory law is valid and every stage kernel is row-stochastic. -/
private theorem segmentStep_law
    (P : Stage → B × Joint → B × Joint → ℝ)
    (E : Stage → B × Joint → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y)
    (hs : ∀ r x, ∑ y, P r x y = 1)
    (rs : List Stage) (acc : (Joint → ℝ) × ℝ) (b : B)
    (ha : ∀ u, 0 ≤ acc.1 u) (hm : ∑ u, acc.1 u = 1) :
    (∀ u, 0 ≤ (segmentStep P E rs acc b).1 u) ∧
      (∑ u, (segmentStep P E rs acc b).1 u) = 1 := by
  let loaded : B × Joint → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
  let result := rs.foldl (refreshStageStep P E) (loaded, acc.2)
  have hl : ∀ z, 0 ≤ loaded z := by
    intro z
    dsimp only [loaded]
    split
    · exact ha z.2
    · exact le_rfl
  have hls : ∑ z, loaded z = 1 := by
    have h := segment_loaded_sum acc.1 b (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans hm
  have hr : (∀ z, 0 ≤ result.1 z) ∧ (∑ z, result.1 z) = 1 :=
    refreshStageStep_fold_law P E hp hs rs (loaded, acc.2) hl hls
  constructor
  · intro u
    change 0 ≤ ∑ c : B, result.1 (c, u)
    exact Finset.sum_nonneg fun c _ => hr.1 (c, u)
  · change (∑ u : Joint, ∑ c : B, result.1 (c, u)) = 1
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type result.1).symm.trans hr.2

/-- Forward accumulated work and a terminal memory payoff agree exactly
with the backwards stage recursion evaluated at the incoming block. -/
private theorem segmentStep_value
    (P : Stage → B × Joint → B × Joint → ℝ)
    (E : Stage → B × Joint → ℝ)
    (rs : List Stage) (acc : (Joint → ℝ) × ℝ) (b : B)
    (terminal : Joint → ℝ) :
    acc.2 + (∑ u : Joint, acc.1 u *
      rs.foldr (beforeStage P E) (fun z => terminal z.2) (b, u)) =
      (segmentStep P E rs acc b).2 +
        ∑ u : Joint, (segmentStep P E rs acc b).1 u * terminal u := by
  let loaded : B × Joint → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
  let result := rs.foldl (refreshStageStep P E) (loaded, acc.2)
  let V : B × Joint → ℝ := fun z => terminal z.2
  let W := rs.foldr (beforeStage P E) V
  change acc.2 + (∑ u : Joint, acc.1 u * W (b, u)) =
    result.2 + ∑ u : Joint, (∑ c : B, result.1 (c, u)) * terminal u
  calc
    _ = refreshValue W (loaded, acc.2) := by
      unfold refreshValue
      exact congrArg (fun t : ℝ => acc.2 + t)
        (segment_loaded_sum acc.1 b W).symm
    _ = refreshValue V result :=
      (value_fold P E rs (loaded, acc.2) V).symm
    _ = _ := by
      unfold refreshValue
      exact congrArg (fun t : ℝ => result.2 + t)
        (segment_marginal_sum result.1 terminal).symm

end

end D5.S3.StatisticalMechanics.OneBitTransport

open scoped BigOperators

namespace D5.S3.StatisticalMechanics.OneBitTransport

variable {B D : Type*}

private theorem tape_map_sum_ofFn {J : ℕ} (input : Fin J → B) (f : B → ℝ) :
    ((List.ofFn input).map f).sum = ∑ j : Fin J, f (input j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    exact congrArg (fun x : ℝ => f (input 0) + x)
      (ih (fun j : Fin J => input j.succ))

private theorem foldl_segmentStep_lower_bound
    (segmentStep : D × ℝ → B → D × ℝ)
    (Valid : D → Prop)
    (L : B → ℝ) (potential : D → ℝ) (gain : B → ℝ)
    (hvalid : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      Valid (segmentStep acc b).1)
    (hwork : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      acc.2 + L b + (potential (segmentStep acc b).1 - potential acc.1) +
        gain b ≤ (segmentStep acc b).2)
    (tape : List B) (acc : D × ℝ) (hacc : Valid acc.1) :
    Valid (tape.foldl segmentStep acc).1 ∧
      acc.2 + (tape.map L).sum +
        (potential (tape.foldl segmentStep acc).1 - potential acc.1) +
        (tape.map gain).sum ≤ (tape.foldl segmentStep acc).2 := by
  induction tape generalizing acc with
  | nil =>
    simp [hacc]
  | cons b tape ih =>
    obtain ⟨hv, hw⟩ := ih (segmentStep acc b) (hvalid acc b hacc)
    refine ⟨hv, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith only [hw, hwork acc b hacc]

private theorem foldl_segmentStep_ofFn_lower_bound
    (segmentStep : D × ℝ → B → D × ℝ)
    (Valid : D → Prop)
    (L : B → ℝ) (potential : D → ℝ) (gain : B → ℝ)
    (hvalid : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      Valid (segmentStep acc b).1)
    (hwork : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      acc.2 + L b + (potential (segmentStep acc b).1 - potential acc.1) +
        gain b ≤ (segmentStep acc b).2)
    {J : ℕ} (input : Fin J → B) (acc : D × ℝ) (hacc : Valid acc.1) :
    Valid ((List.ofFn input).foldl segmentStep acc).1 ∧
      acc.2 + (∑ j : Fin J, L (input j)) +
        (potential ((List.ofFn input).foldl segmentStep acc).1 -
          potential acc.1) +
        (∑ j : Fin J, gain (input j)) ≤
          ((List.ofFn input).foldl segmentStep acc).2 := by
  have h := foldl_segmentStep_lower_bound segmentStep Valid L potential gain
    hvalid hwork (List.ofFn input) acc hacc
  rw [tape_map_sum_ofFn input L, tape_map_sum_ofFn input gain] at h
  exact h

private theorem foldl_segmentStep_ofFn_lower_bound_of_initial_min
    (segmentStep : D × ℝ → B → D × ℝ)
    (Valid : D → Prop)
    (L : B → ℝ) (potential : D → ℝ) (gain : B → ℝ)
    (hvalid : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      Valid (segmentStep acc b).1)
    (hwork : ∀ (acc : D × ℝ) (b : B), Valid acc.1 →
      acc.2 + L b + (potential (segmentStep acc b).1 - potential acc.1) +
        gain b ≤ (segmentStep acc b).2)
    (initial : D) (hinitial : Valid initial)
    (hmin : ∀ d : D, Valid d → potential initial ≤ potential d)
    {J : ℕ} (input : Fin J → B) :
    (∑ j : Fin J, L (input j)) + (∑ j : Fin J, gain (input j)) ≤
      ((List.ofFn input).foldl segmentStep (initial, (0 : ℝ))).2 := by
  obtain ⟨hv, hw⟩ := foldl_segmentStep_ofFn_lower_bound
    segmentStep Valid L potential gain hvalid hwork input
    (initial, (0 : ℝ)) hinitial
  have hp := hmin _ hv
  simp only [zero_add] at hw
  linarith only [hw, hp]

end D5.S3.StatisticalMechanics.OneBitTransport

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitTransport

variable {B R S : Type*} [Fintype B] [DecidableEq B] [Fintype R]

/-- The state penalty is subtracted in the continuation. Its final value
is nonnegative, so it can be discarded after summing over the tape. -/
theorem work_from_rows
    (P : S → B × R → B × R → ℝ) (E : S → B × R → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y) (hs : ∀ r x, ∑ y, P r x y = 1)
    (rs : List S) (u : R → ℝ) (hu : ∀ v, 0 ≤ u v) (hu' : ∑ v, u v = 1)
    (penalty : R → ℝ) (hpen : ∀ v, 0 ≤ penalty v)
    (hstart : ∑ v, u v * penalty v = 0)
    (L gain : B → ℝ) (hrow : ∀ b v,
      L b - penalty v + gain b ≤
        rs.foldr (beforeStage P E) (fun z => -penalty z.2) (b, v))
    {J : ℕ} (input : Fin J → B) :
    (∑ j, L (input j)) + (∑ j, gain (input j)) ≤
      ((List.ofFn input).foldl (segmentStep P E rs) (u, (0 : ℝ))).2 := by
  let valid := fun a : R → ℝ => (∀ v, 0 ≤ a v) ∧ ∑ v, a v = 1
  let φ := fun a : R → ℝ => ∑ v, a v * penalty v
  refine foldl_segmentStep_ofFn_lower_bound_of_initial_min (segmentStep P E rs)
    valid L φ gain ?_ ?_ u ⟨hu,hu'⟩ ?_ input
  · intro acc b ha
    exact segmentStep_law P E hp hs rs acc b ha.1 ha.2
  · intro acc b ha
    have hm : ∑ v, acc.1 v = 1 := ha.2
    have hi := segmentStep_value P E rs acc b (fun v => -penalty v)
    have hle : (∑ v, acc.1 v * (L b - penalty v + gain b)) ≤
        ∑ v, acc.1 v * rs.foldr (beforeStage P E) (fun z => -penalty z.2) (b,v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hrow b v) (ha.1 v)
    have he : (∑ v, acc.1 v * (L b - penalty v + gain b)) =
        L b - φ acc.1 + gain b := by
      simp only [φ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hm, one_mul]
    rw [he] at hle
    simp only [mul_neg, Finset.sum_neg_distrib] at hi
    change acc.2 + L b + ((∑ v, (segmentStep P E rs acc b).1 v * penalty v) -
      φ acc.1) + gain b ≤ _
    linarith only [hi, hle]
  · intro a ha
    change (∑ v, u v * penalty v) ≤ ∑ v, a v * penalty v
    rw [hstart]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (ha.1 v) (hpen v)

end D5.S3.StatisticalMechanics.OneBitTransport
end
