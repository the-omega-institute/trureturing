/- GID: D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximal bundles are exactly unique valuation optima, never exhausted by finitely many. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Preorder.Finite

/-!
Library-search audit trail:
* Searches of `D5` for affordable bundles, unique best bundles, revealed-preference
  rationalization, budgets and weighted independence systems found no declaration
  relating a budget-feasible family to valuations. The `Analytic/Knapsack` modules
  treat fractional fills, greedy optima and duality for fixed weights;
  `Decision/ArbitraryPredictionOppositeOptima` fixes a prediction and varies a loss
  over Boolean actions; `ExperimentCost/MinimumCostRoleBasis` is about greedy linear
  bases. None states the equivalences here.
* Pinned Mathlib has no knapsack, revealed-preference or weighted-optimum packaging.
  It supplies `Maximal`, `Set.Finite.exists_maximalFor'` (used for the maximal
  extension), `Finset.sum_le_sum_of_subset`, `Finset.sum_ite_mem`, `Finset.sum_pair`,
  `Set.Infinite.exists_notMem_finset`, `Set.Finite.biUnion` and `Set.Infinite.sdiff`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection

variable {T : Type*}

/-- The total value a valuation assigns to a bundle of targets. -/
def totalValue (value : T → ℕ) (bundle : Finset T) : ℕ :=
  ∑ target ∈ bundle, value target

/-- A feasible bundle is the unique best feasible bundle of a valuation when every
other feasible bundle has strictly smaller total value. -/
def UniqueBest (Feasible : Finset T → Prop) (value : T → ℕ) (bundle : Finset T) : Prop :=
  Feasible bundle ∧
    ∀ other : Finset T, Feasible other → other ≠ bundle →
      totalValue value other < totalValue value bundle

/-- A bundle of targets is affordable when its total cost stays within the budget. -/
def Affordable (cost : T → ℕ) (budget : ℕ) (bundle : Finset T) : Prop :=
  ∑ target ∈ bundle, cost target ≤ budget

/-- The indicator valuation of a bundle gives one unit to each of its targets and
nothing to any other target. -/
noncomputable def indicatorValue (bundle : Finset T) : T → ℕ :=
  open Classical in fun target => if target ∈ bundle then 1 else 0

/-- For any feasibility predicate on finite bundles, a bundle is inclusion-maximal
feasible exactly when its own indicator valuation makes it the unique best feasible
bundle, and exactly when some natural-number valuation does. -/
theorem maximal_iff_uniqueBest_indicatorValue (Feasible : Finset T → Prop)
    (bundle : Finset T) :
    (Maximal Feasible bundle ↔ UniqueBest Feasible (indicatorValue bundle) bundle) ∧
      (Maximal Feasible bundle ↔ ∃ value : T → ℕ, UniqueBest Feasible value bundle) := by
  classical
  have forward :
      Maximal Feasible bundle → UniqueBest Feasible (indicatorValue bundle) bundle := by
    rintro ⟨feasible, maximal⟩
    refine ⟨feasible, fun other otherFeasible distinct => ?_⟩
    have strict : other ∩ bundle ⊂ bundle := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
      intro interEq
      have superset : bundle ⊆ other := by
        rw [← interEq]
        exact Finset.inter_subset_left
      exact distinct (Finset.Subset.antisymm (maximal otherFeasible superset) superset)
    have otherValue : totalValue (indicatorValue bundle) other = (other ∩ bundle).card := by
      simp [totalValue, indicatorValue, Finset.sum_ite_mem]
    have bundleValue : totalValue (indicatorValue bundle) bundle = bundle.card := by
      simp [totalValue, indicatorValue, Finset.sum_ite_mem]
    rw [otherValue, bundleValue]
    exact Finset.card_lt_card strict
  have backward :
      (∃ value : T → ℕ, UniqueBest Feasible value bundle) → Maximal Feasible bundle := by
    rintro ⟨value, feasible, best⟩
    refine ⟨feasible, fun other otherFeasible superset => ?_⟩
    rcases eq_or_ne other bundle with same | distinct
    · exact same.le
    · have smaller : totalValue value other < totalValue value bundle :=
        best other otherFeasible distinct
      have larger : totalValue value bundle ≤ totalValue value other :=
        Finset.sum_le_sum_of_subset superset
      exact absurd smaller (not_lt.mpr larger)
  exact ⟨⟨forward, fun best => backward ⟨_, best⟩⟩,
    ⟨fun isMaximal => ⟨_, forward isMaximal⟩, backward⟩⟩

/-- With finitely many free targets, an affordable bundle holds at most the free
targets plus `budget` targets of positive cost. -/
private theorem affordable_card_le (cost : T → ℕ) (budget : ℕ)
    (freeFinite : {target | cost target = 0}.Finite) {bundle : Finset T}
    (affordable : Affordable cost budget bundle) :
    bundle.card ≤ freeFinite.toFinset.card + budget := by
  classical
  have freePart :
      (bundle.filter fun target => cost target = 0).card ≤ freeFinite.toFinset.card :=
    Finset.card_le_card fun target mem =>
      freeFinite.mem_toFinset.mpr (Finset.mem_filter.mp mem).2
  have costlyPart : (bundle.filter fun target => ¬cost target = 0).card ≤ budget :=
    calc (bundle.filter fun target => ¬cost target = 0).card
        = ∑ _target ∈ bundle.filter fun target => ¬cost target = 0, 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ target ∈ bundle.filter fun target => ¬cost target = 0, cost target :=
          Finset.sum_le_sum fun target mem =>
            Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp mem).2
      _ ≤ ∑ target ∈ bundle, cost target :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ budget := affordable
  have split := Finset.card_filter_add_card_filter_not
    (s := bundle) (fun target => cost target = 0)
  omega

/-- With finitely many free targets, every affordable bundle extends to a maximal
affordable bundle: among its affordable supersets, cardinality is bounded, so one of
largest cardinality exists and admits no proper affordable extension. -/
private theorem exists_maximal_affordable_superset (cost : T → ℕ) (budget : ℕ)
    (freeFinite : {target | cost target = 0}.Finite) {bundle : Finset T}
    (affordable : Affordable cost budget bundle) :
    ∃ maximal : Finset T, bundle ⊆ maximal ∧ Maximal (Affordable cost budget) maximal := by
  let supersets : Set (Finset T) := {other | Affordable cost budget other ∧ bundle ⊆ other}
  have cardsFinite : (Finset.card '' supersets).Finite := by
    refine (Set.finite_le_nat (freeFinite.toFinset.card + budget)).subset ?_
    rintro _ ⟨other, ⟨otherAffordable, _⟩, rfl⟩
    exact affordable_card_le cost budget freeFinite otherAffordable
  obtain ⟨maximal, ⟨maximalAffordable, subset⟩, largest⟩ :=
    Set.Finite.exists_maximalFor' Finset.card supersets cardsFinite
      ⟨bundle, affordable, Finset.Subset.refl bundle⟩
  refine ⟨maximal, subset, maximalAffordable, fun other otherAffordable larger => ?_⟩
  exact (Finset.eq_of_subset_of_card_le larger
    (largest ⟨otherAffordable, subset.trans larger⟩ (Finset.card_le_card larger))).ge

/-- With infinitely many free targets, no affordable bundle is maximal: a free
target outside the bundle can always be added. -/
private theorem not_maximal_affordable_of_free_infinite (cost : T → ℕ) (budget : ℕ)
    (freeInfinite : {target | cost target = 0}.Infinite) (bundle : Finset T) :
    ¬Maximal (Affordable cost budget) bundle := by
  classical
  rintro ⟨affordable, maximal⟩
  obtain ⟨free, freeCost, notMem⟩ := freeInfinite.exists_notMem_finset bundle
  have insertAffordable : Affordable cost budget (insert free bundle) := by
    have zeroCost : cost free = 0 := freeCost
    unfold Affordable
    rw [Finset.sum_insert notMem, zeroCost, zero_add]
    exact affordable
  exact notMem (maximal insertAffordable (Finset.subset_insert free bundle)
    (Finset.mem_insert_self free bundle))

/-- Every affordable bundle extends to the unique best affordable bundle of some
valuation exactly when only finitely many targets are free. -/
theorem free_finite_iff_affordable_extends_to_uniqueBest (cost : T → ℕ) (budget : ℕ) :
    {target | cost target = 0}.Finite ↔
      ∀ bundle : Finset T, Affordable cost budget bundle →
        ∃ (value : T → ℕ) (maximal : Finset T),
          bundle ⊆ maximal ∧ UniqueBest (Affordable cost budget) value maximal := by
  constructor
  · intro freeFinite bundle affordable
    obtain ⟨maximal, subset, isMaximal⟩ :=
      exists_maximal_affordable_superset cost budget freeFinite affordable
    obtain ⟨value, best⟩ := (maximal_iff_uniqueBest_indicatorValue _ maximal).2.mp isMaximal
    exact ⟨value, maximal, subset, best⟩
  · intro extension
    refine Set.not_infinite.mp fun freeInfinite => ?_
    obtain ⟨value, maximal, _, best⟩ :=
      extension ∅ (by simp [Affordable])
    exact not_maximal_affordable_of_free_infinite cost budget freeInfinite maximal
      ((maximal_iff_uniqueBest_indicatorValue _ maximal).2.mpr ⟨value, best⟩)

/-- Two distinct targets are never jointly affordable exactly when their costs
together exceed the budget. When, moreover, free targets are finite and each
target alone is affordable, each target is kept by the unique best affordable
bundle of some valuation that drops the other. -/
theorem scarce_pair_exclusion_and_opposite_uniqueBest (cost : T → ℕ) (budget : ℕ)
    {first second : T} (distinct : first ≠ second) :
    (budget < cost first + cost second ↔
        ∀ bundle : Finset T, Affordable cost budget bundle →
          ¬(first ∈ bundle ∧ second ∈ bundle)) ∧
      ({target | cost target = 0}.Finite → cost first ≤ budget → cost second ≤ budget →
        budget < cost first + cost second →
        ∃ (firstValue secondValue : T → ℕ) (firstBundle secondBundle : Finset T),
          UniqueBest (Affordable cost budget) firstValue firstBundle ∧
            UniqueBest (Affordable cost budget) secondValue secondBundle ∧
            first ∈ firstBundle ∧ second ∉ firstBundle ∧
            second ∈ secondBundle ∧ first ∉ secondBundle) := by
  classical
  have exclusionIff :
      budget < cost first + cost second ↔
        ∀ bundle : Finset T, Affordable cost budget bundle →
          ¬(first ∈ bundle ∧ second ∈ bundle) := by
    constructor
    · rintro scarce bundle affordable ⟨firstMem, secondMem⟩
      have pairSubset : ({first, second} : Finset T) ⊆ bundle := by
        intro target mem
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact firstMem
        · rw [Finset.mem_singleton.mp mem]
          exact secondMem
      have pairSum :
          ∑ target ∈ ({first, second} : Finset T), cost target ≤
            ∑ target ∈ bundle, cost target :=
        Finset.sum_le_sum_of_subset pairSubset
      rw [Finset.sum_pair distinct] at pairSum
      have within : ∑ target ∈ bundle, cost target ≤ budget := affordable
      omega
    · intro exclusion
      refine lt_of_not_ge fun fits => exclusion {first, second} ?_
        ⟨Finset.mem_insert_self first _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self second)⟩
      unfold Affordable
      rw [Finset.sum_pair distinct]
      exact fits
  refine ⟨exclusionIff, fun freeFinite firstAffordable secondAffordable scarce => ?_⟩
  have exclusion := exclusionIff.mp scarce
  obtain ⟨firstBundle, firstSubset, firstMaximal⟩ :=
    exists_maximal_affordable_superset cost budget freeFinite (bundle := {first})
      (by simpa [Affordable] using firstAffordable)
  obtain ⟨secondBundle, secondSubset, secondMaximal⟩ :=
    exists_maximal_affordable_superset cost budget freeFinite (bundle := {second})
      (by simpa [Affordable] using secondAffordable)
  obtain ⟨firstValue, firstBest⟩ :=
    (maximal_iff_uniqueBest_indicatorValue _ firstBundle).2.mp firstMaximal
  obtain ⟨secondValue, secondBest⟩ :=
    (maximal_iff_uniqueBest_indicatorValue _ secondBundle).2.mp secondMaximal
  have firstMem : first ∈ firstBundle := firstSubset (Finset.mem_singleton_self first)
  have secondMem : second ∈ secondBundle := secondSubset (Finset.mem_singleton_self second)
  refine ⟨firstValue, secondValue, firstBundle, secondBundle,
    firstBest, secondBest, firstMem, ?_, secondMem, ?_⟩
  · exact fun secondIn => exclusion firstBundle firstBest.1 ⟨firstMem, secondIn⟩
  · exact fun firstIn => exclusion secondBundle secondBest.1 ⟨firstIn, secondMem⟩

/-- One valuation has at most one unique best feasible bundle. -/
private theorem uniqueBest_unique {Feasible : Finset T → Prop} {value : T → ℕ}
    {left right : Finset T} (leftBest : UniqueBest Feasible value left)
    (rightBest : UniqueBest Feasible value right) : left = right :=
  Classical.byContradiction fun distinct =>
    lt_asymm (leftBest.2 right rightBest.1 (Ne.symm distinct))
      (rightBest.2 left leftBest.1 distinct)

/-- Every finite set of valuations misses infinitely many bundles that are the
unique best affordable bundle of some valuation exactly when free targets are
finite and infinitely many targets are affordable on their own. -/
theorem finite_valuations_miss_infinitely_many_uniqueBest_iff
    (cost : T → ℕ) (budget : ℕ) :
    (∀ valuations : Set (T → ℕ), valuations.Finite →
        {bundle : Finset T |
          (∃ value, UniqueBest (Affordable cost budget) value bundle) ∧
            ∀ value ∈ valuations,
              ¬UniqueBest (Affordable cost budget) value bundle}.Infinite) ↔
      {target | cost target = 0}.Finite ∧ {target | cost target ≤ budget}.Infinite := by
  classical
  constructor
  · intro miss
    have bestInfinite := miss ∅ Set.finite_empty
    refine ⟨Set.not_infinite.mp fun freeInfinite => ?_, fun frontierFinite => ?_⟩
    · refine bestInfinite (Set.finite_empty.subset ?_)
      rintro bundle ⟨⟨value, best⟩, _⟩
      exact not_maximal_affordable_of_free_infinite cost budget freeInfinite bundle
        ((maximal_iff_uniqueBest_indicatorValue _ bundle).2.mpr ⟨value, best⟩)
    · refine bestInfinite
        ((frontierFinite.toFinset.powerset : Set (Finset T)).toFinite.subset ?_)
      rintro bundle ⟨⟨_, best⟩, _⟩
      refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun target mem => ?_)
      exact frontierFinite.mem_toFinset.mpr
        (le_trans (Finset.single_le_sum_of_canonicallyOrdered mem) best.1)
  · rintro ⟨freeFinite, frontierInfinite⟩ valuations valuationsFinite
    have pickedFinite :
        (⋃ value ∈ valuations,
          {bundle | UniqueBest (Affordable cost budget) value bundle}).Finite :=
      valuationsFinite.biUnion fun _ _ =>
        Set.Subsingleton.finite fun _ leftBest _ rightBest =>
          uniqueBest_unique leftBest rightBest
    have bestInfinite :
        {bundle : Finset T |
          ∃ value, UniqueBest (Affordable cost budget) value bundle}.Infinite := by
      intro bestFinite
      refine frontierInfinite
        ((bestFinite.biUnion fun bundle _ => bundle.finite_toSet).subset ?_)
      intro target affordableTarget
      obtain ⟨maximal, subset, isMaximal⟩ :=
        exists_maximal_affordable_superset cost budget freeFinite (bundle := {target})
          (by simpa [Affordable] using affordableTarget)
      exact Set.mem_iUnion₂.mpr
        ⟨maximal, (maximal_iff_uniqueBest_indicatorValue _ maximal).2.mp isMaximal,
          subset (Finset.mem_singleton_self target)⟩
    refine (bestInfinite.sdiff pickedFinite).mono ?_
    rintro bundle ⟨best, notPicked⟩
    exact ⟨best, fun value valueMem valueBest =>
      notPicked (Set.mem_iUnion₂.mpr ⟨value, valueMem, valueBest⟩)⟩

#print axioms maximal_iff_uniqueBest_indicatorValue
#print axioms free_finite_iff_affordable_extends_to_uniqueBest
#print axioms scarce_pair_exclusion_and_opposite_uniqueBest
#print axioms finite_valuations_miss_infinitely_many_uniqueBest_iff

end D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection

end
