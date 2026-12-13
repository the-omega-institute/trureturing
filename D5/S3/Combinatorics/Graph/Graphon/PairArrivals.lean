/- GID: D5/S3/Combinatorics/Graph/Graphon/PairArrivals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/PairArrivals
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Fixed types give independent pair arrivals and compatible early and late cuts. -/

import D5.S3.Combinatorics.Graph.Graphon.DeletionConnectivity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Fixed types give independent pair arrivals and compatible early and late cuts. -/

section

/-!
# Early and late arrivals at fixed vertex types

Each unordered pair has one status. Status zero is present at the early cut,
status one arrives between the cuts, and status two is absent at the later cut.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V Ω : Type*}

/-- The graph at a cut, with a specified set of available edge coordinates. -/
def cutGraphOn (S : Set (Sym2 V)) (stage : Fin 3) (z : S → Fin 3) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ S, z ⟨e, he⟩ < stage}

/-- Assemble the simple graph from the statuses on all unordered pairs. -/
def cutGraph (Z : Sym2 V → Ω → Fin 3) (stage : Fin 3) (ω : Ω) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | Z e ω < stage}

@[simp] theorem cutGraph_adj (Z : Sym2 V → Ω → Fin 3) {stage : Fin 3}
    {ω : Ω} {i j : V} :
    (cutGraph Z stage ω).Adj i j ↔ Z s(i, j) ω < stage ∧ i ≠ j :=
  SimpleGraph.fromEdgeSet_adj _

theorem cutGraph_mono (Z : Sym2 V → Ω → Fin 3) (ω : Ω) :
    Monotone (fun stage => cutGraph Z stage ω) :=
  fun _ _ h => SimpleGraph.fromEdgeSet_mono (fun _ he => lt_of_lt_of_le he h)

variable (Z : Sym2 V → Ω → Fin 3)

/-- The early low-degree event in the graph used by the deterministic bridge. -/
def lowEvent (r : ℕ) (i : V) : Set Ω :=
  {ω | i ∈ (cutGraph Z 1 ω).lowDegreeVertices r}

private def residualEdges (i j : V) : Set (Sym2 V) :=
  {e | i ∈ e ∧ e ≠ s(i, j)}

private def lowOn (r : ℕ) (i : V) (S : Set (Sym2 V)) : Set (S → Fin 3) :=
  {z | i ∈ (cutGraphOn S 1 z).lowDegreeVertices r}

/-- The early low-degree event at `i` with the shared edge `ij` deleted. -/
def residualEvent (r : ℕ) (i j : V) : Set Ω :=
  (fun ω (e : residualEdges i j) => Z e ω) ⁻¹' lowOn r i (residualEdges i j)

/-- A given status of the unordered pair `ij`. -/
def statusEvent (i j : V) (k : Fin 3) : Set Ω :=
  {ω | Z s(i, j) ω = k}

theorem mem_residualEvent_iff {r : ℕ} {i j : V} {ω : Ω} :
    ω ∈ residualEvent Z r i j ↔ ((cutGraph Z 1 ω).neighborSet i \ {j}).ncard ≤ r := by
  change ((cutGraphOn (residualEdges i j) 1 (fun e => Z e ω)).neighborSet i).ncard ≤ r ↔ _
  have hNeighbors :
      (cutGraphOn (residualEdges i j) 1 (fun e => Z e ω)).neighborSet i =
        (cutGraph Z 1 ω).neighborSet i \ {j} := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      cutGraphOn, SimpleGraph.fromEdgeSet_adj, cutGraph_adj, Set.mem_ofPred_eq,
      residualEdges, Sym2.mem_mk_left, true_and]
    constructor
    · rintro ⟨⟨h, hv⟩, hi⟩
      exact ⟨⟨hv, hi⟩, fun hEq => h (congrArg (fun w => s(i, w)) hEq)⟩
    · rintro ⟨⟨hv, hi⟩, hne⟩
      exact ⟨⟨fun h => ((Sym2.eq_iff.mp h).elim (fun h => hne h.2) (fun h => hi h.2.symm)), hv⟩, hi⟩
  rw [hNeighbors]

theorem lowEvent_subset_residualEvent [Finite V] (r : ℕ) (i j : V) :
    lowEvent Z r i ⊆ residualEvent Z r i j := by
  intro ω hω
  exact (mem_residualEvent_iff Z).mpr
    ((Set.ncard_le_ncard Set.sdiff_subset).trans hω)

private theorem residual_inter_early_absent_subset (r : ℕ) (i j : V) :
    residualEvent Z r i j ∩ (statusEvent Z i j 0)ᶜ ⊆ lowEvent Z r i := by
  rintro ω ⟨hRest, hAbsent⟩
  have hNot : j ∉ (cutGraph Z 1 ω).neighborSet i := by
    intro hAdj
    exact hAbsent (by
      have h := (cutGraph_adj Z).mp hAdj
      change Z s(i, j) ω = 0
      have := h.1
      omega)
  have hEq : (cutGraph Z 1 ω).neighborSet i \ {j} = (cutGraph Z 1 ω).neighborSet i := by
    ext v
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hv hvj => hNot (hvj ▸ hv)
  change ((cutGraph Z 1 ω).neighborSet i).ncard ≤ r
  rw [← hEq]
  exact (mem_residualEvent_iff Z).mp hRest

theorem new_adj_iff {ω : Ω} {i j : V} :
    (cutGraph Z 2 ω).Adj i j ∧ ¬ (cutGraph Z 1 ω).Adj i j ↔
      i ≠ j ∧ ω ∈ statusEvent Z i j 1 := by
  simp only [cutGraph_adj, statusEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hLate, hne⟩, hEarly⟩
    have hNot : ¬ Z s(i, j) ω < 1 := fun h => hEarly ⟨h, hne⟩
    exact ⟨hne, by omega⟩
  · rintro ⟨hne, h⟩
    exact ⟨⟨by omega, hne⟩, fun hEarly => by have := hEarly.1; omega⟩

variable [MeasurableSpace Ω]

section Independent

variable [Fintype V] {μ : Measure Ω}
variable (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)

include hZ hInd

private theorem indep_blocks (S T : Set (Sym2 V)) (hST : Disjoint S T)
    (A : Set (S → Fin 3)) (B : Set (T → Fin 3)) :
    IndepSet ((fun ω (e : S) => Z e ω) ⁻¹' A)
      ((fun ω (e : T) => Z e ω) ⁻¹' B) μ := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  exact (indepFun_iff_indepSet_preimage
    (Measurable.of_eval fun e : S => hZ e)
    (Measurable.of_eval fun e : T => hZ e)).mp
      (hInd.indepFun_set S T hST hZ) A B .of_discrete .of_discrete

theorem indep_residualEvents {r : ℕ} {i j : V} (hij : i ≠ j) :
    IndepSet (residualEvent Z r i j) (residualEvent Z r j i) μ := by
  refine indep_blocks Z hZ hInd _ _ (Set.disjoint_left.mpr ?_) _ _
  intro e hi hj
  exact hi.2 ((Sym2.mem_and_mem_iff hij).mp ⟨hi.1, hj.1⟩)

theorem indep_residualEvent_pairStatus (r : ℕ) (i j : V) (A : Set (Fin 3)) :
    IndepSet (residualEvent Z r i j) ((Z s(i, j)) ⁻¹' A) μ := by
  let S : Set (Sym2 V) := {s(i, j)}
  have hd : Disjoint (residualEdges i j) S := Set.disjoint_left.mpr
    (fun _ he heS => he.2 heS)
  exact indep_blocks Z hZ hInd _ S hd _
    {z | z ⟨s(i, j), rfl⟩ ∈ A}

theorem indep_residualIntersection_pairStatus (r : ℕ) (i j : V) (A : Set (Fin 3)) :
    IndepSet (residualEvent Z r i j ∩ residualEvent Z r j i)
      ((Z s(i, j)) ⁻¹' A) μ := by
  let T := residualEdges i j ∪ residualEdges j i
  let S : Set (Sym2 V) := {s(i, j)}
  have hd : Disjoint T S := Set.disjoint_left.mpr (by
    rintro e (hi | hj) he
    · exact hi.2 he
    · exact hj.2 (he.trans Sym2.eq_swap))
  exact indep_blocks Z hZ hInd T S hd
    ((fun z (e : residualEdges i j) => z ⟨e, Or.inl e.property⟩) ⁻¹'
      lowOn r i (residualEdges i j) ∩
     (fun z (e : residualEdges j i) => z ⟨e, Or.inr e.property⟩) ⁻¹'
      lowOn r j (residualEdges j i))
    {z | z ⟨s(i, j), rfl⟩ ∈ A}

omit hInd in
theorem measurableSet_lowEvent (r : ℕ) (i : V) : MeasurableSet (lowEvent Z r i) := by
  classical
  let A : Set (Sym2 V → Fin 3) := {z |
    i ∈ (SimpleGraph.fromEdgeSet {e | z e < 1}).lowDegreeVertices r}
  exact (MeasurableSet.of_discrete (s := A)).preimage (Measurable.of_eval hZ)


omit [Fintype V] hZ hInd in
private theorem measureReal_inter_eq_mul {A B : Set Ω} (h : IndepSet A B μ) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  simp only [Measure.real, h.measure_inter_eq_mul, ENNReal.toReal_mul]

/-- The full low-degree probability is at least `(1-p)` times the deleted-edge probability. -/
theorem one_sub_mul_residualProb_le_lowProb (r : ℕ) (i j : V) {p : ℝ}
    (hp : μ.real (statusEvent Z i j 0) ≤ p) :
    (1 - p) * μ.real (residualEvent Z r i j) ≤ μ.real (lowEvent Z r i) := by
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have hStatus : MeasurableSet (statusEvent Z i j 0) :=
    (measurableSet_singleton _).preimage (hZ _)
  have h : IndepSet (residualEvent Z r i j) (statusEvent Z i j 0)ᶜ μ :=
    indep_residualEvent_pairStatus Z hZ hInd r i j ({0}ᶜ)
  calc
    _ ≤ μ.real (residualEvent Z r i j) * (1 - μ.real (statusEvent Z i j 0)) := by
      rw [mul_comm (1 - p)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) measureReal_nonneg
    _ = μ.real (residualEvent Z r i j ∩ (statusEvent Z i j 0)ᶜ) := by
      rw [measureReal_inter_eq_mul h, measureReal_compl hStatus, probReal_univ]
    _ ≤ _ := measureReal_mono (residual_inter_early_absent_subset Z r i j)

private theorem residualProb_mul_le (r : ℕ) {i j : V} {p : ℝ} (hp : p < 1)
    (hEarly : ∀ u v : V, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) (hij : i ≠ j) :
    μ.real (residualEvent Z r i j) * μ.real (residualEvent Z r j i) ≤
      μ.real (lowEvent Z r i) * μ.real (lowEvent Z r j) / (1 - p)^2 := by
  have hDen : 0 < 1 - p := sub_pos.mpr hp
  have hi := one_sub_mul_residualProb_le_lowProb Z hZ hInd r i j (hEarly i j hij)
  have hj := one_sub_mul_residualProb_le_lowProb Z hZ hInd r j i (hEarly j i hij.symm)
  apply (le_div_iff₀ (sq_pos_of_pos hDen)).mpr
  calc
    _ = ((1 - p) * μ.real (residualEvent Z r i j)) *
        ((1 - p) * μ.real (residualEvent Z r j i)) := by ring
    _ ≤ _ := mul_le_mul hi hj (by positivity) measureReal_nonneg

theorem lowProb_inter_le (r : ℕ) {i j : V} {p : ℝ} (hp : p < 1)
    (hEarly : ∀ u v : V, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) (hij : i ≠ j) :
    μ.real (lowEvent Z r i ∩ lowEvent Z r j) ≤
      μ.real (lowEvent Z r i) * μ.real (lowEvent Z r j) / (1 - p)^2 := by
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  calc
    _ ≤ μ.real (residualEvent Z r i j ∩ residualEvent Z r j i) :=
      measureReal_mono (Set.inter_subset_inter (lowEvent_subset_residualEvent Z r i j)
        (lowEvent_subset_residualEvent Z r j i))
    _ = μ.real (residualEvent Z r i j) * μ.real (residualEvent Z r j i) :=
      measureReal_inter_eq_mul (indep_residualEvents Z hZ hInd hij)
    _ ≤ _ := residualProb_mul_le Z hZ hInd r hp hEarly hij

/-- A new edge at the later cut whose endpoints both had low degree at the early cut. -/
def lateLowPair (r : ℕ) (i j : V) : Set Ω :=
  (lowEvent Z r i ∩ lowEvent Z r j) ∩ statusEvent Z i j 1

theorem lateLowPair_prob_le (r : ℕ) {i j : V} {p q : ℝ} (hp : p < 1)
    (hEarly : ∀ u v : V, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p)
    (hLate : μ.real (statusEvent Z i j 1) ≤ q) (hij : i ≠ j) :
    μ.real (lateLowPair Z r i j) ≤
      q * (μ.real (lowEvent Z r i) * μ.real (lowEvent Z r j) / (1 - p)^2) := by
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have h := indep_residualIntersection_pairStatus Z hZ hInd r i j ({1} : Set (Fin 3))
  change IndepSet (residualEvent Z r i j ∩ residualEvent Z r j i) (statusEvent Z i j 1) μ at h
  calc
    _ ≤ μ.real ((residualEvent Z r i j ∩ residualEvent Z r j i) ∩ statusEvent Z i j 1) :=
      measureReal_mono (Set.inter_subset_inter (Set.inter_subset_inter
        (lowEvent_subset_residualEvent Z r i j) (lowEvent_subset_residualEvent Z r j i)) (fun _ h => h))
    _ = (μ.real (residualEvent Z r i j) * μ.real (residualEvent Z r j i)) *
        μ.real (statusEvent Z i j 1) := by
      rw [measureReal_inter_eq_mul h,
        measureReal_inter_eq_mul (indep_residualEvents Z hZ hInd hij)]
    _ ≤ _ := by
      rw [mul_comm q]
      exact mul_le_mul (residualProb_mul_le Z hZ hInd r hp hEarly hij) hLate
        measureReal_nonneg (by positivity)

end Independent

/-- The real-valued low-degree count, in the same graph as the deletion bridge. -/
noncomputable def lowCount (r : ℕ) (ω : Ω) : ℝ :=
  ((cutGraph Z 1 ω).lowDegreeVertices r).ncard

/-- The sum of the early low-degree probabilities. -/
noncomputable def lowMean [Fintype V] (μ : Measure Ω) (r : ℕ) : ℝ :=
  ∑ i : V, μ.real (lowEvent Z r i)

section Moments

variable [Fintype V] {μ : Measure Ω}
variable (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)

private noncomputable def lowIndicator (r : ℕ) (i : V) : Ω → ℝ :=
  (lowEvent Z r i).indicator 1

omit [MeasurableSpace Ω] in
private theorem lowCount_eq_sum (r : ℕ) :
    lowCount Z r = fun ω => ∑ i : V, lowIndicator Z r i ω := by
  classical
  funext ω
  simp only [lowIndicator, Set.indicator_apply, Pi.one_apply, lowCount, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  let B := (cutGraph Z 1 ω).lowDegreeVertices r
  have hFin : B.toFinite.toFinset = Finset.univ.filter (fun i => ω ∈ lowEvent Z r i) := by
    ext i
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  exact_mod_cast (Set.ncard_eq_toFinset_card B B.toFinite).trans (congrArg Finset.card hFin)

include hZ

private theorem memLp_lowIndicator [IsFiniteMeasure μ] (r : ℕ) (i : V) :
    MemLp (lowIndicator Z r i) 2 μ :=
  memLp_indicator_const _ (measurableSet_lowEvent Z hZ r i).nullMeasurableSet _
    (Or.inr (measure_ne_top _ _))

theorem memLp_lowCount [IsFiniteMeasure μ] (r : ℕ) :
    MemLp (lowCount Z r) 2 μ := by
  have hSum : lowCount Z r = ∑ i : V, lowIndicator Z r i := by
    rw [lowCount_eq_sum]
    funext ω
    simp only [Finset.sum_apply]
  rw [hSum]
  exact memLp_finsetSum' Finset.univ (fun i _ => memLp_lowIndicator Z hZ r i (μ := μ))

theorem integral_lowCount [IsFiniteMeasure μ] (r : ℕ) :
    ∫ ω, lowCount Z r ω ∂μ = lowMean Z μ r := by
  rw [lowCount_eq_sum, integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => integral_indicator_one (measurableSet_lowEvent Z hZ r i))
  · exact fun i _ => (memLp_lowIndicator Z hZ r i (μ := μ)).integrable (by norm_num)

private theorem lowIndicator_covariance [IsProbabilityMeasure μ] (r : ℕ) (i j : V) :
    cov[lowIndicator Z r i, lowIndicator Z r j; μ] =
      μ.real (lowEvent Z r i ∩ lowEvent Z r j) -
        μ.real (lowEvent Z r i) * μ.real (lowEvent Z r j) := by
  have h i := measurableSet_lowEvent Z hZ r i
  rw [covariance_eq_sub (memLp_lowIndicator Z hZ r i) (memLp_lowIndicator Z hZ r j)]
  have hm : lowIndicator Z r i * lowIndicator Z r j =
      (lowEvent Z r i ∩ lowEvent Z r j).indicator (1 : Ω → ℝ) := by
    classical
    funext ω
    by_cases hi : ω ∈ lowEvent Z r i <;> by_cases hj : ω ∈ lowEvent Z r j <;>
      simp [lowIndicator, hi, hj]
  rw [hm]
  simp only [lowIndicator, integral_indicator_one (h i), integral_indicator_one (h j),
    integral_indicator_one ((h i).inter (h j))]

include hInd in
theorem variance_lowCount_le (r : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp : p < 1)
    (hEarly : ∀ u v : V, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    Var[lowCount Z r; μ] ≤
      lowMean Z μ r + (((1 - p)^2)⁻¹ - 1) * (lowMean Z μ r)^2 := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let a (i : V) := μ.real (lowEvent Z r i)
  let c := ((1 - p)^2)⁻¹ - 1
  have hDen : 0 < 1 - p := sub_pos.mpr hp
  have hPow : (1 - p)^2 ≤ 1 := by
    have h : (1 - p)^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hDen.le (by linarith) _
    simpa using h
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [sub_nonneg, one_le_inv₀ (sq_pos_of_pos hDen)]
    simpa using hPow
  rw [lowCount_eq_sum, variance_fun_sum (memLp_lowIndicator Z hZ r)]
  calc
    _ ≤ ∑ i : V, ∑ j : V, ((if i = j then a i else 0) + c * (a i * a j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [lowIndicator_covariance Z hZ r i j]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, Set.inter_self]
        have ha : 0 ≤ a i := measureReal_nonneg
        change a i - a i * a i ≤ a i + c * (a i * a i)
        linarith [mul_nonneg ha ha, mul_nonneg hc (mul_nonneg ha ha)]
      · rw [ite_eq_right hij, zero_add]
        have hJoint := lowProb_inter_le Z hZ hInd r hp hEarly hij
        change μ.real (lowEvent Z r i ∩ lowEvent Z r j) ≤ a i * a j / (1 - p)^2 at hJoint
        change μ.real (lowEvent Z r i ∩ lowEvent Z r j) - a i * a j ≤ c * (a i * a j)
        calc
          _ ≤ a i * a j / (1 - p)^2 - a i * a j := sub_le_sub_right hJoint _
          _ = _ := by dsimp [c]; rw [div_eq_mul_inv]; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change (∑ i : V, a i) + (∑ i : V, ∑ j : V, c * (a i * a j)) =
        (∑ i : V, a i) + c * (∑ i : V, a i)^2
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]


include hInd in
theorem lowCount_deviation_prob_le (r : ℕ) {p t : ℝ}
    (hp₀ : 0 ≤ p) (hp : p < 1) (ht : 0 < t)
    (hEarly : ∀ u v : V, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    μ.real {ω | t ≤ |lowCount Z r ω - lowMean Z μ r|} ≤
      (lowMean Z μ r + (((1 - p)^2)⁻¹ - 1) * (lowMean Z μ r)^2) / t^2 := by
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have h := meas_ge_le_variance_div_sq (memLp_lowCount Z hZ r (μ := μ)) ht
  rw [integral_lowCount Z hZ r] at h
  have hNonneg : 0 ≤ Var[lowCount Z r; μ] / t^2 := by
    exact div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  calc
    _ ≤ Var[lowCount Z r; μ] / t^2 := by
      simpa only [Measure.real, ENNReal.toReal_ofReal hNonneg] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top h
    _ ≤ _ := div_le_div_of_nonneg_right (variance_lowCount_le Z hZ hInd r hp₀ hp hEarly)
      (sq_nonneg _)

end Moments

/-- The exact edge condition needed by the deterministic deletion bridge at the later cut. -/
def noNewLowEdges (r : ℕ) (ω : Ω) : Prop :=
  ∀ ⦃i j⦄, i ∈ (cutGraph Z 1 ω).lowDegreeVertices r →
    j ∈ (cutGraph Z 1 ω).lowDegreeVertices r →
    (cutGraph Z 2 ω).Adj i j → (cutGraph Z 1 ω).Adj i j

omit [MeasurableSpace Ω] in
theorem noNewLowEdges_of_le {r : ℕ} {ω : Ω} {J : SimpleGraph V}
    (h : noNewLowEdges Z r ω) (hJ : J ≤ cutGraph Z 2 ω) {i j : V}
    (hi : i ∈ (cutGraph Z 1 ω).lowDegreeVertices r)
    (hj : j ∈ (cutGraph Z 1 ω).lowDegreeVertices r) (hAdj : J.Adj i j) :
    (cutGraph Z 1 ω).Adj i j :=
  h hi hj (hJ hAdj)

omit [MeasurableSpace Ω] in
private theorem lateLowPair_symm (r : ℕ) (i j : V) :
    lateLowPair Z r i j = lateLowPair Z r j i := by
  have hStatus : statusEvent Z i j 1 = statusEvent Z j i 1 := by
    simp only [statusEvent, Sym2.eq_swap (a := i) (b := j)]
  rw [lateLowPair, lateLowPair, Set.inter_comm (lowEvent Z r i), hStatus]

section UnionBound

variable [Fintype V] {μ : Measure Ω}

/-- Conditional failure probability for the bridge's no-new-edge condition. -/
theorem noNewLowEdges_failure_prob_le
    (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) {p q : ℝ} (hp : p < 1) (hq : 0 ≤ q)
    (hEarly : ∀ i j : V, i ≠ j → μ.real (statusEvent Z i j 0) ≤ p)
    (hLate : ∀ i j : V, i ≠ j → μ.real (statusEvent Z i j 1) ≤ q) :
    μ.real {ω | ¬ noNewLowEdges Z r ω} ≤
      q * (lowMean Z μ r)^2 / (2 * (1 - p)^2) := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let a (i : V) := μ.real (lowEvent Z r i)
  let weight (ij : V × V) := a ij.1 * a ij.2
  let upper := Finset.univ.filter (fun ij : V × V => ij.1 < ij.2)
  let lower := Finset.univ.filter (fun ij : V × V => ij.2 < ij.1)
  let bad (ij : V × V) : Set Ω := if ij.1 < ij.2 then lateLowPair Z r ij.1 ij.2 else ∅
  have hUnion : {ω | ¬ noNewLowEdges Z r ω} = ⋃ ij, bad ij := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      simp only [noNewLowEdges, not_forall] at h
      obtain ⟨i, j, hi, hj, hqAdj, hpAdj⟩ := h
      obtain ⟨hne, hLateStatus⟩ := (new_adj_iff Z).mp ⟨hqAdj, hpAdj⟩
      have hPair : ω ∈ lateLowPair Z r i j := ⟨⟨hi, hj⟩, hLateStatus⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), by simpa [bad, hlt] using hPair⟩
      · exact ⟨(j, i), by simpa [bad, hgt, ← lateLowPair_symm Z r i j] using hPair⟩
    · rintro ⟨⟨i, j⟩, hBad⟩ h
      by_cases hij : i < j
      · have hpq : ω ∈ lateLowPair Z r i j := by simpa [bad, hij] using hBad
        obtain ⟨hLateAdj, hEarlyAdj⟩ := (new_adj_iff Z).mpr ⟨ne_of_lt hij, hpq.2⟩
        exact hEarlyAdj (h hpq.1.1 hpq.1.2 hLateAdj)
      · simp [bad, hij] at hBad
  have hSwap : ∑ ij ∈ lower, weight ij = ∑ ij ∈ upper, weight ij := by
    refine Finset.sum_bij (fun ij _ => ij.swap) ?_ ?_ ?_ ?_
    · intro ij hij
      simpa [upper, lower] using hij
    · intro i _ j _ hij
      exact Prod.swap_injective hij
    · intro ij hij
      refine ⟨ij.swap, ?_, Prod.swap_swap _⟩
      simpa [upper, lower] using hij
    · intro ij _
      exact mul_comm _ _
  have hDisj : Disjoint upper lower := by
    refine Finset.disjoint_left.mpr ?_
    intro ij hu hl
    have hu' : ij.1 < ij.2 := (Finset.mem_filter.mp hu).2
    have hl' : ij.2 < ij.1 := (Finset.mem_filter.mp hl).2
    exact (lt_asymm hu') hl'
  have hHalf : 2 * (∑ ij ∈ upper, weight ij) ≤ (lowMean Z μ r)^2 := by
    calc
      _ = (∑ ij ∈ upper, weight ij) + (∑ ij ∈ lower, weight ij) := by rw [hSwap, two_mul]
      _ = ∑ ij ∈ upper ∪ lower, weight ij := (Finset.sum_union hDisj).symm
      _ ≤ ∑ ij : V × V, weight ij :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
          exact mul_nonneg measureReal_nonneg measureReal_nonneg)
      _ = _ := by
        rw [pow_two, lowMean, Finset.sum_mul_sum]
        exact Fintype.sum_prod_type _
  rw [hUnion]
  calc
    _ ≤ ∑ ij : V × V, μ.real (bad ij) := measureReal_iUnion_fintype_le bad
    _ = ∑ ij ∈ upper, μ.real (lateLowPair Z r ij.1 ij.2) := by
      simp [bad, upper, Finset.sum_filter, apply_ite]
    _ ≤ ∑ ij ∈ upper, (q / (1 - p)^2) * weight ij := by
      refine Finset.sum_le_sum fun ij hij => ?_
      have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
      have hPair := lateLowPair_prob_le Z hZ hInd r hp hEarly (hLate _ _ hne) hne
      simpa only [weight, a, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hPair
    _ = (q / (1 - p)^2) * (∑ ij ∈ upper, weight ij) := by rw [Finset.mul_sum]
    _ ≤ (q / (1 - p)^2) * ((lowMean Z μ r)^2 / 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hHalf))
        (by positivity)
    _ = _ := by rw [div_mul_div_comm, mul_comm ((1 - p)^2) 2]

end UnionBound

section FixedTypes

variable {V : Type*}

/-- The sample space for the two cuts. Diagonal coordinates are ignored by `cutGraph`. -/
abbrev ArrivalSample (V : Type*) := Sym2 V → Fin 3

/-- Evaluate a pair's status in the common sample. -/
def pairStatus (e : Sym2 V) (ω : ArrivalSample V) : Fin 3 := ω e

theorem measurable_pairStatus (e : Sym2 V) : Measurable (pairStatus e) :=
  measurable_pi_apply e

private noncomputable def cutStatusMass (a b : ℝ) (k : Fin 3) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal a else
    if k = 1 then ENNReal.ofReal (b - a) else ENNReal.ofReal (1 - b)

private noncomputable def cutStatusPMF (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (cutStatusMass a b) (by
    have hOne : a + (b - a) + (1 - b) = 1 := by ring
    norm_num [Fin.sum_univ_three, cutStatusMass]
    rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr hab),
      ← ENNReal.ofReal_add (add_nonneg ha (sub_nonneg.mpr hab)) (sub_nonneg.mpr hb), hOne,
      ENNReal.ofReal_one])

/-- A symmetric kernel evaluated at an arbitrary deterministic vertex type vector. -/
def fixedTypeWeights {X : Type*} (W : X → X → Set.Icc (0 : ℝ) 1)
    (hSym : ∀ x y, W x y = W y x) (types : V → X) : Sym2 V → Set.Icc (0 : ℝ) 1 :=
  Sym2.lift ⟨fun i j => W (types i) (types j), fun i j => hSym (types i) (types j)⟩

@[simp] theorem fixedTypeWeights_mk {X : Type*} (W : X → X → Set.Icc (0 : ℝ) 1)
    (hSym : ∀ x y, W x y = W y x) (types : V → X) (i j : V) :
    fixedTypeWeights W hSym types s(i, j) = W (types i) (types j) := rfl

variable [Fintype V]

private noncomputable def pairLaw (w : Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : Measure (Fin 3) :=
  (cutStatusPMF (p * w) (q * w) (mul_nonneg hp w.property.1)
    (mul_le_mul_of_nonneg_right hpq w.property.1)
    ((mul_le_mul_of_nonneg_left w.property.2 (hp.trans hpq)).trans (by simpa using hq))).toMeasure

private instance pairLaw_isProbabilityMeasure (w : Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    IsProbabilityMeasure (pairLaw w hp hpq hq) := by
  unfold pairLaw
  infer_instance

/-- The exact finite product of the two-cut pair laws at fixed types. -/
noncomputable def fixedTypeLaw (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : Measure (ArrivalSample V) :=
  Measure.pi (fun e => pairLaw (w e) hp hpq hq)

instance fixedTypeLaw_isProbabilityMeasure (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    IsProbabilityMeasure (fixedTypeLaw w hp hpq hq) := by
  unfold fixedTypeLaw
  infer_instance

theorem iIndepFun_pairStatus (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    iIndepFun pairStatus (fixedTypeLaw w hp hpq hq) := by
  exact iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

private theorem fixedTypeLaw_status_mass (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (i j : V) (k : Fin 3) :
    fixedTypeLaw w hp hpq hq (statusEvent pairStatus i j k) =
      cutStatusMass (p * w s(i, j)) (q * w s(i, j)) k := by
  have h := measurePreserving_eval (fun e => pairLaw (w e) hp hpq hq) s(i, j)
  change Measure.pi (fun e => pairLaw (w e) hp hpq hq) (Function.eval s(i, j) ⁻¹' {k}) = _
  rw [h.measure_preimage (measurableSet_singleton k).nullMeasurableSet]
  unfold pairLaw cutStatusPMF
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem fixedTypeLaw_early_prob (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (i j : V) :
    (fixedTypeLaw w hp hpq hq).real (statusEvent pairStatus i j 0) = p * w s(i, j) := by
  rw [Measure.real, fixedTypeLaw_status_mass]
  simp [cutStatusMass, ENNReal.toReal_ofReal, mul_nonneg hp (w s(i, j)).property.1]

theorem fixedTypeLaw_late_prob (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (i j : V) :
    (fixedTypeLaw w hp hpq hq).real (statusEvent pairStatus i j 1) = (q - p) * w s(i, j) := by
  rw [Measure.real, fixedTypeLaw_status_mass]
  have h : q * (w s(i, j) : ℝ) - p * (w s(i, j) : ℝ) = (q - p) * (w s(i, j) : ℝ) := by ring
  norm_num [cutStatusMass, h, ENNReal.toReal_ofReal, mul_nonneg (sub_nonneg.mpr hpq)
    (w s(i, j)).property.1]

theorem fixedTypeLaw_noNewLowEdges_failure_prob_le (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (hpq : p ≤ q) (hq : q ≤ 1) (r : ℕ) :
    let μ := fixedTypeLaw w hp hpq hq
    μ.real {ω | ¬ noNewLowEdges pairStatus r ω} ≤
      (q - p) * (lowMean pairStatus μ r)^2 / (2 * (1 - p)^2) := by
  exact noNewLowEdges_failure_prob_le pairStatus measurable_pairStatus
    (iIndepFun_pairStatus w hp hpq hq) r hp' (sub_nonneg.mpr hpq)
    (fun i j _ => (fixedTypeLaw_early_prob w hp hpq hq i j).le.trans (by
      simpa using mul_le_mul_of_nonneg_left (w s(i, j)).property.2 hp))
    (fun i j _ => (fixedTypeLaw_late_prob w hp hpq hq i j).le.trans (by
      simpa using mul_le_mul_of_nonneg_left (w s(i, j)).property.2 (sub_nonneg.mpr hpq)))

end FixedTypes

end D5.S3.Combinatorics.Graph.Graphon

end
