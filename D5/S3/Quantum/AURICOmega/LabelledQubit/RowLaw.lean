/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/RowLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The critical labelled row chain has an infinite path law and uniform occupation frequencies. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Data.Nat.Sqrt

/-! # Law of the acting rows

The path law is the pushforward of independent uniform four-valued innovations.
Centering each occupation indicator by its conditional mean gives an orthogonal
increment sum. Its second moment controls the averages at square times, and the
bounded increments extend convergence to every time.
-/

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

private abbrev Innovation := Fin 4
private abbrev Innovations := ℕ → Innovation

private def innovationLaw : Measure Innovation := (4 : ℝ≥0∞)⁻¹ • Measure.count

private instance : IsProbabilityMeasure innovationLaw := by
  constructor
  norm_num [innovationLaw, ← Finset.coe_univ, Measure.count_apply_finset]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def innovations : Measure Innovations := Measure.infinitePi fun _ ↦ innovationLaw

private instance : IsProbabilityMeasure innovations := by
  unfold innovations
  infer_instance

/-- The first outcome keeps the previous row. Each other outcome resets to its own row. -/
private def advance (previous : Row) : Innovation → Row := Fin.cases previous id

private def state (initial : Row) (ω : Innovations) : ℕ → Row
  | 0 => initial
  | n + 1 => advance (state initial ω n) (ω n)

private def actingRows (initial : Row) (ω : Innovations) (n : ℕ) : Row :=
  state initial ω (n + 1)

private theorem measurable_state (initial : Row) (n : ℕ) :
    Measurable (fun ω ↦ state initial ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.of_discrete (f := fun p : Row × Innovation ↦ advance p.1 p.2)).comp
      (ih.prodMk (measurable_pi_apply n))

private theorem measurable_actingRows (initial : Row) : Measurable (actingRows initial) :=
  Measurable.of_eval fun n ↦ measurable_state initial (n + 1)

/-- Law on acting rows. The prescribed initial row precedes coordinate zero. -/
def rowLaw (initial : Row) : Measure (ℕ → Row) :=
  innovations.map (actingRows initial)

instance (initial : Row) : IsProbabilityMeasure (rowLaw initial) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_actingRows initial).aemeasurable).2 inferInstance

private theorem state_congr {ω ω' : Innovations} (initial : Row) {n : ℕ}
    (h : ∀ k < n, ω k = ω' k) : state initial ω n = state initial ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private def innovationPrefix (n : ℕ) (ω : Innovations) (k : Fin n) : Innovation := ω k

private def pad {n : ℕ} (p : Fin n → Innovation) (k : ℕ) : Innovation :=
  if h : k < n then p ⟨k, h⟩ else 0

private theorem pad_prefix {n k : ℕ} (ω : Innovations) (hk : k < n) :
    pad (innovationPrefix n ω) k = ω k := by simp [pad, hk, innovationPrefix]

private theorem measurable_prefix (n : ℕ) : Measurable (innovationPrefix n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private theorem indep_prefix_fresh (n : ℕ) :
    IndepFun (innovationPrefix n) (fun ω : Innovations ↦ ω n) innovations := by
  have hi : iIndepFun (fun k (ω : Innovations) ↦ ω k) innovations := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
    simp [innovations, Measure.infinitePi_map_eval]
  have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  exact (hi.indepFun_finset _ _ hd (fun k ↦ measurable_pi_apply k)).comp
    (Measurable.of_eval fun (k : Fin n) ↦ measurable_pi_apply
      (⟨k, Finset.mem_range.mpr k.isLt⟩ : Finset.range n))
    (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))

private theorem integral_innovation (f : Innovation → ℝ) :
    ∫ u, f u ∂innovationLaw = (∑ u, f u) / 4 := by
  rw [innovationLaw, integral_smul_measure, integral_count]
  simp [ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

private theorem integral_fresh (n : ℕ) (f : (Fin n → Innovation) → Innovation → ℝ) :
    ∫ ω, f (innovationPrefix n ω) (ω n) ∂innovations =
      ∫ ω, (∑ u, f (innovationPrefix n ω) u) / 4 ∂innovations := by
  have hp := measurable_prefix n
  have hn : Measurable (fun ω : Innovations ↦ ω n) := measurable_pi_apply n
  let g : (Fin n → Innovation) × Innovation → ℝ := fun p ↦ f p.1 p.2
  calc
    _ = ∫ p, g p ∂innovations.map (fun ω ↦ (innovationPrefix n ω, ω n)) :=
      (integral_map (hp.prodMk hn).aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂(innovations.map (innovationPrefix n)).prod innovationLaw := by
      rw [(indep_prefix_fresh n).map_prod_eq_prod_map_map hp.aemeasurable hn.aemeasurable]
      unfold innovations
      rw [Measure.infinitePi_map_eval]
    _ = _ := by
      rw [integral_prod g Integrable.of_finite]
      simp only [g, integral_innovation]
      exact integral_map hp.aemeasurable Measurable.of_discrete.aestronglyMeasurable

/-- The row immediately preceding coordinate `n`. -/
def rowBefore (initial : Row) (rows : ℕ → Row) : ℕ → Row
  | 0 => initial
  | n + 1 => rows n

private theorem rowBefore_actingRows (initial : Row) (ω : Innovations) (n : ℕ) :
    rowBefore initial (actingRows initial ω) n = state initial ω n := by
  cases n <;> rfl

private def hit (target row : Row) : ℝ := if row = target then 1 else 0

private theorem weight_eq (previous target : Row) :
    rowWeight previous target = (hit target previous + 1) / 4 := by
  by_cases h : previous = target <;> norm_num [rowWeight, hit, h]

private theorem mean_advance (previous target : Row) :
    (∑ u, hit target (advance previous u)) / 4 = rowWeight previous target := by
  rw [Fin.sum_univ_succ]
  simp only [advance, Fin.cases_zero, Fin.cases_succ, id_eq]
  have hs : ∑ i : Row, hit target i = 1 := by simp [hit]
  rw [hs, weight_eq]

private theorem measurable_rowBefore (initial : Row) (n : ℕ) :
    Measurable (fun rows ↦ rowBefore initial rows n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

/-- The conditional row weights, tested against any function of the first `n` acting rows. -/
theorem rowLaw_next (initial target : Row) (n : ℕ) (g : (Fin n → Row) → ℝ) :
    ∫ rows, g (fun k : Fin n ↦ rows k) * (if rows n = target then 1 else 0) ∂rowLaw initial =
      ∫ rows, g (fun k : Fin n ↦ rows k) * rowWeight (rowBefore initial rows n) target
        ∂rowLaw initial := by
  have hg : Measurable (fun rows : ℕ → Row ↦ g (fun k : Fin n ↦ rows k)) :=
    Measurable.of_discrete.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hl : Measurable (fun rows : ℕ → Row ↦ hit target (rows n)) :=
    (Measurable.of_discrete (f := hit target)).comp (measurable_pi_apply n)
  have hr : Measurable (fun rows ↦ rowWeight (rowBefore initial rows n) target) :=
    (Measurable.of_discrete (f := fun r ↦ rowWeight r target)).comp
      (measurable_rowBefore initial n)
  have hleft : Measurable (fun rows : ℕ → Row ↦ g (fun k : Fin n ↦ rows k) * hit target (rows n)) :=
    hg.mul hl
  have hright : Measurable (fun rows ↦ g (fun k : Fin n ↦ rows k) *
      rowWeight (rowBefore initial rows n) target) := hg.mul hr
  change (∫ rows, g (fun k : Fin n ↦ rows k) * hit target (rows n) ∂rowLaw initial) = _
  rw [rowLaw, integral_map (measurable_actingRows initial).aemeasurable
    hleft.aestronglyMeasurable,
    integral_map (measurable_actingRows initial).aemeasurable hright.aestronglyMeasurable]
  simp only [rowBefore_actingRows, actingRows, state]
  let f := fun (p : Fin n → Innovation) u ↦
    g (fun k : Fin n ↦ actingRows initial (pad p) k) *
      hit target (advance (state initial (pad p) n) u)
  have hp (ω : Innovations) (m : ℕ) (hm : m ≤ n) :
      state initial (pad (innovationPrefix n ω)) m = state initial ω m :=
    state_congr initial fun k hk ↦ pad_prefix ω (hk.trans_le hm)
  calc
    _ = ∫ ω, f (innovationPrefix n ω) (ω n) ∂innovations := by
      congr 1
      funext ω
      simp only [f, hp ω n le_rfl]
      congr 2
      funext k
      exact (hp ω _ (Nat.succ_le_of_lt k.isLt)).symm
    _ = _ := by
      rw [integral_fresh]
      congr 1
      funext ω
      simp only [f, ← Finset.mul_sum, mul_div_assoc, mean_advance, hp ω n le_rfl]
      congr 2
      funext k
      exact hp ω _ (Nat.succ_le_of_lt k.isLt)

private def cylinder (word : ℕ → Row) (n : ℕ) : Set (ℕ → Row) :=
  {rows | ∀ k : Fin n, rows k = word k}

private theorem measurableSet_cylinder (word : ℕ → Row) (n : ℕ) :
    MeasurableSet (cylinder word n) := by
  have h (k : Fin n) : MeasurableSet {rows : ℕ → Row | rows k = word k} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  simpa only [cylinder, Set.ofPred_forall] using MeasurableSet.iInter h

/-- An acting prefix has probability equal to the product of its homogeneous transition weights. -/
theorem rowLaw_prefix (initial : Row) (word : ℕ → Row) (n : ℕ) :
    (rowLaw initial).real {rows | ∀ k : Fin n, rows k = word k} =
      ∏ k ∈ Finset.range n, rowWeight (rowBefore initial word k) (word k) := by
  change (rowLaw initial).real (cylinder word n) = _
  induction n with
  | zero =>
    have h : cylinder word 0 = Set.univ := by ext; simp [cylinder]
    simp [h, measureReal_def]
  | succ n ih =>
    classical
    let g : (Fin n → Row) → ℝ := fun p ↦ if ∀ k, p k = word k then 1 else 0
    have hs : ∀ rows, g (fun k : Fin n ↦ rows k) * hit (word n) (rows n) =
        (cylinder word (n + 1)).indicator (1 : (ℕ → Row) → ℝ) rows := by
      intro rows
      have he : rows ∈ cylinder word (n + 1) ↔ rows ∈ cylinder word n ∧ rows n = word n := by
        constructor
        · intro h
          exact ⟨fun k ↦ h k.castSucc, h (Fin.last n)⟩
        · rintro ⟨h, hn⟩ k
          exact Fin.lastCases hn (fun j ↦ h j) k
      by_cases hp : rows ∈ cylinder word n
      · have hp' : ∀ k : Fin n, rows k = word k := hp
        by_cases hn : rows n = word n
        · simp [g, hp', hit, hn, Set.indicator_of_mem (he.mpr ⟨hp, hn⟩)]
        · simp [g, hit, hn, Set.indicator_of_notMem (fun h ↦ hn (he.mp h).2)]
      · have hp' : ¬ ∀ k : Fin n, rows k = word k := hp
        simp [g, hp', Set.indicator_of_notMem (fun h ↦ hp (he.mp h).1)]
    have ht : ∀ rows,
        g (fun k : Fin n ↦ rows k) * rowWeight (rowBefore initial rows n) (word n) =
          rowWeight (rowBefore initial word n) (word n) *
            (cylinder word n).indicator (1 : (ℕ → Row) → ℝ) rows := by
      intro rows
      by_cases h : rows ∈ cylinder word n
      · have he : rowBefore initial rows n = rowBefore initial word n := by
          cases n with
          | zero => rfl
          | succ k => exact h (Fin.last k)
        have hp : ∀ k : Fin n, rows k = word k := h
        simp [g, hp, he, Set.indicator_of_mem h]
      · have hp : ¬ ∀ k : Fin n, rows k = word k := h
        simp [g, hp, Set.indicator_of_notMem h]
    calc
      _ = ∫ rows, g (fun k : Fin n ↦ rows k) * hit (word n) (rows n) ∂rowLaw initial := by
        simp only [hs, integral_indicator_one (measurableSet_cylinder word (n + 1))]
      _ = ∫ rows, g (fun k : Fin n ↦ rows k) *
          rowWeight (rowBefore initial rows n) (word n) ∂rowLaw initial :=
        rowLaw_next initial (word n) n g
      _ = _ := by
        rw [show (fun rows ↦ g (fun k : Fin n ↦ rows k) *
              rowWeight (rowBefore initial rows n) (word n)) = _ from funext ht,
          integral_const_mul, integral_indicator_one (measurableSet_cylinder word n), ih,
          Finset.prod_range_succ, mul_comm]

/-- The count of occurrences of a row among the first `n` acting rows, divided by `n`. -/
def rowFrequency (rows : ℕ → Row) (target : Row) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun k ↦ rows k = target)).card : ℝ) / n

/-- Empirical frequency written as the average of the occupation indicators. -/
theorem rowFrequency_eq_sum (rows : ℕ → Row) (target : Row) (n : ℕ) :
    rowFrequency rows target n =
      (∑ k ∈ Finset.range n, if rows k = target then 1 else 0) / n := by
  simp [rowFrequency, Finset.sum_boole]

/-- Each increment is the row indicator minus its conditional mean. -/
private def increment (initial target : Row) (rows : ℕ → Row) (k : ℕ) : ℝ :=
  hit target (rows k) - rowWeight (rowBefore initial rows k) target

private def centeredSum (initial target : Row) (rows : ℕ → Row) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, increment initial target rows k

private theorem abs_increment_le (initial target : Row) (rows : ℕ → Row) (k : ℕ) :
    |increment initial target rows k| ≤ 1 := by
  unfold increment hit rowWeight
  split <;> split <;> norm_num

private theorem rowBefore_congr (initial : Row) {rows rows' : ℕ → Row} {n : ℕ}
    (h : ∀ k < n, rows k = rows' k) :
    rowBefore initial rows n = rowBefore initial rows' n := by
  cases n with
  | zero => rfl
  | succ n => exact h n n.lt_succ_self

private theorem centeredSum_congr (initial target : Row) {rows rows' : ℕ → Row} {n : ℕ}
    (h : ∀ k < n, rows k = rows' k) :
    centeredSum initial target rows n = centeredSum initial target rows' n := by
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [increment, increment, h k hkn, rowBefore_congr initial (fun j hj ↦ h j (hj.trans hkn))]

private def rowPrefix (n : ℕ) (rows : ℕ → Row) (k : Fin n) : Row := rows k

private def extendRows {n : ℕ} (p : Fin n → Row) (k : ℕ) : Row :=
  if h : k < n then p ⟨k, h⟩ else 0

private lemma extendRows_prefix {n k : ℕ} (rows : ℕ → Row) (hk : k < n) :
    extendRows (rowPrefix n rows) k = rows k := by simp [extendRows, rowPrefix, hk]

private lemma measurable_rowPrefix (n : ℕ) : Measurable (rowPrefix n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private theorem integrable_finite_observation (initial : Row) {n : ℕ} {f : (ℕ → Row) → ℝ}
    (h : ∀ rows rows', (∀ k < n, rows k = rows' k) → f rows = f rows') :
    Integrable f (rowLaw initial) := by
  have he : f = (fun p ↦ f (extendRows p)) ∘ rowPrefix n :=
    funext fun rows ↦ h _ _ (fun _ hk ↦ (extendRows_prefix rows hk).symm)
  rw [he]
  exact Integrable.of_finite.comp_measurable (measurable_rowPrefix n)

private theorem integral_centered_cross (initial target : Row) (n : ℕ) :
    ∫ rows, centeredSum initial target rows n * increment initial target rows n
        ∂rowLaw initial = 0 := by
  let g : (Fin n → Row) → ℝ := fun p ↦ centeredSum initial target (extendRows p) n
  have hg (rows : ℕ → Row) : g (rowPrefix n rows) = centeredSum initial target rows n :=
    centeredSum_congr initial target (fun _ hk ↦ extendRows_prefix rows hk)
  have ht := rowLaw_next initial target n g
  change (∫ rows, g (rowPrefix n rows) * hit target (rows n) ∂rowLaw initial) =
    (∫ rows, g (rowPrefix n rows) * rowWeight (rowBefore initial rows n) target
      ∂rowLaw initial) at ht
  simp only [hg] at ht
  simp only [increment, mul_sub]
  rw [integral_sub, ht, sub_self]
  · apply integrable_finite_observation initial (n := n + 1)
    intro rows rows' h
    rw [centeredSum_congr initial target (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      h n n.lt_succ_self]
  · apply integrable_finite_observation initial (n := n)
    intro rows rows' h
    rw [centeredSum_congr initial target h, rowBefore_congr initial h]

private theorem integral_centered_sq_le (initial target : Row) (n : ℕ) :
    ∫ rows, centeredSum initial target rows n ^ 2 ∂rowLaw initial ≤ n := by
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
    have hinc {rows rows' : ℕ → Row} (h : ∀ k < n + 1, rows k = rows' k) :
        increment initial target rows n = increment initial target rows' n := by
      rw [increment, increment, h n n.lt_succ_self,
        rowBefore_congr initial (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))]
    have hsum {rows rows' : ℕ → Row} (h : ∀ k < n + 1, rows k = rows' k) :
        centeredSum initial target rows n = centeredSum initial target rows' n :=
      centeredSum_congr initial target fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hsq : Integrable (fun rows ↦ centeredSum initial target rows n ^ 2) (rowLaw initial) :=
      integrable_finite_observation initial (n := n) fun _ _ h ↦
        congrArg (· ^ 2) (centeredSum_congr initial target h)
    have hcross : Integrable (fun rows ↦ centeredSum initial target rows n *
        increment initial target rows n) (rowLaw initial) :=
      integrable_finite_observation initial (n := n + 1) fun _ _ h ↦ by rw [hsum h, hinc h]
    have hdi : Integrable (fun rows ↦ increment initial target rows n ^ 2) (rowLaw initial) :=
      integrable_finite_observation initial (n := n + 1) fun _ _ h ↦ by rw [hinc h]
    have hdi_le : ∫ rows, increment initial target rows n ^ 2 ∂rowLaw initial ≤ 1 := by
      calc
        _ ≤ ∫ _rows, (1 : ℝ) ∂rowLaw initial :=
          integral_mono hdi (integrable_const _) fun rows ↦
            (sq_le_one_iff_abs_le_one _).mpr (abs_increment_le initial target rows n)
        _ = 1 := by simp
    have he (rows : ℕ → Row) :
        centeredSum initial target rows (n + 1) ^ 2 =
          centeredSum initial target rows n ^ 2 +
            2 * (centeredSum initial target rows n * increment initial target rows n) +
            increment initial target rows n ^ 2 := by
      simp only [centeredSum, Finset.sum_range_succ]
      ring
    simp only [he]
    have hdouble : Integrable (fun rows ↦ 2 * (centeredSum initial target rows n *
        increment initial target rows n)) (rowLaw initial) := hcross.const_mul 2
    rw [integral_add (by exact hsq.add hdouble) hdi, integral_add hsq hdouble,
      integral_const_mul, integral_centered_cross, mul_zero, add_zero, Nat.cast_succ]
    exact add_le_add ih hdi_le

private theorem centered_tail_bound (initial target : Row) (n : ℕ) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    rowLaw initial {rows | ε ≤ |centeredSum initial target rows n / n|} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 / n) := by
  let μ := rowLaw initial
  let f := fun rows ↦ centeredSum initial target rows n ^ 2
  have hf : Integrable f μ :=
    integrable_finite_observation initial (n := n) fun _ _ h ↦
      congrArg (· ^ 2) (centeredSum_congr initial target h)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {rows | ε ≤ |centeredSum initial target rows n / (n : ℝ)|} ⊆
      {rows | (ε * n) ^ 2 ≤ f rows} := by
    intro rows h
    change ε ≤ |centeredSum initial target rows n / (n : ℝ)| at h
    rw [abs_div, abs_of_pos hn', le_div_iff₀ hn'] at h
    change (ε * n) ^ 2 ≤ centeredSum initial target rows n ^ 2
    exact sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos hε hn')])
  have hMarkov : (ε * n) ^ 2 * μ.real {rows | (ε * n) ^ 2 ≤ f rows} ≤ n :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hf _).trans
      (integral_centered_sq_le initial target n)
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  change μ.real {rows | (ε * n) ^ 2 ≤ f rows} ≤ _
  calc
    _ ≤ n / (ε * n) ^ 2 := by
      exact (le_div_iff₀ (sq_pos_of_pos (mul_pos hε hn'))).2 (by simpa [mul_comm] using hMarkov)
    _ = _ := by field_simp

/-- The second-moment bound is summable along the positive squares. -/
private theorem ae_square_average (initial target : Row) :
    ∀ᵐ rows ∂rowLaw initial, Tendsto
      (fun m : ℕ ↦ centeredSum initial target rows ((m + 1) ^ 2) / ((m + 1) ^ 2 : ℕ))
      atTop (𝓝 0) := by
  have h (j : ℕ) : ∀ᵐ rows ∂rowLaw initial, ∀ᶠ m : ℕ in atTop,
      |centeredSum initial target rows ((m + 1) ^ 2) / ((m + 1) ^ 2 : ℕ)| <
        1 / (j + 1 : ℝ) := by
    let ε : ℝ := 1 / (j + 1 : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hs : Summable (fun m : ℕ ↦ ε⁻¹ ^ 2 / (m : ℝ) ^ 2) := by
      simp only [div_eq_mul_inv]
      exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
    have hsum : (∑' m : ℕ, ENNReal.ofReal (ε⁻¹ ^ 2 / (↑((m + 1) ^ 2 : ℕ) : ℝ))) ≠ ⊤ := by
      simp only [Nat.cast_pow, Nat.cast_succ]
      simpa only [Nat.cast_succ] using ((summable_nat_add_iff 1).2 hs).tsum_ofReal_ne_top
    have ht := ae_eventually_notMem (μ := rowLaw initial) (s := fun m : ℕ ↦
      {rows | ε ≤ |centeredSum initial target rows ((m + 1) ^ 2) / ((m + 1) ^ 2 : ℕ)|})
      (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun m ↦
        centered_tail_bound initial target _ (by positivity) hε))
    filter_upwards [ht] with rows hrows using hrows.mono (fun m hm ↦ lt_of_not_ge hm)
  filter_upwards [ae_all_iff.mpr h] with rows hrows
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact eventually_atTop.mp ((hrows j).mono fun m hm ↦ by
    simpa only [Real.dist_eq, sub_zero] using hm.trans hj)

private theorem centered_diff_le (initial target : Row) (rows : ℕ → Row) {m n : ℕ}
    (hmn : m ≤ n) :
    |centeredSum initial target rows n - centeredSum initial target rows m| ≤
      (n : ℝ) - m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have he : centeredSum initial target rows (n + 1) =
        centeredSum initial target rows n + increment initial target rows n :=
      Finset.sum_range_succ _ _
    rw [he, add_sub_right_comm, Nat.cast_succ]
    linarith [abs_add_le (centeredSum initial target rows n -
      centeredSum initial target rows m) (increment initial target rows n),
      abs_increment_le initial target rows n]

/-- The bounded increments control the gap between two consecutive square times. -/
private theorem centered_average_of_squares (initial target : Row) (rows : ℕ → Row)
    (h : Tendsto
      (fun m : ℕ ↦ centeredSum initial target rows ((m + 1) ^ 2) / ((m + 1) ^ 2 : ℕ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ centeredSum initial target rows n / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  refine ⟨(max (N + 1) K) ^ 2, fun n hn ↦ ?_⟩
  let k := n.sqrt
  have hk : max (N + 1) K ≤ k := Nat.le_sqrt'.2 hn
  have hkN : N + 1 ≤ k := (le_max_left _ _).trans hk
  have hkpos : 0 < k := by omega
  have hkc : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hkn : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hnnext : n < (k + 1) ^ 2 := Nat.sqrt_lt'.1 (by exact Nat.lt_succ_self k)
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (pow_pos hkpos 2).trans_le hkn
  have hkn' : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hkn
  have hnnext' : (n : ℝ) < ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hnnext
  have hKk : 6 / ε < (k : ℝ) :=
    hK.trans_le (by exact_mod_cast (le_max_right (N + 1) K).trans hk)
  have hsmall : (3 : ℝ) < (ε / 2) * k := by
    have hh := (div_lt_iff₀ hε).1 hKk
    linarith
  have hsq := hN (k - 1) (by omega)
  have heq : k - 1 + 1 = k := by omega
  rw [heq, Real.dist_eq, sub_zero, abs_div, Nat.cast_pow, abs_of_pos (sq_pos_of_pos hkc),
    div_lt_iff₀ (sq_pos_of_pos hkc)] at hsq
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hdiff := centered_diff_le initial target rows hkn
  have hgap : (n : ℝ) - (k : ℝ) ^ 2 < (ε / 2) * n := by
    have hmul := mul_lt_mul_of_pos_right hsmall hkc
    have heps := mul_le_mul_of_nonneg_left hkn' (by positivity : 0 ≤ ε / 2)
    nlinarith
  have habs := abs_add_le (centeredSum initial target rows n -
    centeredSum initial target rows (k ^ 2)) (centeredSum initial target rows (k ^ 2))
  rw [sub_add_cancel] at habs
  push_cast at hdiff
  have hεn := mul_le_mul_of_nonneg_left hkn' (by positivity : 0 ≤ ε / 2)
  linarith

private theorem centeredSum_eq (initial target : Row) (rows : ℕ → Row) (n : ℕ) :
    4 * centeredSum initial target rows n =
      3 * (∑ k ∈ Finset.range n, hit target (rows k)) - n +
        hit target (rowBefore initial rows n) - hit target initial := by
  induction n with
  | zero => simp [centeredSum, rowBefore]
  | succ n ih =>
    have he : centeredSum initial target rows (n + 1) =
        centeredSum initial target rows n + increment initial target rows n :=
      Finset.sum_range_succ _ _
    rw [he, Finset.sum_range_succ, increment, weight_eq, rowBefore, Nat.cast_succ]
    linarith

private theorem tendsto_frequency_of_centered (initial target : Row) (rows : ℕ → Row)
    (h : Tendsto (fun n : ℕ ↦ centeredSum initial target rows n / n) atTop (𝓝 0)) :
    Tendsto (rowFrequency rows target) atTop (𝓝 (1 / 3)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) * |centeredSum initial target rows n / n|)
      atTop (𝓝 0) := by simpa using h.abs.const_mul (4 / 3 : ℝ)
  have h₂ : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  apply squeeze_zero' (g := fun n : ℕ ↦
    (4 / 3 : ℝ) * |centeredSum initial target rows n / n| + (1 / 3 : ℝ) / n)
    (Eventually.of_forall fun _ ↦ dist_nonneg) _ (by simpa using h₁.add h₂)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : rowFrequency rows target n - 1 / 3 =
      (4 / 3 : ℝ) * (centeredSum initial target rows n / n) +
        (hit target initial - hit target (rowBefore initial rows n)) / (3 * n) := by
    have hs : rowFrequency rows target n =
        (∑ k ∈ Finset.range n, hit target (rows k)) / n :=
      rowFrequency_eq_sum rows target n
    rw [hs]
    field_simp
    linarith [centeredSum_eq initial target rows n]
  have hb : |hit target initial - hit target (rowBefore initial rows n)| ≤ 1 := by
    unfold hit
    split <;> split <;> norm_num
  rw [Real.dist_eq, he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  apply add_le_add_right
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * n), div_div]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-- Almost surely the frequency of each of the three acting rows tends to `1 / 3`. -/
theorem rowLaw_ae_frequency (initial : Row) :
    ∀ᵐ rows ∂rowLaw initial, ∀ target : Row,
      Tendsto (rowFrequency rows target) atTop (𝓝 (1 / 3)) := by
  rw [ae_all_iff]
  intro target
  exact (ae_square_average initial target).mono fun rows h ↦
    tendsto_frequency_of_centered initial target rows
      (centered_average_of_squares initial target rows h)

end

end D5.S3.Quantum.AURICOmega.LabelledQubit
