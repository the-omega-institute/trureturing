/- GID: D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic, mathlib/module/Mathlib.Data.Fintype.EquivFin, mathlib/module/Mathlib.Probability.Distributions.Bernoulli, mathlib/module/Mathlib.Probability.Independence.InfinitePi, mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Independent Bernoulli cycle patrols have finite first-cover expectation with sharp infimum n+2 and no admissible minimizer. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import OmegaBuild.Commands

compile_only_with_mathlib

namespace D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum


private def position (n : ℕ) (steps : ℕ → Bool) : ℕ → ZMod (n + 3)
  | 0 => 0
  | t + 1 => if steps t then position n steps t + 1 else position n steps t - 1

private def Covers (n : ℕ) (steps : ℕ → Bool) (t : ℕ) : Prop :=
  ∀ v, ∃ j ≤ t, position n steps j = v

private theorem cast_steps (n : ℕ) (steps : ℕ → Bool) (start span : ℕ)
    (h : ∀ j < span, steps (start + j) = true) :
    position n steps (start + span) = position n steps start + (span : ZMod (n + 3)) := by
  induction span with
  | zero => simp
  | succ span ih =>
    have hprefix : ∀ j < span, steps (start + j) = true :=
      fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [Nat.add_succ start span, position, ite_eq_left (h span (Nat.lt_succ_self span)), ih hprefix,
      Nat.cast_succ, add_assoc]

private theorem clockwise_block_covers (n : ℕ) (steps : ℕ → Bool) (start : ℕ)
    (h : ∀ j < n + 2, steps (start + j) = true) :
    Covers n steps (start + (n + 2)) := by
  intro v
  let d := v - position n steps start
  have hd : d.val ≤ n + 2 := Nat.le_of_lt_succ (ZMod.val_lt d)
  refine ⟨start + d.val, Nat.add_le_add_left hd start, ?_⟩
  rw [cast_steps n steps start d.val (fun j hj => h j (hj.trans_le hd)),
    ZMod.natCast_zmod_val]
  dsimp only [d]
  rw [add_comm (position n steps start), sub_add_cancel]

private theorem surj_of_covers {n : ℕ} {steps : ℕ → Bool} {t : ℕ} (h : Covers n steps t) :
    Function.Surjective (fun j : Fin (t + 1) => position n steps j) := by
  intro v
  obtain ⟨j, hj, eq⟩ := h v
  exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, eq⟩

private theorem cover_lower_bound {n : ℕ} {steps : ℕ → Bool} {t : ℕ} (h : Covers n steps t) :
    n + 2 ≤ t := by
  have hcount := Fintype.card_le_of_surjective _ (surj_of_covers h)
  simp only [ZMod.card, Fintype.card_fin] at hcount
  omega

private theorem reversal_improves_lower_bound {n : ℕ} {steps : ℕ → Bool} {t : ℕ}
    (h : Covers n steps t) (hreverse : steps 0 ≠ steps 1) : n + 3 ≤ t := by
  have hlo := cover_lower_bound h
  by_contra! ht
  have ht' : t = n + 2 := by omega
  subst t
  have hinj : Function.Injective (fun j : Fin (n + 2 + 1) => position n steps j) :=
    ((Fintype.bijective_iff_surjective_and_card _).2
      ⟨surj_of_covers h, by simp only [ZMod.card, Fintype.card_fin, Nat.add_assoc]⟩).1
  have hrepeat : position n steps 2 = position n steps 0 := by
    cases h0 : steps 0 <;> cases h1 : steps 1 <;> simp_all [position]
  have hbad : (⟨2, by omega⟩ : Fin (n + 2 + 1)) = 0 := hinj hrepeat
  have other := congrArg Fin.val hbad
  simp at other


noncomputable section


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

abbrev Path := ℕ → Bool
abbrev Schedule := ℕ → unitInterval

def law (p : Schedule) : Measure Path :=
  Measure.infinitePi (fun t => bernoulliMeasure true false (p t))

instance (p : Schedule) : IsProbabilityMeasure (law p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun t => bernoulliMeasure true false (p t))))

private def block (m k : ℕ) : Finset ℕ := Finset.Ico (k * m) ((k + 1) * m)

private def success (m k : ℕ) : Set Path :=
  (↑(block m k) : Set ℕ).pi (fun _ => {true})

private def failures (m k : ℕ) : Set Path :=
  {ω | ∀ j < k, ω ∉ success m j}

private theorem success_measurable (m k : ℕ) : MeasurableSet (success m k) :=
  MeasurableSet.pi (block m k).countable_toSet fun _ _ => measurableSet_singleton true

private theorem probability_success (p : Schedule) (m k : ℕ) :
    law p (success m k) = ∏ i ∈ block m k, (unitInterval.toNNReal (p i) : ℝ≥0∞) := by
  rw [law, success, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
  apply Finset.prod_congr rfl
  intro i hi
  exact bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp)

private theorem success_congr {m k : ℕ} {x y : Path} (h : Set.EqOn x y (block m k)) :
    x ∈ success m k ↔ y ∈ success m k := by
  constructor <;> intro hs i hi
  · rw [← h hi]
    exact hs i hi
  · rw [h hi]
    exact hs i hi

private theorem failures_succ (m k : ℕ) :
    failures m (k + 1) = failures m k ∩ (success m k)ᶜ := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
  · rintro ⟨h, hk⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h j hj'
    · exact hk

private theorem preimage_image_restrict {s : Finset ℕ} {E : Set Path}
    (h : ∀ ⦃x y : Path⦄, Set.EqOn x y s → (x ∈ E ↔ y ∈ E)) :
    s.restrict ⁻¹' (s.restrict '' E) = E := by
  ext y
  constructor
  · rintro ⟨x, hx, heq⟩
    exact (h (fun i hi => congrFun heq ⟨i, hi⟩)).mp hx
  · intro hy
    exact ⟨y, hy, rfl⟩

private theorem failure_measure_succ (p : Schedule) (m k : ℕ) :
    law p (failures m (k + 1)) =
      law p (failures m k) * law p ((success m k)ᶜ) := by
  classical
  let S := Finset.range (k * m)
  let T := block m k
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Nat.not_lt_of_ge (Finset.mem_Ico.mp hj).1 (Finset.mem_range.mp hi)
  have hcoord : iIndepFun (fun (i : ℕ) (w : Path) => w i) (law p) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hindep : IndepFun (S.restrict : Path → _) (T.restrict : Path → _) (law p) :=
    hcoord.indepFun_finset S T hd (fun i => measurable_pi_apply i)
  have hF : S.restrict ⁻¹' (S.restrict '' failures m k) = failures m k := by
    apply preimage_image_restrict
    intro x y hxy
    have hiff (j : ℕ) (hj : j < k) : x ∈ success m j ↔ y ∈ success m j := by
      apply success_congr
      intro i hi
      exact hxy (Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le
        (Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj))))
    show (∀ j < k, x ∉ success m j) ↔ ∀ j < k, y ∉ success m j
    constructor
    · intro hx j hj h
      exact hx j hj ((hiff j hj).mpr h)
    · intro hy j hj h
      exact hy j hj ((hiff j hj).mp h)
  have hG : T.restrict ⁻¹' (T.restrict '' (success m k)ᶜ) = (success m k)ᶜ := by
    apply preimage_image_restrict
    intro x y h
    exact not_congr (success_congr h)
  rw [failures_succ, ← hF, ← hG]
  exact hindep.measure_inter_preimage_eq_mul (S.restrict '' failures m k)
    (T.restrict '' (success m k)ᶜ)
    (S.restrict '' failures m k).to_countable.measurableSet
    (T.restrict '' (success m k)ᶜ).to_countable.measurableSet



open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology unitInterval

def coverTime (n : ℕ) (ω : Path) : ℝ≥0∞ :=
  letI := Classical.dec
  ⨅ t : ℕ, if Covers n ω t then (t : ℝ≥0∞) else ⊤

def expected (n : ℕ) (p : Schedule) : ℝ≥0∞ :=
  ∫⁻ ω, coverTime n ω ∂law p

def Admissible (p : Schedule) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ (p t : ℝ) ∧ (p t : ℝ) ≤ 1 - c

private theorem coverTime_le_of_covers {n : ℕ} {ω : Path} {t : ℕ} (h : Covers n ω t) :
    coverTime n ω ≤ t := by
  classical
  simpa [coverTime, h] using
    (iInf_le (fun i : ℕ => if Covers n ω i then (i : ℝ≥0∞) else ⊤) t)

private theorem le_coverTime {n : ℕ} {ω : Path} {a : ℝ≥0∞}
    (h : ∀ t, Covers n ω t → a ≤ t) : a ≤ coverTime n ω := by
  classical
  apply le_iInf
  intro t
  split_ifs with ht
  · exact h t ht
  · exact le_top

private theorem coverTime_exact {n : ℕ} {ω : Path} {t : ℕ} :
    coverTime n ω ≤ t ↔ Covers n ω t := by
  constructor
  · intro h
    by_contra hno
    have hl : (↑(t+1) : ℝ≥0∞) ≤ coverTime n ω := by
      apply le_coverTime
      intro u hu
      have htu : t < u := by
        by_contra! hc
        exact hno (fun v => let ⟨j, hj, hv⟩ := hu v; ⟨j, hj.trans hc, hv⟩)
      exact_mod_cast htu
    have hbad := hl.trans h
    exact (Nat.not_succ_le_self t) (by exact_mod_cast hbad)
  · exact coverTime_le_of_covers

private theorem position_congr {n t : ℕ} {ω ψ : Path}
    (h : ∀ k < t, ω k = ψ k) : position n ω t = position n ψ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [position, h t (Nat.lt_succ_self t),
      ih (fun k hk => h k (hk.trans (Nat.lt_succ_self t)))]

private theorem covers_measurable (n t : ℕ) :
    MeasurableSet {ω : Path | Covers n ω t} := by
  let S := Finset.range t
  let event : Set Path := {ω | Covers n ω t}
  have h : S.restrict ⁻¹' (S.restrict '' event) = event := by
    apply preimage_image_restrict
    intro x y hxy
    have hpos (i : ℕ) (hi : i ≤ t) : position n x i = position n y i :=
      position_congr (fun k hk => hxy (Finset.mem_range.mpr (hk.trans_le hi)))
    constructor
    · intro hx v
      obtain ⟨i, hi, he⟩ := hx v
      exact ⟨i, hi, (hpos i hi).symm.trans he⟩
    · intro hy v
      obtain ⟨i, hi, he⟩ := hy v
      exact ⟨i, hi, (hpos i hi).trans he⟩
  rw [show {ω : Path | Covers n ω t} = event from rfl, ← h]
  exact (S.restrict '' event).to_countable.measurableSet.preimage S.measurable_restrict

private theorem coverTime_measurable (n : ℕ) : Measurable (coverTime n) := by
  classical
  refine .iInf (fun t => ?_)
  exact measurable_const.piecewise (covers_measurable n t) measurable_const

private theorem failures_measurable (m k : ℕ) : MeasurableSet (failures m k) := by
  induction k with
  | zero =>
    have : failures m 0 = univ := by ext ω; simp [failures]
    rw [this]
    exact MeasurableSet.univ
  | succ k ih =>
    rw [failures_succ]
    exact ih.inter (success_measurable m k).compl

private theorem measure_failures_le (p : Schedule) (m k : ℕ) (r : ℝ≥0∞)
    (h : ∀ j, r ≤ law p (success m j)) :
    law p (failures m k) ≤ (1 - r) ^ k := by
  induction k with
  | zero => simp [failures]
  | succ k ih =>
    rw [failure_measure_succ,
      measure_compl (success_measurable m k) (measure_ne_top _ _), measure_univ, pow_succ]
    exact mul_le_mul' ih (tsub_le_tsub_left (h k) 1)

private theorem block_prob_lower (p : Schedule) (m k : ℕ) (a : ℝ≥0∞)
    (h : ∀ i, a ≤ (unitInterval.toNNReal (p i) : ℝ≥0∞)) :
    a ^ m ≤ law p (success m k) := by
  have hc : (block m k).card = m := by
    rw [block, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [probability_success]
  calc
    a ^ m = ∏ _ ∈ block m k, a := by rw [Finset.prod_const, hc]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => h i)

private theorem cover_le_block (n k : ℕ) (ω : Path) (h : ω ∈ success (n+2) k) :
    coverTime n ω ≤ ((k+1)*(n+2) : ℕ) := by
  apply coverTime_le_of_covers
  rw [Nat.add_mul, one_mul]
  apply clockwise_block_covers
  intro j hj
  apply h
  simp only [block, Finset.mem_coe, Finset.mem_Ico, Nat.add_mul, one_mul]
  omega

private theorem failure_sum_lower (m k : ℕ) (ω : Path) (h : ∀ j < k, ω ∈ failures m j) :
    (k : ℝ≥0∞) ≤ ∑' j : ℕ, (failures m j).indicator 1 ω := by
  have hf : (∑ j ∈ Finset.range k, (failures m j).indicator (1 : Path → ℝ≥0∞) ω) = k := by
    rw [Finset.sum_congr rfl (g := fun _ : ℕ => (1 : ℝ≥0∞)) (fun j hj =>
      Set.indicator_of_mem (h j (Finset.mem_range.mp hj)) _)]
    simp
  rw [← hf]
  exact ENNReal.sum_le_tsum _

private theorem cover_le_failure_sum (n : ℕ) (ω : Path) :
    coverTime n ω ≤ (↑(n+2) : ℝ≥0∞) * ∑' j : ℕ, (failures (n+2) j).indicator 1 ω := by
  classical
  by_cases h : ∃ k, ω ∈ success (n+2) k
  · let k := Nat.find h
    calc
      coverTime n ω ≤ ((k+1)*(n+2) : ℕ) := cover_le_block n k ω (Nat.find_spec h)
      _ = (↑(n+2) : ℝ≥0∞) * ↑(k+1) := by simp only [Nat.cast_mul]; exact mul_comm _ _
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        apply failure_sum_lower
        intro j hj i hi
        exact Nat.find_min h (show i < k from Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hj))
  · have hall (k : ℕ) : (k : ℝ≥0∞) ≤ ∑' j : ℕ, (failures (n+2) j).indicator 1 ω :=
      failure_sum_lower _ k ω (fun j hj i hi hs => h ⟨i, hs⟩)
    have htop : (∑' j : ℕ, (failures (n+2) j).indicator (1 : Path → ℝ≥0∞) ω) = ⊤ := by
      simpa only [ENNReal.iSup_natCast] using
        (top_unique (by simpa only [← ENNReal.iSup_natCast] using (iSup_le hall)))
    simp [htop]

private theorem expected_le (n : ℕ) (p : Schedule) (a : ℝ≥0∞)
    (ha : a ≤ 1) (h : ∀ i, a ≤ (unitInterval.toNNReal (p i) : ℝ≥0∞)) :
    expected n p ≤ (↑(n+2) : ℝ≥0∞) / a^(n+2) := by
  have hm (j : ℕ) : Measurable ((failures (n+2) j).indicator (1 : Path → ℝ≥0∞)) :=
    measurable_const.indicator (failures_measurable _ _)
  calc
    expected n p ≤ ∫⁻ ω, (↑(n+2) : ℝ≥0∞) *
        ∑' j : ℕ, (failures (n+2) j).indicator 1 ω ∂law p :=
      lintegral_mono (cover_le_failure_sum n)
    _ = (↑(n+2) : ℝ≥0∞) * ∑' j, law p (failures (n+2) j) := by
      rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum (fun i => (hm i).aemeasurable)]
      simp only [lintegral_indicator_one (failures_measurable _ _)]
    _ ≤ (↑(n+2) : ℝ≥0∞) * ∑' k : ℕ, (1-a^(n+2))^k :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum (fun j =>
        measure_failures_le p _ j _ (block_prob_lower p _ · a h)))
    _ = _ := by
      rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel (by simp)
        (pow_le_one₀ zero_le ha), div_eq_mul_inv]



open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology unitInterval

private theorem coe_probability (p : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private theorem expected_finite (n : ℕ) (p : Schedule) (hp : Admissible p) :
    expected n p < ⊤ := by
  obtain ⟨c, hc, h⟩ := hp
  have hcl : c ≤ 1 := (h 0).1.trans (p 0).2.2
  have ha : ENNReal.ofReal c ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hcl
  have hu : ∀ i, ENNReal.ofReal c ≤ (unitInterval.toNNReal (p i) : ℝ≥0∞) := by
    intro i
    rw [coe_probability]
    exact ENNReal.ofReal_le_ofReal (h i).1
  refine (expected_le n p _ ha hu).trans_lt ?_
  rw [div_eq_mul_inv]
  apply ENNReal.mul_lt_top (by simp)
  rw [ENNReal.inv_lt_top]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc).ne')

private def firstReversal : Set Path :=
  ((↑({0,1} : Finset ℕ)) : Set ℕ).pi (fun j => if j = 0 then {true} else {false})

private theorem firstReversal_measurable : MeasurableSet firstReversal := by
  refine MeasurableSet.pi (Finset.countable_toSet _) ?_
  intro j _
  split_ifs <;> exact measurableSet_singleton _

private theorem reversal_positive (p : Schedule) (hp : Admissible p) :
    law p firstReversal ≠ 0 := by
  obtain ⟨c, hc, h⟩ := hp
  classical
  rw [law, firstReversal, Measure.infinitePi_pi _ (fun j _ => by
    split_ifs <;> exact measurableSet_singleton _)]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hcases : j = 0 ∨ j = 1 := by simpa using hj
  rcases hcases with rfl | rfl
  · change bernoulliMeasure true false (p 0) {true} ≠ 0
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp), coe_probability]
    exact (ENNReal.ofReal_pos.mpr (hc.trans_le (h 0).1)).ne'
  · change bernoulliMeasure true false (p 1) {false} ≠ 0
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp), coe_probability]
    change ENNReal.ofReal (1 - (p 1 : ℝ)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by linarith [(h 1).2])).ne'

private theorem expected_strict (n : ℕ) (p : Schedule) (hp : Admissible p) :
    (↑(n+2) : ℝ≥0∞) < expected n p := by
  have hpoint (ω : Path) : (↑(n+2) : ℝ≥0∞) + firstReversal.indicator 1 ω ≤ coverTime n ω := by
    by_cases hr : ω ∈ firstReversal
    · have hh₀ : ω 0 = true := by simpa using hr 0 (by simp)
      have hh₁ : ω 1 = false := by simpa using hr 1 (by simp)
      have hrev : ω 0 ≠ ω 1 := by simp [hh₀, hh₁]
      rw [Set.indicator_of_mem hr]
      apply le_coverTime
      intro t ht
      have hlt := reversal_improves_lower_bound ht hrev
      change (↑(n+2) : ℝ≥0∞) + 1 ≤ t
      have hc : (↑((n+2)+1) : ℝ≥0∞) ≤ t := by exact_mod_cast hlt
      simpa only [Nat.cast_add, Nat.cast_one] using hc
    · rw [Set.indicator_of_notMem hr, add_zero]
      apply le_coverTime
      intro t ht
      exact_mod_cast cover_lower_bound ht
  calc
    (↑(n+2) : ℝ≥0∞) < (↑(n+2) : ℝ≥0∞) + law p firstReversal :=
      ENNReal.lt_add_right (by simp) (reversal_positive p hp)
    _ = ∫⁻ ω, (↑(n+2) : ℝ≥0∞) + firstReversal.indicator 1 ω ∂law p := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator_one firstReversal_measurable, measure_univ, mul_one]
    _ ≤ expected n p := lintegral_mono hpoint

private theorem constant_admissible (q : unitInterval) (h₀ : 0 < (q : ℝ)) (h₁ : (q : ℝ) < 1) :
    Admissible (fun _ => q) := by
  refine ⟨min (q : ℝ) (1 - (q : ℝ)), lt_min h₀ (sub_pos.mpr h₁), fun _ => ⟨min_le_left _ _, ?_⟩⟩
  linarith [min_le_right (q : ℝ) (1 - (q : ℝ))]

private theorem least_lower (n : ℕ) :
    IsGLB {e : ℝ≥0∞ | ∃ p : Schedule, Admissible p ∧ expected n p = e}
      (↑(n+2) : ℝ≥0∞) := by
  constructor
  · rintro e ⟨p, hp, rfl⟩
    exact (expected_strict n p hp).le
  · intro b hb
    let L := 𝓝[Ioo (0 : ℝ≥0∞) 1] (1 : ℝ≥0∞)
    have : L.NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
    have hbase : Tendsto (fun x : ℝ≥0∞ => x) L (𝓝 1) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ≥0∞ => (↑(n+2) : ℝ≥0∞) / x^(n+2)) L
        (𝓝 (↑(n+2) : ℝ≥0∞)) := by
      simpa using (ENNReal.Tendsto.const_div (ENNReal.Tendsto.pow (n := n+2) hbase)
        (a := (↑(n+2) : ℝ≥0∞)) (by simp))
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ≥0∞)) (s := Ioo 0 1)] with q hq
    have hqtop : q ≠ ⊤ := (hq.2.trans_le le_top).ne
    have hl : 0 < q.toReal := ENNReal.toReal_pos hq.1.ne' hqtop
    have hu : q.toReal < 1 := by
      simpa using ENNReal.toReal_lt_toReal hqtop (by simp : (1 : ℝ≥0∞) ≠ ⊤) |>.2 hq.2
    let p : unitInterval := ⟨q.toReal, hl.le, hu.le⟩
    have hp : Admissible (fun _ => p) := constant_admissible p hl hu
    have he : b ≤ expected n (fun _ => p) := hb ⟨fun _ => p, hp, rfl⟩
    refine he.trans (expected_le n _ q hq.2.le (fun _ => ?_))
    rw [coe_probability]
    exact (ENNReal.ofReal_toReal hqtop).ge

theorem result (n : ℕ) :
    (∀ p : Schedule, Admissible p →
      expected n p < ⊤ ∧ (↑(n+2) : ℝ≥0∞) < expected n p) ∧
    IsGLB {e : ℝ≥0∞ | ∃ p : Schedule, Admissible p ∧ expected n p = e}
      (↑(n+2) : ℝ≥0∞) :=
  ⟨fun p hp => ⟨expected_finite n p hp, expected_strict n p hp⟩, least_lower n⟩

end

#print axioms result

end D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum
