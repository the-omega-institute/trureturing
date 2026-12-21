/- GID: D5/S3/Arith/Additive/MoreiraVersteegen/Question94
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/MoreiraVersteegen/Question94
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Topology.Order.LiminfLimsup]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Additive/MoreiraVersteegen/Question94.claim; result=D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4; claim=D5/S3/Arith/Additive/MoreiraVersteegen/Question94.claim
   digest: Ordinary density one gives full sumsets and refutes both versions of Moreira–Versteegen Question 9.4. -/

import D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Moreira–Versteegen, Question 9.4

A set of ordinary density one contains a full sumset with an infinite first summand
and a density-one second summand. For sets of lower Banach density one, the
identity growth function then refutes both versions of Question 9.4.
-/

namespace MoreiraVersteegen.Question94

open Filter
open scoped BigOperators Pointwise Topology

set_option autoImplicit false

noncomputable section

attribute [local instance] Classical.propDecidable

private def prefixHits (D : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x => x ∈ D)

/-- The proportion of positive integers up to and including n that belong to D. -/
def prefixRatio (D : Set ℕ) (n : ℕ) : ℝ :=
  ((prefixHits D n).card : ℝ) / (n : ℝ)

private def shift (D : Set ℕ) (b : ℕ) : Set ℕ :=
  {c | b + c ∈ D}

private def addEmbedding (b : ℕ) : ℕ ↪ ℕ :=
  ⟨fun c => b + c, fun _ _ h => Nat.add_left_cancel h⟩

private theorem prefixHits_map (D : Set ℕ) (b n : ℕ) :
    (prefixHits (shift D b) n).map (addEmbedding b) =
      (Finset.Icc (b + 1) (b + n)).filter (fun x => x ∈ D) := by
  ext x
  simp only [Finset.mem_map, prefixHits, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨c, ⟨⟨hc₁, hcn⟩, hc⟩, hcx⟩
    change b + c ∈ D at hc
    change b + c = x at hcx
    exact ⟨⟨by omega, by omega⟩, hcx ▸ hc⟩
  · rintro ⟨⟨hlo, hhi⟩, hx⟩
    refine ⟨x - b, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · change b + (x - b) ∈ D
      rwa [show b + (x - b) = x by omega]
    · change b + (x - b) = x
      omega

private theorem prefixCount_add (D : Set ℕ) (b n : ℕ) :
    (prefixHits D (b + n)).card =
      (prefixHits D b).card + (prefixHits (shift D b) n).card := by
  let window := (Finset.Icc (b + 1) (b + n)).filter (fun x => x ∈ D)
  have hsplit : prefixHits D (b + n) = prefixHits D b ∪ window := by
    ext x
    simp only [prefixHits, window, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hx⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨⟨hlo, hxb⟩, hx⟩
      · exact Or.inr ⟨⟨by omega, hhi⟩, hx⟩
    · rintro (⟨⟨hlo, hhi⟩, hx⟩ | ⟨⟨hlo, hhi⟩, hx⟩)
      · exact ⟨⟨hlo, by omega⟩, hx⟩
      · exact ⟨⟨by omega, hhi⟩, hx⟩
  have hdisj : Disjoint (prefixHits D b) window := by
    apply Finset.disjoint_left.2
    intro x hx hx'
    simp only [prefixHits, window, Finset.mem_filter, Finset.mem_Icc] at hx hx'
    omega
  have hwindow : window.card = (prefixHits (shift D b) n).card := by
    change ((Finset.Icc (b + 1) (b + n)).filter (fun x => x ∈ D)).card = _
    rw [← prefixHits_map D b n, Finset.card_map]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hwindow]

private theorem ratio_nonneg (D : Set ℕ) (n : ℕ) : 0 ≤ prefixRatio D n := by
  unfold prefixRatio
  positivity

private theorem ratio_add_compl (D : Set ℕ) {n : ℕ} (hn : 0 < n) :
    prefixRatio D n + prefixRatio Dᶜ n = 1 := by
  have hnat : (prefixHits D n).card + (prefixHits Dᶜ n).card = n := by
    simpa [prefixHits, Set.mem_compl_iff, Nat.card_Icc] using
      (Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (fun x => x ∈ D))
  have hreal : ((prefixHits D n).card : ℝ) + ((prefixHits Dᶜ n).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hnat
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  unfold prefixRatio
  rw [← add_div, hreal, div_self hn']

private theorem ratio_le_one (D : Set ℕ) {n : ℕ} (hn : 0 < n) :
    prefixRatio D n ≤ 1 := by
  linarith [ratio_add_compl D hn, ratio_nonneg Dᶜ n]

private theorem ratio_compl_limit (D : Set ℕ) {d : ℝ}
    (h : Tendsto (prefixRatio D) atTop (𝓝 d)) :
    Tendsto (prefixRatio Dᶜ) atTop (𝓝 (1 - d)) := by
  have hsub : Tendsto (fun n => (1 : ℝ) - prefixRatio D n) atTop (𝓝 (1 - d)) :=
    tendsto_const_nhds.sub h
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  linarith [ratio_add_compl D hn]

private theorem tendsto_score_atBot {D : Set ℕ}
    (hD : Tendsto (prefixRatio D) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t : ℕ => ((prefixHits D t).card : ℝ) - η * (t : ℝ)) atTop atBot := by
  apply tendsto_atBot.2
  intro L
  have hsmall := (tendsto_order.1 hD).2 (η / 2) (by positivity)
  have hlarge :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((-L) / (η / 2))
  filter_upwards [hsmall, hlarge, eventually_gt_atTop (0 : ℕ)] with t ht hL htpos
  have ht' : 0 < (t : ℝ) := by exact_mod_cast htpos
  have hcount := (div_lt_iff₀ ht').1 (show ((prefixHits D t).card : ℝ) / (t : ℝ) < η / 2 from ht)
  have hbound := (div_le_iff₀ (show 0 < η / 2 by positivity)).1 hL
  linarith

private theorem exists_shift_with_budget {D : Set ℕ}
    (hD : Tendsto (prefixRatio D) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) (R : ℕ) :
    ∃ b ≥ R, ∀ n : ℕ, ((prefixHits (shift D b) n).card : ℝ) ≤ η * (n : ℝ) := by
  let score (t : ℕ) := ((prefixHits D t).card : ℝ) - η * (t : ℝ)
  have hscore : Tendsto score atTop atBot := tendsto_score_atBot hD hη
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hscore.eventually (eventually_le_atBot (score R)))
  let T := max R K
  have hR : R ∈ Finset.Icc R T := Finset.mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (Finset.Icc R T) score ⟨R, hR⟩
  have hbR := (Finset.mem_Icc.1 hb).1
  have hKT : K ≤ T := le_max_right _ _
  have hall (t : ℕ) (ht : R ≤ t) : score t ≤ score b := by
    by_cases htT : t ≤ T
    · exact hmax t (Finset.mem_Icc.2 ⟨ht, htT⟩)
    · have hKt : K ≤ t := hKT.trans (le_of_lt (lt_of_not_ge htT))
      exact (hK t hKt).trans (hmax R hR)
  refine ⟨b, hbR, fun n => ?_⟩
  have hbn := hall (b + n) (by omega)
  dsimp [score] at hbn
  rw [prefixCount_add D b n, Nat.cast_add, Nat.cast_add, mul_add] at hbn
  linarith

private theorem shift_ratio_zero {D : Set ℕ}
    (hD : Tendsto (prefixRatio D) atTop (𝓝 0)) (b : ℕ) :
    Tendsto (prefixRatio (shift D b)) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (ratio_nonneg _ n), ?_⟩
  intro ε hε
  have hadd : Tendsto (fun n : ℕ => b + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat b
  have hsmall := hadd.eventually ((tendsto_order.1 hD).2 (ε / 2) (by positivity))
  filter_upwards [hsmall, eventually_ge_atTop b, eventually_gt_atTop (0 : ℕ)] with n hs hbn hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbn' : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hpos : 0 < ((b + n : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < b + n by omega)
  have hcount := (div_lt_iff₀ hpos).1
    (show ((prefixHits D (b + n)).card : ℝ) / ((b + n : ℕ) : ℝ) < ε / 2 from hs)
  have hle : (prefixHits (shift D b) n).card ≤ (prefixHits D (b + n)).card := by
    rw [prefixCount_add]
    omega
  have hle' : ((prefixHits (shift D b) n).card : ℝ) ≤ ((prefixHits D (b + n)).card : ℝ) := by
    exact_mod_cast hle
  unfold prefixRatio
  apply (div_lt_iff₀ hn').2
  calc
    _ ≤ ((prefixHits D (b + n)).card : ℝ) := hle'
    _ < (ε / 2) * ((b + n : ℕ) : ℝ) := hcount
    _ ≤ ε * (n : ℝ) := by
      rw [Nat.cast_add]
      calc
        _ ≤ (ε / 2) * ((n : ℝ) + (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hbn' le_rfl) (by positivity)
        _ = _ := by ring

private def budget (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ i * (1 / 2)

private theorem budget_pos (i : ℕ) : 0 < budget i := by
  unfold budget
  positivity

private theorem half_pow_tendsto :
    Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem budget_tendsto : Tendsto budget atTop (𝓝 0) := by
  change Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2)) atTop (𝓝 0)
  simpa only [zero_mul] using half_pow_tendsto.mul_const (1 / 2 : ℝ)

private theorem budget_sum_Ico (m k : ℕ) :
    (∑ i ∈ Finset.Ico m k, budget i) ≤ (1 / 2 : ℝ) ^ m := by
  have hgeom := geom_sum_Ico_le_of_lt_one (m := m) (n := k)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  calc
    _ = (∑ i ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ i) * (1 / 2) := by
      simp only [budget, Finset.sum_mul]
    _ ≤ ((1 / 2 : ℝ) ^ m / (1 - 1 / 2)) * (1 / 2) :=
      mul_le_mul_of_nonneg_right hgeom (by norm_num)
    _ = _ := by norm_num [div_eq_mul_inv] <;> ring

private theorem exists_increasing_shifts {D : Set ℕ}
    (hD : Tendsto (prefixRatio D) atTop (𝓝 0)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, 1 ≤ b i) ∧
      ∀ i n : ℕ, ((prefixHits (shift D (b i)) n).card : ℝ) ≤ budget i * (n : ℝ) := by
  have hpick (i R : ℕ) := exists_shift_with_budget hD (budget_pos i) R
  choose pick hpick_ge hpick_budget using hpick
  let b : ℕ → ℕ := Nat.rec (pick 0 1) (fun i prev => pick (i + 1) (prev + 1))
  have hmono : StrictMono b := strictMono_nat_of_lt_succ fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self (b i)) (hpick_ge (i + 1) (b i + 1))
  refine ⟨b, hmono, fun i => (hpick_ge 0 1).trans (hmono.monotone (Nat.zero_le i)), ?_⟩
  intro i n
  cases i with
  | zero => exact hpick_budget 0 1 n
  | succ i => exact hpick_budget (i + 1) (b i + 1) n

private def badShifts (D : Set ℕ) (b : ℕ → ℕ) : Set ℕ :=
  {c | ∃ i, c ∈ shift D (b i)}

private theorem finite_prefix_union {D : Set ℕ} {b : ℕ → ℕ}
    (hbudget : ∀ i n : ℕ, ((prefixHits (shift D (b i)) n).card : ℝ) ≤ budget i * (n : ℝ))
    (n m : ℕ) :
    ∃ k ≥ m, prefixHits (badShifts D b) n =
      (Finset.range k).biUnion (fun i => prefixHits (shift D (b i)) n) := by
  have hdecay : Tendsto (fun i => budget i * (n : ℝ)) atTop (𝓝 0) := by
    simpa using budget_tendsto.mul_const (n : ℝ)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hdecay).2 1 zero_lt_one)
  refine ⟨max K m, le_max_right _ _, ?_⟩
  have hempty (i : ℕ) (hi : max K m ≤ i) : prefixHits (shift D (b i)) n = ∅ := by
    have hlt : ((prefixHits (shift D (b i)) n).card : ℝ) < 1 :=
      (hbudget i n).trans_lt (hK i ((le_max_left K m).trans hi))
    have hlt' : (prefixHits (shift D (b i)) n).card < 1 := by exact_mod_cast hlt
    exact Finset.card_eq_zero.1 (by omega)
  ext c
  constructor
  · intro hc
    obtain ⟨hcI, hcBad⟩ := Finset.mem_filter.1 hc
    obtain ⟨i, hi⟩ : ∃ i, c ∈ shift D (b i) := hcBad
    have hci : c ∈ prefixHits (shift D (b i)) n := Finset.mem_filter.2 ⟨hcI, hi⟩
    have hik : i < max K m := by
      by_contra h
      rw [hempty i (Nat.le_of_not_gt h)] at hci
      exact Finset.notMem_empty c hci
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hik, hci⟩
  · intro hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨hcI, hcBad⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hcI, ⟨i, hcBad⟩⟩

private theorem bad_shifts_ratio_le {D : Set ℕ} {b : ℕ → ℕ}
    (hbudget : ∀ i n : ℕ, ((prefixHits (shift D (b i)) n).card : ℝ) ≤ budget i * (n : ℝ))
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    prefixRatio (badShifts D b) n ≤
      (∑ i ∈ Finset.range m, prefixRatio (shift D (b i)) n) + (1 / 2 : ℝ) ^ m := by
  obtain ⟨k, hmk, hfinite⟩ := finite_prefix_union hbudget n m
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard : (prefixHits (badShifts D b) n).card ≤
      ∑ i ∈ Finset.range k, (prefixHits (shift D (b i)) n).card := by
    rw [hfinite]
    exact Finset.card_biUnion_le
  have hreal : ((prefixHits (badShifts D b) n).card : ℝ) ≤
      ∑ i ∈ Finset.range k, ((prefixHits (shift D (b i)) n).card : ℝ) := by
    exact_mod_cast hcard
  have hsum : prefixRatio (badShifts D b) n ≤
      ∑ i ∈ Finset.range k, prefixRatio (shift D (b i)) n := by
    calc
      _ ≤ (∑ i ∈ Finset.range k, ((prefixHits (shift D (b i)) n).card : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hreal hn'.le
      _ = _ := by simp only [prefixRatio, div_eq_mul_inv, Finset.sum_mul]
  have htail : (∑ i ∈ Finset.Ico m k, prefixRatio (shift D (b i)) n) ≤ (1 / 2 : ℝ) ^ m := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico m k, budget i := by
        apply Finset.sum_le_sum
        intro i _
        exact (div_le_iff₀ hn').2 (hbudget i n)
      _ ≤ _ := budget_sum_Ico m k
  calc
    _ ≤ ∑ i ∈ Finset.range k, prefixRatio (shift D (b i)) n := hsum
    _ = (∑ i ∈ Finset.range m, prefixRatio (shift D (b i)) n) +
        ∑ i ∈ Finset.Ico m k, prefixRatio (shift D (b i)) n :=
      (Finset.sum_range_add_sum_Ico _ hmk).symm
    _ ≤ _ := add_le_add le_rfl htail

private theorem bad_shifts_ratio_zero {D : Set ℕ} {b : ℕ → ℕ}
    (hD : Tendsto (prefixRatio D) atTop (𝓝 0))
    (hbudget : ∀ i n : ℕ, ((prefixHits (shift D (b i)) n).card : ℝ) ≤ budget i * (n : ℝ)) :
    Tendsto (prefixRatio (badShifts D b)) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (ratio_nonneg _ n), ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_order.1 half_pow_tendsto).2 (ε / 2) (by positivity)).exists
  have hhead : Tendsto (fun n => ∑ i ∈ Finset.range m, prefixRatio (shift D (b i)) n)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.range m)
      (fun i _ => shift_ratio_zero hD (b i))
  filter_upwards [(tendsto_order.1 hhead).2 (ε / 2) (by positivity),
    eventually_gt_atTop (0 : ℕ)] with n hsmall hn
  linarith [bad_shifts_ratio_le hbudget m hn]

/-- Every ordinary-density-one set contains a full sumset with infinite B and density-one C. -/
theorem ordinary_density_one_sumset {A : Set ℕ}
    (hA : Tendsto (prefixRatio A) atTop (𝓝 1)) :
    ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧
      B.Infinite ∧ B + C ⊆ A ∧ Tendsto (prefixRatio C) atTop (𝓝 1) := by
  have hD : Tendsto (prefixRatio Aᶜ) atTop (𝓝 0) := by
    simpa using ratio_compl_limit A hA
  obtain ⟨b, hb, hbpos, hbudget⟩ := exists_increasing_shifts hD
  let D := badShifts Aᶜ b
  let C := Dᶜ ∩ Set.Ici 1
  refine ⟨Set.range b, C, ?_, Set.inter_subset_right,
    Set.infinite_range_of_injective hb.injective, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hbpos i
  · intro x hx
    obtain ⟨_, ⟨i, rfl⟩, c, hc, rfl⟩ := Set.mem_add.1 hx
    by_contra h
    exact hc.1 (show c ∈ D from ⟨i, h⟩)
  · have hlimD : Tendsto (prefixRatio D) atTop (𝓝 0) := bad_shifts_ratio_zero hD hbudget
    have hlim : Tendsto (prefixRatio Dᶜ) atTop (𝓝 1) := by
      simpa using ratio_compl_limit D hlimD
    apply hlim.congr
    intro n
    have hprefix : prefixHits Dᶜ n = prefixHits C n := by
      ext x
      simp only [prefixHits, C, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
      exact ⟨fun h => ⟨h.1, h.2, h.1.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    simp only [prefixRatio, hprefix]

private theorem source_interval_eq (A : Set ℕ) (M N : ℕ+) :
    sourceIntervalDensity A M N = prefixRatio (shift A (M : ℕ)) (N : ℕ) := by
  unfold sourceIntervalDensity prefixRatio
  rw [← prefixHits_map A (M : ℕ) (N : ℕ), Finset.card_map]

private theorem source_window_nonneg (A : Set ℕ) (N : ℕ+) :
    0 ≤ sourceWindowInf A N := by
  unfold sourceWindowInf
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨M, rfl⟩
  change 0 ≤ sourceIntervalDensity A M N
  rw [source_interval_eq]
  exact ratio_nonneg _ _

private theorem source_window_le (A : Set ℕ) (M N : ℕ+) :
    sourceWindowInf A N ≤ sourceIntervalDensity A M N := by
  unfold sourceWindowInf
  have hbounded : BddBelow (Set.range (fun m : ℕ+ => sourceIntervalDensity A m N)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    change 0 ≤ sourceIntervalDensity A m N
    rw [source_interval_eq]
    exact ratio_nonneg _ _
  exact csInf_le hbounded ⟨M, rfl⟩

private theorem shift_one_ratio_le (A : Set ℕ) (n : ℕ) :
    prefixRatio (shift A 1) n ≤ prefixRatio A n + 1 / (n : ℝ) := by
  have hsub :
      (prefixHits (shift A 1) n).map (addEmbedding 1) ⊆ insert (1 + n) (prefixHits A n) := by
    rw [prefixHits_map]
    intro x hx
    obtain ⟨hxI, hxA⟩ := Finset.mem_filter.1 hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hxI
    apply Finset.mem_insert.2
    by_cases heq : x = 1 + n
    · exact Or.inl heq
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hxA⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_map] at hcard
  have hreal : ((prefixHits (shift A 1) n).card : ℝ) ≤ ((prefixHits A n).card : ℝ) + 1 := by
    exact_mod_cast hcard
  unfold prefixRatio
  rw [← add_div]
  exact div_le_div_of_nonneg_right hreal (by positivity)

/-- The paper's lower Banach density one condition, with positive N and M. -/
private def sourceLowerBanachOne (A : Set ℕ) : Prop :=
  liminf (sourceWindowInf A) atTop = 1

private theorem sourceLowerBanachOne_iff (A : Set ℕ) :
    sourceLowerBanachOne A ↔ Tendsto (sourceWindowInf A) atTop (𝓝 1) := by
  constructor
  · intro hA
    change liminf (sourceWindowInf A) atTop = 1 at hA
    have hbounded : IsBoundedUnder (· ≥ ·) atTop (sourceWindowInf A) :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall (source_window_nonneg A))
    apply tendsto_order.2
    constructor
    · intro a ha
      have hlt : a < liminf (sourceWindowInf A) atTop := by
        rw [hA]
        exact ha
      exact eventually_lt_of_lt_liminf hlt hbounded
    · intro a ha
      refine Eventually.of_forall fun N => ?_
      have hwindow := source_window_le A 1 N
      rw [source_interval_eq] at hwindow
      exact (hwindow.trans (ratio_le_one _ N.2)).trans_lt ha
  · intro h
    exact h.liminf_eq

private theorem density_one_of_source {A : Set ℕ} (hA : sourceLowerBanachOne A) :
    Tendsto (prefixRatio A) atTop (𝓝 1) := by
  apply PNat.tendsto_comp_val_iff.1
  apply tendsto_order.2
  constructor
  · intro a ha
    let δ : ℝ := (1 - a) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hbelow : a + δ < 1 := by
      dsimp [δ]
      linarith
    have hlimit := (sourceLowerBanachOne_iff A).1 hA
    have hlower := (tendsto_order.1 hlimit).1 (a + δ) hbelow
    have hinv : Tendsto (fun N : ℕ+ => 1 / ((N : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
    filter_upwards [hlower, (tendsto_order.1 hinv).2 δ hδ] with N hN hinvN
    have hwindow := source_window_le A 1 N
    rw [source_interval_eq] at hwindow
    have hshift := shift_one_ratio_le A (N : ℕ)
    change sourceWindowInf A N ≤ prefixRatio (shift A 1) (N : ℕ) at hwindow
    change a < prefixRatio A (N : ℕ)
    linarith
  · intro a ha
    exact Eventually.of_forall fun N => (ratio_le_one A N.2).trans_lt ha

private def restrictedSumset (B C : Set ℕ) : Set ℕ :=
  {x | ∃ b ∈ B, ∃ c ∈ C, b < c ∧ b + c = x}

/-- The quantified assertion in Question 9.4 for the given sumset operation. -/
private def question94 (sumset : Set ℕ → Set ℕ → Set ℕ) : Prop :=
  ∀ H : ℕ+ → ℕ+, Tendsto H atTop atTop →
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ sourceLowerBanachOne A ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite →
        sumset B C ⊆ A → _root_.MoreiraVersteegen.sourceGrowthZero C H

private theorem identity_counterexample {A : Set ℕ} (hA : sourceLowerBanachOne A) :
    ∃ B C : Set ℕ, B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧ B.Infinite ∧
      B + C ⊆ A ∧ Tendsto (fun N : ℕ+ => prefixRatio C (N : ℕ)) atTop (𝓝 1) := by
  obtain ⟨B, C, hB, hC, hinf, hsum, hlim⟩ :=
    ordinary_density_one_sumset (density_one_of_source hA)
  exact ⟨B, C, hB, hC, hinf, hsum, hlim.comp tendsto_PNat_val_atTop_atTop⟩

/-- At least one of the full and restricted source assertions holds. -/
def claim : Prop :=
  question94 (fun B C => B + C) ∨ question94 restrictedSumset

/-- The identity growth function refutes both source assertions. -/
theorem question_9_4 : ¬ claim := by
  have refute (sumset : Set ℕ → Set ℕ → Set ℕ)
      (hsub : ∀ B C, sumset B C ⊆ B + C) : ¬ question94 sumset := by
    intro h
    obtain ⟨A, _, hA, hforall⟩ := h id tendsto_id
    obtain ⟨B, C, hB, hC, hinf, hsum, hgrowth⟩ := identity_counterexample hA
    have hlarge : ∀ᶠ N : ℕ+ in atTop, (1 / 2 : ℝ) < prefixRatio C (N : ℕ) :=
      (tendsto_order.1 hgrowth).1 _ (by norm_num)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hlarge
    have hzero := hforall B C hB hC hinf ((hsub B C).trans hsum)
    unfold _root_.MoreiraVersteegen.sourceGrowthZero at hzero
    obtain ⟨N, hNK, hN⟩ := hzero (1 / 2) (by norm_num) K
    have hsmall : prefixRatio C (N : ℕ) < (1 / 2 : ℝ) := by
      simpa only [prefixRatio, prefixHits, id] using hN
    exact (not_lt_of_ge (hK N hNK).le) hsmall
  intro h
  change question94 (fun B C => B + C) ∨ question94 restrictedSumset at h
  rcases h with hfull | hrestricted
  · exact refute (fun B C => B + C) (fun _ _ => Set.Subset.rfl) hfull
  · refine refute restrictedSumset ?_ hrestricted
    intro B C x hx
    obtain ⟨b, hb, c, hc, _, rfl⟩ := hx
    exact Set.mem_add.2 ⟨b, hb, c, hc, rfl⟩

end

end MoreiraVersteegen.Question94
