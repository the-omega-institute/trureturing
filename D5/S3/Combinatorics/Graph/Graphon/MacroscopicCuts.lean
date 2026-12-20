/- GID: D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/MacroscopicCuts
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Priority thinning of a robust host controls all macroscopic cuts after bounded deletion. -/

import D5.S3.Combinatorics.Graph.Graphon.PairArrivals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Priority thinning of a robust host controls all macroscopic cuts after bounded deletion. -/

section

/-! Macroscopic cuts in an independently thinned finite host graph. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V Ω : Type*} [Fintype V]

/-- Edges from one side to the other, oriented from the first side. For disjoint
sides, each unordered crossing edge occurs exactly once. -/
noncomputable def crossingEdges (H : SimpleGraph V) (A B : Finset V) : Finset (V × V) := by
  classical
  exact (A ×ˢ B).filter (fun uv => H.Adj uv.1 uv.2)

variable [DecidableEq V]

/-- Both the side and its complement have at least `γ n` vertices. -/
def MacroscopicSide (γ : ℝ) (A : Finset V) : Prop :=
  γ * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
  γ * (Fintype.card V : ℝ) ≤ ((Finset.univ \ A).card : ℝ)

/-- The uniform cut-density premise on the unthinned host. -/
def HasMacroscopicCutBound (H : SimpleGraph V) (γ ρ : ℝ) : Prop :=
  ∀ A : Finset V, MacroscopicSide γ A →
    ρ * (Fintype.card V : ℝ)^2 ≤ ((crossingEdges H A (Finset.univ \ A)).card : ℝ)

/-- Restrict the early graph to edges of the fixed host. -/
def thinnedHost (H : SimpleGraph V) (Z : Sym2 V → Ω → Fin 3) (ω : Ω) : SimpleGraph V :=
  H ⊓ cutGraph Z 1 ω

/-- The event that a macroscopic side has at most `r` distinct neighbors outside it. -/
def macroCutEvent (H : SimpleGraph V) (Z : Sym2 V → Ω → Fin 3) (γ : ℝ) (r : ℕ) : Set Ω :=
  {ω | ∃ A : Finset V, MacroscopicSide γ A ∧
    ((thinnedHost H Z ω).externalNeighborSet (A : Set V)).ncard ≤ r}

/-- Deleting `T` costs at most `|T| n` crossing edges. -/
theorem crossingEdges_card_after_delete (H : SimpleGraph V) (A T : Finset V) :
    (crossingEdges H A (Finset.univ \ A)).card ≤
      (crossingEdges H A ((Finset.univ \ A) \ T)).card + T.card * Fintype.card V := by
  classical
  let full := crossingEdges H A (Finset.univ \ A)
  let kept := crossingEdges H A ((Finset.univ \ A) \ T)
  have hkeep : kept ⊆ full := by
    intro uv h
    simp only [kept, full, crossingEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
  have hdeleted : full \ kept ⊆ A ×ˢ T := by
    intro uv h
    simp only [full, kept, crossingEdges, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_product] at h ⊢
    exact ⟨h.1.1.1, by
      by_contra hn
      exact h.2 ⟨⟨h.1.1.1, h.1.1.2, hn⟩, h.1.2⟩⟩
  have hcard := Finset.card_le_card hdeleted
  rw [Finset.card_product] at hcard
  have hb : (full \ kept).card ≤ T.card * Fintype.card V := by
    rw [mul_comm]
    exact hcard.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ A))
  change full.card ≤ kept.card + _
  rw [← Finset.card_sdiff_add_card_eq_card hkeep]
  omega

private def deletedCutEvent (H : SimpleGraph V) (Z : Sym2 V → Ω → Fin 3)
    (A T : Finset V) : Set Ω :=
  ⋂ uv : crossingEdges H A ((Finset.univ \ A) \ T),
    (Z s(uv.val.1, uv.val.2)) ⁻¹' ({0} : Set (Fin 3))ᶜ

private theorem macroCutEvent_subset (H : SimpleGraph V) (Z : Sym2 V → Ω → Fin 3)
    (γ : ℝ) (r : ℕ) :
    macroCutEvent H Z γ r ⊆
      ⋃ (A : Finset V) (i : Fin (r + 1)) (T : {T : Finset V // T.card = i.val}),
        {ω | MacroscopicSide γ A ∧ ω ∈ deletedCutEvent H Z A T.val} := by
  classical
  intro ω hω
  obtain ⟨A, hA, hNeighbors⟩ := hω
  let N := (thinnedHost H Z ω).externalNeighborSet (A : Set V)
  let T := N.toFinite.toFinset
  have hT : (T : Set V) = N := N.toFinite.coe_toFinset
  have hcard : T.card ≤ r := by
    rw [← Set.ncard_coe_finset, hT]
    exact hNeighbors
  refine Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨T.card, by omega⟩,
    Set.mem_iUnion.mpr ⟨⟨T, rfl⟩, ?_⟩⟩⟩
  refine ⟨hA, Set.mem_iInter.mpr fun uv => ?_⟩
  have huv := uv.property
  simp only [crossingEdges, Finset.mem_filter, Finset.mem_product,
    Finset.mem_sdiff] at huv
  intro hzero
  apply huv.1.2.2
  have hadj : (thinnedHost H Z ω).Adj uv.val.1 uv.val.2 := by
    refine ⟨huv.2, (cutGraph_adj Z).mpr ⟨?_, huv.2.ne⟩⟩
    change Z s(uv.val.1, uv.val.2) ω = 0 at hzero
    simp [hzero]
  have hv : uv.val.2 ∈ N := by
    exact ⟨huv.1.2.1.2, uv.val.1, huv.1.1, hadj⟩
  change uv.val.2 ∈ (T : Set V)
  rwa [hT]

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω} {Z : Sym2 V → Ω → Fin 3}

private theorem deletedCutEvent_prob (H : SimpleGraph V) (A T : Finset V) {p : ℝ}
    (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (hEarly : ∀ i j : V, H.Adj i j → μ.real (statusEvent Z i j 0) = p) :
    μ.real (deletedCutEvent H Z A T) =
      (1 - p) ^ (crossingEdges H A ((Finset.univ \ A) \ T)).card := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let E := crossingEdges H A ((Finset.univ \ A) \ T)
  let edge (uv : E) := s(uv.val.1, uv.val.2)
  have hinj : Function.Injective edge := by
    intro u v huv
    have hu := u.property
    have hv := v.property
    simp only [E, crossingEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff] at hu hv
    rcases Sym2.eq_iff.mp huv with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · exact (hv.1.2.1.2 (h.1 ▸ hu.1.1)).elim
  let B : Set (Fin 3) := ({0} : Set (Fin 3))ᶜ
  have hprod := (hInd.precomp hinj).meas_iInter (s := fun uv => Z (edge uv) ⁻¹' B)
    (fun _ => ⟨B, .of_discrete, rfl⟩)
  change μ.real (⋂ uv : E, Z (edge uv) ⁻¹' B) = (1 - p) ^ E.card
  simp only [Measure.real, hprod, ENNReal.toReal_prod]
  have hfactor (uv : E) : (μ (Z (edge uv) ⁻¹' B)).toReal = 1 - p := by
    have hadj := (Finset.mem_filter.mp uv.property).2
    change μ.real (statusEvent Z uv.val.1 uv.val.2 0)ᶜ = _
    have hm : MeasurableSet (statusEvent Z uv.val.1 uv.val.2 0) := by
      exact (measurableSet_singleton _).preimage (hZ (edge uv))
    rw [measureReal_compl hm, probReal_univ, hEarly _ _ hadj]
  simp [hfactor]

/-- The binomial union bound over all sides and all candidate sets of at most
`r` outsiders. The exponent uses the crossing-edge lower bound after deletion. -/
theorem macroCutEvent_prob_le (H : SimpleGraph V) {γ ρ p : ℝ} (r : ℕ)
    (hHost : HasMacroscopicCutBound H γ ρ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (hEarly : ∀ i j : V, H.Adj i j → μ.real (statusEvent Z i j 0) = p) :
    μ.real (macroCutEvent H Z γ r) ≤
      2 ^ Fintype.card V * (∑ i ∈ Finset.range (r + 1), ((Fintype.card V).choose i : ℝ)) *
        Real.exp (-(ρ * (Fintype.card V : ℝ)^2 - r * (Fintype.card V : ℝ)) * p) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let n := Fintype.card V
  let bound := Real.exp (-(ρ * (n : ℝ)^2 - r * (n : ℝ)) * p)
  let event (A : Finset V) (i : Fin (r + 1)) (T : {T : Finset V // T.card = i.val}) :=
    {ω | MacroscopicSide γ A ∧ ω ∈ deletedCutEvent H Z A T.val}
  have hOne (A : Finset V) (i : Fin (r + 1)) (T : {T : Finset V // T.card = i.val}) :
      μ.real (event A i T) ≤ bound := by
    by_cases hA : MacroscopicSide γ A
    · have hEvent : event A i T = deletedCutEvent H Z A T.val := by
        ext ω
        simp [event, hA]
      rw [hEvent, deletedCutEvent_prob H A T.val hZ hInd hEarly]
      let m := (crossingEdges H A ((Finset.univ \ A) \ T.val)).card
      have hdelete := crossingEdges_card_after_delete H A T.val
      have hcard : T.val.card ≤ r := by have := i.isLt; omega
      have hcost : T.val.card * n ≤ r * n := Nat.mul_le_mul_right _ hcard
      have hmargin : ρ * (n : ℝ)^2 - r * (n : ℝ) ≤ (m : ℝ) := by
        have h := hHost A hA
        have h' : ((crossingEdges H A (Finset.univ \ A)).card : ℝ) ≤
            (m : ℝ) + (r : ℝ) * (n : ℝ) := by
          exact_mod_cast hdelete.trans (Nat.add_le_add_left hcost m)
        linarith
      calc
        (1 - p)^m ≤ (Real.exp (-p))^m :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) _
        _ = Real.exp (-(m : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ bound := Real.exp_le_exp.mpr (by
          exact mul_le_mul_of_nonneg_right (neg_le_neg hmargin) hp₀)
    · simp [event, hA, bound, (Real.exp_pos _).le]
  calc
    _ ≤ μ.real (⋃ (A : Finset V) (i : Fin (r + 1))
          (T : {T : Finset V // T.card = i.val}), event A i T) :=
      measureReal_mono (macroCutEvent_subset H Z γ r)
    _ ≤ ∑ A : Finset V, ∑ i : Fin (r + 1),
          ∑ T : {T : Finset V // T.card = i.val}, μ.real (event A i T) := by
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun A _ => ?_)
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _A : Finset V, ∑ i : Fin (r + 1),
          ∑ _T : {T : Finset V // T.card = i.val}, bound := by
      exact Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun T _ => hOne A i T
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_finset_len,
        Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ))]
      ring

end Probability

/-- The lower time used in the macroscopic-cut argument. -/
noncomputable def macroCutTime (n : ℕ) : ℝ := Real.log n / (2 * n)

/-- The binomial union-bound expression at the lower time tends to zero for fixed
`r` and positive `ρ`. -/
theorem tendsto_macroCut_bound_zero (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ =>
      (2 : ℝ)^n * (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) *
        Real.exp (-(ρ * (n : ℝ)^2 / 2) * macroCutTime n)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun n : ℕ => ((r : ℝ) + 1) * ((n : ℝ)^r * Real.exp (-(n : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp hNat)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hDecay
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (8 / ρ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog] with n hn hlog
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hSum : (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) ≤
      ((r : ℝ) + 1) * (n : ℝ)^r := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (r + 1), (n : ℝ)^r := by
        apply Finset.sum_le_sum
        intro i hi
        exact (by exact_mod_cast Nat.choose_le_pow n i : (n.choose i : ℝ) ≤ (n : ℝ)^i).trans
          (pow_le_pow_right₀ hn₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ = _ := by simp
  have hTwo : (2 : ℝ)^n ≤ Real.exp n := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp (1 : ℝ) using 1
      norm_num
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h n
  have hLog' : 2 ≤ ρ * Real.log n / 4 := by
    change 8 / ρ ≤ Real.log n at hlog
    have h := (div_le_iff₀ hρ).mp hlog
    linarith
  have hExponent : (n : ℝ) + -(ρ * (n : ℝ)^2 / 2) * macroCutTime n ≤ -(n : ℝ) := by
    have hEq : -(ρ * (n : ℝ)^2 / 2) * macroCutTime n =
        -(ρ * Real.log n / 4) * (n : ℝ) := by
      unfold macroCutTime
      field_simp [hn₀.ne']
      ring
    rw [hEq]
    have h := mul_le_mul_of_nonneg_right hLog' hn₀.le
    linarith
  calc
    _ ≤ Real.exp n * (((r : ℝ) + 1) * (n : ℝ)^r) *
        Real.exp (-(ρ * (n : ℝ)^2 / 2) * macroCutTime n) := by
      gcongr
    _ = (((r : ℝ) + 1) * (n : ℝ)^r) *
        Real.exp ((n : ℝ) + -(ρ * (n : ℝ)^2 / 2) * macroCutTime n) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)


end D5.S3.Combinatorics.Graph.Graphon

end

section

/-! Average the fixed-host bound when the host is sampled before thinning. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sample one independent Bernoulli retention decision for each pair. -/
noncomputable def priorityCutLaw {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    Measure (ArrivalSample V) :=
  fixedTypeLaw (fun _ => ⟨1, by simp⟩) hp le_rfl hp₁

/-- The host is read from the first sample. The second sample thins its edges. -/
def sampledHostMacroCutEvent (γ : ℝ) (r : ℕ) : Set (ArrivalSample V × ArrivalSample V) :=
  {s | s.2 ∈ macroCutEvent (cutGraph pairStatus 1 s.1) pairStatus γ r}

/-- For any law of the host sample, averaged obstruction probability is
bounded by the bad-host probability plus the uniform fixed-host bound. In
particular the host sample may have the fixed-type law at time one. -/
theorem sampledHost_macroCut_prob_le (ν : Measure (ArrivalSample V)) [IsProbabilityMeasure ν]
    {γ ρ p : ℝ} (r : ℕ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (ν.prod (priorityCutLaw hp hp₁)).real (sampledHostMacroCutEvent γ r) ≤
      ν.real {s | ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ} +
        2 ^ Fintype.card V * (∑ i ∈ Finset.range (r + 1), ((Fintype.card V).choose i : ℝ)) *
          Real.exp (-(ρ * (Fintype.card V : ℝ)^2 - r * (Fintype.card V : ℝ)) * p) := by
  classical
  let μ : Measure (ArrivalSample V) := priorityCutLaw hp hp₁
  let : IsProbabilityMeasure μ := fixedTypeLaw_isProbabilityMeasure _ hp le_rfl hp₁
  let bad : Set (ArrivalSample V) := {s | ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}
  let n := Fintype.card V
  let b : ℝ := 2 ^ n * (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) *
    Real.exp (-(ρ * (n : ℝ)^2 - r * (n : ℝ)) * p)
  have hb : 0 ≤ b := by positivity
  have hm : MeasurableSet bad := .of_discrete
  have hSlice (s : ArrivalSample V) :
      μ (Prod.mk s ⁻¹' sampledHostMacroCutEvent γ r) ≤
        bad.indicator (fun _ => (1 : ℝ≥0∞)) s + ENNReal.ofReal b := by
    by_cases hs : s ∈ bad
    · rw [Set.indicator_of_mem hs]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hs, zero_add]
      have hHost : HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ := not_not.mp hs
      have h := macroCutEvent_prob_le (cutGraph pairStatus 1 s) r hHost hp hp₁
        measurable_pairStatus (iIndepFun_pairStatus (fun _ => ⟨1, by simp⟩) hp le_rfl hp₁)
        (fun i j _ => by
          change μ.real (statusEvent pairStatus i j 0) = p
          simpa [μ, priorityCutLaw] using
            fixedTypeLaw_early_prob (fun _ => ⟨1, by simp⟩) hp le_rfl hp₁ i j)
      let E := macroCutEvent (cutGraph pairStatus 1 s) pairStatus γ r
      change μ E ≤ _
      calc
        _ = ENNReal.ofReal (μ.real E) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have hProd : ν.prod μ (sampledHostMacroCutEvent γ r) ≤ ν bad + ENNReal.ofReal b := by
    rw [Measure.prod_apply MeasurableSet.of_discrete]
    refine (lintegral_mono hSlice).trans_eq ?_
    rw [lintegral_add_left (measurable_const.indicator hm),
      lintegral_indicator_const hm, lintegral_const, measure_univ, one_mul, mul_one]
  change (ν.prod μ).real (sampledHostMacroCutEvent γ r) ≤ ν.real bad + b
  simpa only [Measure.real_def, ENNReal.toReal_add (measure_ne_top ν bad) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν bad, ENNReal.ofReal_ne_top⟩) hProd

/-- Independent thinning preserves the asymptotic exclusion when the sampled
host satisfies the cut-density premise with probability tending to one. -/
theorem sampledHost_macroCut_prob_tendsto_zero
    (ν : (n : ℕ) → Measure (ArrivalSample (Fin n)))
    (hν : ∀ n, IsProbabilityMeasure (ν n)) {γ ρ : ℝ} (r : ℕ) (hρ : 0 < ρ)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hp₁ : ∀ n, p n ≤ 1)
    (hTime : ∀ᶠ n in atTop, macroCutTime n ≤ p n)
    (hBad : Tendsto (fun n => (ν n).real {s |
      ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}) atTop (𝓝 0)) :
    Tendsto (fun n => ((ν n).prod (priorityCutLaw (hp n) (hp₁ n))).real
      (sampledHostMacroCutEvent γ r)) atTop (𝓝 0) := by
  have hDecay := hBad.add (tendsto_macroCut_bound_zero r hρ)
  rw [zero_add] at hDecay
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hDecay
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hTime, hNat.eventually_ge_atTop (2 * (r : ℝ) / ρ)] with n hnTime hnLarge
  let : IsProbabilityMeasure (ν n) := hν n
  have h := sampledHost_macroCut_prob_le (ν n) (γ := γ) (ρ := ρ) r (hp n) (hp₁ n)
  simp only [Fintype.card_fin] at h
  refine h.trans (add_le_add_right ?_ _)
  have hDelete : (r : ℝ) * (n : ℝ) ≤ ρ * (n : ℝ)^2 / 2 := by
    have hSize := (div_le_iff₀ hρ).mp hnLarge
    nlinarith only [mul_le_mul_of_nonneg_right hSize (Nat.cast_nonneg n)]
  have hHalf : 0 ≤ ρ * (n : ℝ)^2 / 2 := by positivity
  have hMargin : -(ρ * (n : ℝ)^2 - r * (n : ℝ)) ≤ -(ρ * (n : ℝ)^2 / 2) := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hMargin (hp n)).trans
    (mul_le_mul_of_nonpos_left hnTime (neg_nonpos.mpr hHalf)))


end D5.S3.Combinatorics.Graph.Graphon

end
