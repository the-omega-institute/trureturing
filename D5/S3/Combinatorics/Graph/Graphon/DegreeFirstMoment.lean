/- GID: D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Graphon degree tails control finite expected low-degree counts. -/

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import D5.S3.Combinatorics.Graph.Graphon.PairArrivals
import Mathlib.MeasureTheory.Integral.Pi

/-! Graphon degree tails control finite expected low-degree counts. -/

section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace D5.S3.Analytic.Probability.DegreeTailLaplace

/-- The degree-tail Laplace estimate at moment zero from arXiv:2611.33540v1,
Lemma 3.1. The tail uses the real-valued measure of the closed sublevel set
and is compared with the identity as the threshold tends to zero from above. -/
theorem tendsto_mul_integral_exp_neg_degree_of_tail_isLittleO
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {d : α → ℝ} (hd : Measurable d) (hd_range : ∀ x, d x ∈ Icc (0 : ℝ) 1)
    (htail : (fun t : ℝ => μ.real {x | d x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    Tendsto (fun C : ℝ => C * ∫ x, Real.exp (-C * d x) ∂μ) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun t => μ.real {x | d x ≤ t}
  have hF_nonneg (t : ℝ) : 0 ≤ F t := measureReal_nonneg
  have hF_measurable : Measurable F := by
    apply Monotone.measurable
    intro a b hab
    exact measureReal_mono (fun x hx => (show d x ≤ a from hx).trans hab)

  -- The local small-o bound extends to all positive thresholds since F ≤ 1.
  obtain ⟨δ, hδ, hlocal⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Asymptotics.isLittleO_iff.mp htail (c := 1) one_pos)
  let K := max 1 δ⁻¹
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hF_bound (t : ℝ) (ht : 0 < t) : F t ≤ K * t := by
    by_cases h : t < δ
    · have hb : ‖F t‖ ≤ 1 * ‖t‖ := hlocal ⟨ht, h⟩
      rw [Real.norm_of_nonneg (hF_nonneg t), Real.norm_of_nonneg ht.le] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
    · calc
        F t ≤ 1 := measureReal_le_one
        _ = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ K * t := mul_le_mul (le_max_right _ _) (le_of_not_gt h) hδ.le hK

  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let integrand (C u : ℝ) := C * F (u / C) * Real.exp (-u)
  -- Integrating the exponential above each scaled degree gives the layer-cake identity.
  have hlaplace (C : ℝ) (hC : 0 < C) :
      (∫ x, Real.exp (-C * d x) ∂μ) = ∫ u, F (u / C) * Real.exp (-u) ∂ν := by
    let kernel (x : α) (u : ℝ) :=
      (Ici (C * d x)).indicator (fun v => Real.exp (-v)) u
    have hkernel : Integrable (Function.uncurry kernel) (μ.prod ν) := by
      have hexp : Integrable (fun z : α × ℝ => Real.exp (-z.2)) (μ.prod ν) :=
        (integrableOn_exp_neg_Ioi 0).comp_snd μ
      have hs : MeasurableSet {z : α × ℝ | C * d z.1 ≤ z.2} :=
        measurableSet_le (measurable_const.mul (hd.comp measurable_fst)) measurable_snd
      exact hexp.indicator hs
    have hinner (x : α) :
        (∫ u, kernel x u ∂ν) = Real.exp (-C * d x) := by
      have hdegree := mul_nonneg hC.le (hd_range x).1
      change (∫ u, (Ici (C * d x)).indicator (fun v => Real.exp (-v)) u ∂ν) = _
      rw [integral_indicator measurableSet_Ici]
      change (∫ u, Real.exp (-u) ∂(volume.restrict (Ioi 0)).restrict (Ici (C * d x))) = _
      rw [restrict_Ioi_eq_restrict_Ici, Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hdegree),
        integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi, neg_mul]
    have houter (u : ℝ) :
        (∫ x, kernel x u ∂μ) = F (u / C) * Real.exp (-u) := by
      have heq : (fun x => kernel x u) =
          {x | d x ≤ u / C}.indicator (fun _ => Real.exp (-u)) := by
        funext x
        have hmem : u ∈ Ici (C * d x) ↔ x ∈ {x | d x ≤ u / C} := by
          change C * d x ≤ u ↔ d x ≤ u / C
          rw [le_div_iff₀ hC, mul_comm C]
        simp only [kernel, indicator, hmem]
      rw [heq, integral_indicator_const _ (measurableSet_le hd measurable_const)]
      rfl
    simp_rw [← hinner]
    rw [integral_integral_swap hkernel]
    simp_rw [houter]

  have hratio : Tendsto (fun t : ℝ => F t / t) (𝓝[>] 0) (𝓝 0) := by
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).mp htail
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun h => (ht.ne' h).elim
  have hdom : Integrable (fun u : ℝ => K * (u * Real.exp (-u))) ν := by
    have hbase : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, mul_comm] using
        (Real.GammaIntegral_convergent (s := 2) (by norm_num))
    exact hbase.const_mul K
  have hlim : Tendsto (fun C => ∫ u, integrand C u ∂ν) atTop (𝓝 0) := by
    suffices Tendsto (fun C => ∫ u, integrand C u ∂ν) atTop
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) by simpa using this
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun C =>
        ((measurable_const.mul (hF_measurable.comp (measurable_id.div_const C))).mul
          (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hC
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
      have hCu := hF_bound (u / C) (div_pos hu hC)
      change ‖C * F (u / C) * Real.exp (-u)‖ ≤ _
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hC.le (hF_nonneg _)) (Real.exp_pos _).le)]
      calc
        C * F (u / C) * Real.exp (-u) ≤ C * (K * (u / C)) * Real.exp (-u) := by
          gcongr
        _ = K * (u * Real.exp (-u)) := by field_simp
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
      have huC : Tendsto (fun C : ℝ => u / C) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul u
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hC
          exact div_pos hu hC
      have h := ((hratio.comp huC).const_mul u).mul_const (Real.exp (-u))
      rw [mul_zero, zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hC
      change u * (F (u / C) / (u / C)) * Real.exp (-u) = integrand C u
      dsimp [integrand]
      field_simp
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hC
  rw [hlaplace C hC, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp [integrand, mul_assoc])

end D5.S3.Analytic.Probability.DegreeTailLaplace

end

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X : Type*} [MeasurableSpace X]

/-- The graphon degree evaluated against the type measure. -/
noncomputable def typeDegree (μ : Measure X) (W : X → X → Icc (0 : ℝ) 1) (x : X) : ℝ :=
  ∫ y, (W x y : ℝ) ∂μ

variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (W : X → X → Icc (0 : ℝ) 1)
variable (hSym : ∀ x y, W x y = W y x)
variable (hW : Measurable (Function.uncurry W))

include hW in
theorem measurable_typeDegree : Measurable (typeDegree μ W) :=
  ((measurable_subtype_coe.comp hW).stronglyMeasurable.integral_prod_right').measurable

include hW in
theorem integrable_weight (x : X) : Integrable (fun y => (W x y : ℝ)) μ := by
  apply integrable_of_le_of_le (g₁ := 0) (g₂ := 1)
  · exact (measurable_subtype_coe.comp (hW.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => (W x y).property.1
  · exact Eventually.of_forall fun y => (W x y).property.2
  · exact integrable_zero _ _ _
  · exact integrable_const _

include hW in
theorem typeDegree_mem (x : X) : typeDegree μ W x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun y => (W x y).property.1
  · simpa [typeDegree] using integral_mono (integrable_weight μ W hW x) (integrable_const (1 : ℝ))
      (fun y => (W x y).property.2)

variable {V : Type*} [Fintype V]

/-- The one-cut law is the two-cut law with both cuts at the same time. -/
noncomputable def oneCutLaw (W : X → X → Icc (0 : ℝ) 1)
    (hSym : ∀ x y, W x y = W y x) (types : V → X) (q : Icc (0 : ℝ) 1) :
    Measure (ArrivalSample V) :=
  fixedTypeLaw (fixedTypeWeights W hSym types) q.property.1 le_rfl q.property.2

instance (types : V → X) (q : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (oneCutLaw W hSym types q) := by
  unfold oneCutLaw
  infer_instance

/-- The low-degree probability at fixed types. -/
noncomputable def degreeLowProb (types : V → X) (r : ℕ) (i : V) (q : Icc (0 : ℝ) 1) : ℝ :=
  (oneCutLaw W hSym types q).real (lowEvent pairStatus r i)

/-- Expected low-degree count at fixed types. -/
noncomputable def degreeLowMean (types : V → X) (r : ℕ) (q : Icc (0 : ℝ) 1) : ℝ :=
  ∑ i, degreeLowProb W hSym types r i q

/-- Expected low-degree count after averaging over the independent types. -/
noncomputable def averagedLowMean (V : Type*) [Fintype V] (r : ℕ) (q : Icc (0 : ℝ) 1) : ℝ :=
  ∫ types : V → X, degreeLowMean W hSym types r q ∂(Measure.pi fun _ => μ)

private theorem incidentPair_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (fun j : Fin n => s(i, i.succAbove j)) := by
  intro j k h
  apply i.succAbove_right_injective
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

private theorem degree_eq_sum {n : ℕ} (i : Fin (n + 1)) (ω : ArrivalSample (Fin (n + 1))) :
    ((cutGraph pairStatus 1 ω).neighborSet i).ncard =
    ∑ j : Fin n, if pairStatus s(i, i.succAbove j) ω = 0 then 1 else 0 := by
  let S : Set (Fin n) := {j | pairStatus s(i, i.succAbove j) ω = 0}
  have hImage : i.succAbove '' S = (cutGraph pairStatus 1 ω).neighborSet i := by
    ext k
    rw [SimpleGraph.mem_neighborSet, cutGraph_adj]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by have h : pairStatus s(i, i.succAbove j) ω = 0 := hj; omega,
        (Fin.succAbove_ne _ _).symm⟩
    · rintro ⟨hk, hne⟩
      obtain ⟨j, rfl⟩ := (Fin.range_succAbove i).superset (show k ∈ {i}ᶜ from hne.symm)
      exact ⟨j, by change pairStatus s(i, i.succAbove j) ω = 0; omega, rfl⟩
  rw [← hImage, Set.ncard_image_of_injective _ i.succAbove_right_injective,
    Set.ncard_eq_toFinset_card']
  have hFin : S.toFinset = Finset.univ.filter (fun j => pairStatus s(i, i.succAbove j) ω = 0) := by
    ext j
    simp [S]
  rw [hFin]
  exact (Finset.sum_boole (fun j : Fin n => pairStatus s(i, i.succAbove j) ω = 0)
    Finset.univ).symm

omit [MeasurableSpace X] in
/-- At fixed types, the multivariate transform of the incident edge indicators
factors into a product of Bernoulli transforms. -/
theorem integral_incident_test_fixed {n : ℕ} (i : Fin (n + 1)) (types : Fin (n + 1) → X)
    (q : Icc (0 : ℝ) 1) (a b : Fin n → ℝ) :
    (∫ ω, ∏ j : Fin n, (if pairStatus s(i, i.succAbove j) ω = 0 then a j else b j)
      ∂(oneCutLaw W hSym types q)) =
      ∏ j : Fin n, (b j + (a j - b j) * ((q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ))) := by
  let ν := oneCutLaw W hSym types q
  let Y (j : Fin n) (ω : ArrivalSample (Fin (n + 1))) := pairStatus s(i, i.succAbove j) ω
  let f (j : Fin n) (k : Fin 3) := if k = 0 then a j else b j
  have hInd : iIndepFun Y ν :=
    (iIndepFun_pairStatus (fixedTypeWeights W hSym types) q.property.1 le_rfl q.property.2).precomp
      (incidentPair_injective i)
  have hMeas (j : Fin n) : Measurable (Y j) := measurable_pairStatus _
  change (∫ ω, ∏ j, f j (Y j ω) ∂ν) = _
  rw [show (∫ ω, ∏ j, f j (Y j ω) ∂ν) = ∏ j, ∫ ω, f j (Y j ω) ∂ν by
    simpa only [Function.comp_apply] using
      (hInd.comp f (fun _ => .of_discrete)).integral_fun_prod_eq_prod_integral
        (fun j => ((Measurable.of_discrete : Measurable (f j)).comp (hMeas j)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : MeasurableSet (statusEvent pairStatus i (i.succAbove j) 0) :=
    (measurableSet_singleton _).preimage (hMeas j)
  have hRep : (fun ω => f j (Y j ω)) = fun ω =>
      b j + (statusEvent pairStatus i (i.succAbove j) 0).indicator (fun _ => a j - b j) ω := by
    funext ω
    by_cases h : Y j ω = 0
    · simp [f, Y, statusEvent, show pairStatus s(i, i.succAbove j) ω = 0 from h]
    · simp [f, Y, statusEvent, show pairStatus s(i, i.succAbove j) ω ≠ 0 from h]
  rw [hRep, integral_add (integrable_const _) ((integrable_const _).indicator he),
    integral_const, integral_indicator_const _ he]
  simp only [probReal_univ, smul_eq_mul, ν, oneCutLaw,
    fixedTypeLaw_early_prob, fixedTypeWeights_mk]
  ring

/-- An exact pattern of incident edges, indexed by all vertices other than `i`. -/
def incidentPattern {n : ℕ} (i : Fin (n + 1)) (z : Fin n → Bool) :
    Set (ArrivalSample (Fin (n + 1))) :=
  {ω | ∀ j, (pairStatus s(i, i.succAbove j) ω = 0) ↔ z j = true}

private theorem incidentPattern_measurable {n : ℕ} (i : Fin (n + 1)) (z : Fin n → Bool) :
    MeasurableSet (incidentPattern i z) :=
  .of_discrete

private theorem incidentPattern_indicator {n : ℕ} (i : Fin (n + 1)) (z : Fin n → Bool)
    (ω : ArrivalSample (Fin (n + 1))) :
    (incidentPattern i z).indicator (1 : ArrivalSample (Fin (n + 1)) → ℝ) ω =
    ∏ j : Fin n, (if pairStatus s(i, i.succAbove j) ω = 0
      then (if z j then 1 else 0) else (if z j then 0 else 1)) := by
  classical
  by_cases h : ω ∈ incidentPattern i z
  · rw [indicator_of_mem h, Pi.one_apply]
    have hOne (j : Fin n) : (if pairStatus s(i, i.succAbove j) ω = 0
        then (if z j then (1 : ℝ) else 0) else (if z j then 0 else 1)) = 1 := by
      have hj := h j
      by_cases hz : z j = true
      · simp [hz, hj.mpr hz]
      · have h0 : pairStatus s(i, i.succAbove j) ω ≠ 0 := fun hp => hz (hj.mp hp)
        simp [hz, h0]
    simp_rw [hOne]
    simp
  · rw [indicator_of_notMem h]
    classical
    simp only [incidentPattern, mem_ofPred_eq, not_forall] at h
    obtain ⟨j, hj⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    by_cases hz : z j = true
    · have h0 : pairStatus s(i, i.succAbove j) ω ≠ 0 := fun hp => hj (by simp [hz, hp])
      simp [hz, h0]
    · have h0 : pairStatus s(i, i.succAbove j) ω = 0 := by by_contra hp; exact hj (by simp [hz, hp])
      simp [hz, h0]

omit [MeasurableSpace X] in
theorem fixedType_incident_pattern_prob {n : ℕ} (i : Fin (n + 1)) (types : Fin (n + 1) → X)
    (q : Icc (0 : ℝ) 1) (z : Fin n → Bool) :
    (oneCutLaw W hSym types q).real (incidentPattern i z) =
      ∏ j : Fin n, (if z j then (q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ)
        else 1 - (q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ)) := by
  rw [← integral_indicator_one (incidentPattern_measurable i z)]
  simp_rw [incidentPattern_indicator]
  rw [integral_incident_test_fixed]
  apply Finset.prod_congr rfl
  intro j _
  cases z j <;> simp [sub_eq_add_neg]

private theorem lowEvent_eq_union_patterns {n : ℕ} (i : Fin (n + 1)) (r : ℕ) :
    lowEvent pairStatus r i = ⋃ z ∈ (Finset.univ.filter
      (fun z : Fin n → Bool => (∑ j : Fin n, if z j then 1 else 0) ≤ r)), incidentPattern i z := by
  classical
  ext ω
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((cutGraph pairStatus 1 ω).neighborSet i).ncard ≤ r ↔ _
  rw [degree_eq_sum]
  constructor
  · intro h
    let z (j : Fin n) := decide (pairStatus s(i, i.succAbove j) ω = 0)
    exact ⟨z, by simpa [z] using h, fun j => by simp [z]⟩
  · rintro ⟨z, hr, hz⟩
    simpa only [← hz _] using hr

omit [MeasurableSpace X] in
theorem degreeLowProb_eq_sum {n : ℕ} (i : Fin (n + 1)) (types : Fin (n + 1) → X)
    (r : ℕ) (q : Icc (0 : ℝ) 1) :
    degreeLowProb W hSym types r i q =
      ∑ z ∈ (Finset.univ.filter (fun z : Fin n → Bool => (∑ j : Fin n, if z j then 1 else 0) ≤ r)),
      ∏ j : Fin n, (if z j then (q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ)
        else 1 - (q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ)) := by
  classical
  have hd : Pairwise (fun z z' => Disjoint (incidentPattern i z) (incidentPattern i z')) := by
    intro z z' hne
    refine disjoint_left.mpr fun ω hz hz' => hne (funext fun j => ?_)
    simpa using (hz j).symm.trans (hz' j)
  simp only [degreeLowProb, lowEvent_eq_union_patterns i r]
  rw [measureReal_biUnion_finset (fun _ _ _ _ hne => hd hne)
    (fun z _ => incidentPattern_measurable i z)]
  · exact Finset.sum_congr rfl (fun z _ => fixedType_incident_pattern_prob W hSym i types q z)

include hW in
theorem measurable_degreeLowProb {n : ℕ} (r : ℕ) (i : Fin (n + 1))
    {q : (Fin (n + 1) → X) → Icc (0 : ℝ) 1} (hq : Measurable q) :
    Measurable (fun types => degreeLowProb W hSym types r i (q types)) := by
  classical
  simp_rw [degreeLowProb_eq_sum]
  apply Finset.measurable_sum _ fun z _ => Finset.measurable_prod _ fun j _ => ?_
  have hEval : Measurable (fun types : Fin (n + 1) → X => (types i, types (i.succAbove j))) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove j))
  have hWeight : Measurable (fun types : Fin (n + 1) → X =>
      (W (types i) (types (i.succAbove j)) : ℝ)) := measurable_subtype_coe.comp (hW.comp hEval)
  have hProd : Measurable (fun types => (q types : ℝ) *
      (W (types i) (types (i.succAbove j)) : ℝ)) := (measurable_subtype_coe.comp hq).mul hWeight
  split_ifs
  · exact hProd
  · exact measurable_const.sub hProd

omit [MeasurableSpace X] in
theorem continuous_degreeLowProb {n : ℕ} (types : Fin (n + 1) → X) (r : ℕ) (i : Fin (n + 1)) :
    Continuous (fun q => degreeLowProb W hSym types r i q) := by
  classical
  simp_rw [degreeLowProb_eq_sum]
  apply continuous_finsetSum _ fun z _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · exact continuous_subtype_val.mul continuous_const
  · exact continuous_const.sub (continuous_subtype_val.mul continuous_const)

include hW in
theorem integrable_degreeLowProb {n : ℕ} (r : ℕ) (i : Fin (n + 1)) (q : Icc (0 : ℝ) 1) :
    Integrable (fun types => degreeLowProb W hSym types r i q) (Measure.pi fun _ => μ) :=
  integrable_of_le_of_le (measurable_degreeLowProb W hSym hW r i measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun _ => measureReal_le_one) (integrable_const 0) (integrable_const 1)

omit [MeasurableSpace X] in
private theorem lowProb_le_moment {n : ℕ} (i : Fin (n + 1)) (types : Fin (n + 1) → X)
    (r : ℕ) (q : Icc (0 : ℝ) 1) :
    degreeLowProb W hSym types r i q ≤
      2 ^ r * ∏ j : Fin n, (1 - (q : ℝ) * (W (types i) (types (i.succAbove j)) : ℝ) / 2) := by
  classical
  let ν := oneCutLaw W hSym types q
  let D (ω : ArrivalSample (Fin (n + 1))) := ((cutGraph pairStatus 1 ω).neighborSet i).ncard
  have hMoment (ω : ArrivalSample (Fin (n + 1))) :
      (1 / 2 : ℝ) ^ D ω =
        ∏ j : Fin n, (if pairStatus s(i, i.succAbove j) ω = 0 then 1 / 2 else 1) := by
    rw [show D ω = _ from degree_eq_sum _ _, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> simp)
  have hBound (ω : ArrivalSample (Fin (n + 1))) :
      (lowEvent pairStatus r i).indicator (1 : ArrivalSample (Fin (n + 1)) → ℝ) ω ≤
        (2 : ℝ)^r * (1 / 2 : ℝ)^D ω := by
    by_cases h : ω ∈ lowEvent pairStatus r i
    · rw [indicator_of_mem h, Pi.one_apply]
      have hmono := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (show D ω ≤ r from h)
      calc
        1 = (2 : ℝ)^r * (1 / 2 : ℝ)^r := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
    · rw [indicator_of_notMem h]
      positivity
  change ν.real (lowEvent pairStatus r i) ≤ _
  rw [← integral_indicator_one (measurableSet_lowEvent pairStatus measurable_pairStatus r i)]
  calc
    _ ≤ ∫ ω, (2 : ℝ)^r * (1 / 2 : ℝ)^D ω ∂ν :=
      integral_mono ((integrable_const _).indicator (measurableSet_lowEvent
        pairStatus measurable_pairStatus r i)) Integrable.of_finite hBound
    _ = _ := by
      rw [integral_const_mul]
      simp_rw [hMoment]
      rw [integral_incident_test_fixed]
      exact congrArg (fun v : ℝ => 2 ^ r * v) (Finset.prod_congr rfl (fun j _ => by ring))

include hW in
theorem degreeLowProb_given_type_le_exp {n : ℕ} (i : Fin (n + 1)) (x : X)
    (r : ℕ) (q : Icc (0 : ℝ) 1) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    (∫ ys : Fin n → X, degreeLowProb W hSym (e.symm (x, ys)) r i q ∂(Measure.pi fun _ => μ)) ≤
      2 ^ r * Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
  let ν : Measure (Fin n → X) := Measure.pi fun _ => μ
  let f (y : X) : ℝ := 1 - (q : ℝ) * (W x y : ℝ) / 2
  have harg : Measurable (fun ys : Fin n → X => e.symm (x, ys)) :=
    e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hleft : Integrable (fun ys : Fin n → X =>
      degreeLowProb W hSym (e.symm (x, ys)) r i q) ν :=
    integrable_of_le_of_le ((measurable_degreeLowProb W hSym hW r i measurable_const).comp harg).aestronglyMeasurable
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun _ => measureReal_le_one)
      (integrable_const 0) (integrable_const 1)
  have hf : Integrable f μ := (integrable_const _).sub
    (((integrable_weight μ W hW x).const_mul (q : ℝ)).div_const 2)
  have hif : (∫ y, f y ∂μ) = 1 - (q : ℝ) * typeDegree μ W x / 2 := by
    rw [show f = fun y => (1 : ℝ) - (q : ℝ) * (W x y : ℝ) / 2 from rfl,
      integral_sub (integrable_const _) (((integrable_weight μ W hW x).const_mul (q : ℝ)).div_const 2),
      integral_div, integral_const_mul, integral_const]
    simp [typeDegree]
  have hq : 0 ≤ (q : ℝ) * typeDegree μ W x ∧ (q : ℝ) * typeDegree μ W x ≤ 1 :=
    ⟨mul_nonneg q.property.1 (typeDegree_mem μ W hW x).1,
     (mul_le_of_le_one_right q.property.1 (typeDegree_mem μ W hW x).2).trans q.property.2⟩
  change (∫ ys, degreeLowProb W hSym (e.symm (x, ys)) r i q ∂ν) ≤ _
  calc
    _ ≤ ∫ ys : Fin n → X, 2 ^ r * ∏ j, f (ys j) ∂ν := by
      apply integral_mono hleft ((Integrable.fintype_prod (fun _ : Fin n => hf)).const_mul _)
      intro ys
      simpa only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, f] using
        lowProb_le_moment W hSym i (e.symm (x, ys)) r q
    _ = 2 ^ r * (1 - (q : ℝ) * typeDegree μ W x / 2)^n := by
      rw [integral_const_mul, integral_fintype_prod_eq_pow, hif, Fintype.card_fin]
    _ ≤ _ := by
      have h := Real.add_one_le_exp (-((q : ℝ) * typeDegree μ W x / 2))
      rw [← show (Real.exp (-((q : ℝ) * typeDegree μ W x / 2))) ^ n =
          Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) by rw [← Real.exp_nat_mul]; ring_nf]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hq.2]) ?_ _) (by positivity)
      linarith

include hW in
theorem averagedLowProb_le_laplace {n : ℕ} (r : ℕ) (q : Icc (0 : ℝ) 1) (i : Fin (n + 1)) :
    (∫ types : Fin (n + 1) → X, degreeLowProb W hSym types r i q ∂(Measure.pi fun _ => μ)) ≤
      2 ^ r * ∫ x, Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  let ν : Measure (Fin n → X) := Measure.pi fun _ => μ
  let f (z : X × (Fin n → X)) := degreeLowProb W hSym (e.symm z) r i q
  have hf : Integrable f (μ.prod ν) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (integrable_degreeLowProb μ W hSym hW r i q)
  rw [← he.symm.integral_comp']
  change (∫ z, f z ∂(μ.prod ν)) ≤ _
  rw [integral_prod f hf, ← integral_const_mul]
  refine integral_mono hf.integral_prod_left ?_ (fun x => degreeLowProb_given_type_le_exp μ W hSym hW i x r q)
  apply integrable_of_le_of_le (g₁ := 0) (g₂ := fun _ => (2 : ℝ)^r)
  · exact (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_typeDegree μ W hW)))).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by positivity
  · refine Eventually.of_forall fun x => mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) q.property.1) (by norm_num))
      (typeDegree_mem μ W hW x).1
  · exact integrable_const 0
  · exact integrable_const _

omit [IsProbabilityMeasure μ] in
theorem averagedLowMean_nonneg (V : Type*) [Fintype V] (r : ℕ) (q : Icc (0 : ℝ) 1) :
    0 ≤ averagedLowMean μ W hSym V r q :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg

include hW in
theorem averagedLowMean_le_laplace (n r : ℕ) (q : Icc (0 : ℝ) 1) :
    averagedLowMean μ W hSym (Fin (n + 1)) r q ≤
      (n + 1 : ℝ) * (2 ^ r * ∫ x, Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) ∂μ) := by
  unfold averagedLowMean degreeLowMean
  rw [integral_finsetSum]
  · calc
      _ ≤ ∑ _ : Fin (n + 1), (2 ^ r * ∫ x, Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) ∂μ) :=
        Finset.sum_le_sum fun i _ => averagedLowProb_le_laplace μ W hSym hW r q i
      _ = _ := by simp [nsmul_eq_mul]
  · exact fun i _ => integrable_degreeLowProb μ W hSym hW r i q

include hW in
private theorem tendsto_degree_laplace_envelope (r : ℕ) (q : Icc (0 : ℝ) 1) (hq : 0 < (q : ℝ))
    (htail : (fun t : ℝ => μ.real {x | typeDegree μ W x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) *
      (2 ^ r * ∫ x, Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) ∂μ)) atTop (𝓝 0) := by
  let C (n : ℕ) : ℝ := (n : ℝ) * (q / 2)
  have hC : Tendsto C atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h := ((D5.S3.Analytic.Probability.DegreeTailLaplace.tendsto_mul_integral_exp_neg_degree_of_tail_isLittleO μ
    (measurable_typeDegree μ W hW) (typeDegree_mem μ W hW) htail).comp hC).const_mul (4 * 2^r / (q : ℝ))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le))) ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : (∫ x, Real.exp (-(n : ℝ) * q / 2 * typeDegree μ W x) ∂μ) =
      ∫ x, Real.exp (-C n * typeDegree μ W x) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [C]; ring_nf
  change (_ : ℝ) ≤ (4 * 2^r / (q : ℝ)) * (C n * ∫ x, Real.exp (-C n * typeDegree μ W x) ∂μ)
  rw [hExp]
  have hEq : (4 * 2^r / (q : ℝ)) * C n = (2 * n : ℝ) * 2^r := by
    dsimp [C]
    field_simp
    ring
  rw [← mul_assoc (4 * 2^r / (q : ℝ)), hEq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity)
    (integral_nonneg fun _ => (Real.exp_pos _).le))

include hW in
/-- The unconditional first moment of low degree tends to zero at every fixed positive cut. -/
theorem tendsto_averagedLowMean (r : ℕ) (q : Icc (0 : ℝ) 1) (hq : 0 < (q : ℝ))
    (htail : (fun t : ℝ => μ.real {x | typeDegree μ W x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    Tendsto (fun n : ℕ => averagedLowMean μ W hSym (Fin (n + 1)) r q) atTop (𝓝 0) :=
  squeeze_zero (fun n => averagedLowMean_nonneg μ W hSym (Fin (n + 1)) r q)
    (fun n => averagedLowMean_le_laplace μ W hSym hW n r q)
    (tendsto_degree_laplace_envelope μ W hW r q hq htail)

theorem incidentPattern_all_false_subset_lowEvent {n : ℕ} (i : Fin (n + 1)) (r : ℕ) :
    incidentPattern i (fun _ => false) ⊆ lowEvent pairStatus r i := by
  intro ω h
  change ((cutGraph pairStatus 1 ω).neighborSet i).ncard ≤ r
  rw [degree_eq_sum]
  have h0 (j : Fin n) : pairStatus s(i, i.succAbove j) ω ≠ 0 := by
    intro hj
    exact Bool.false_ne_true ((h j).mp hj)
  simp [h0]

end D5.S3.Combinatorics.Graph.Graphon

end
