/- GID: D5/S3/Combinatorics/Graph/Graphon/HittingWindow
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/HittingWindow
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Window marginals and sorted prefixes turn uniform deletion cut bounds into common hitting. -/

import D5.S3.Combinatorics.Graph.Graphon.IntermediateCuts
import D5.S3.Combinatorics.Graph.Graphon.SmallCuts
import D5.S3.Combinatorics.Graph.Graphon.MacroscopicCuts
import Mathlib.Algebra.Order.Floor.Semiring
import D5.S3.Combinatorics.Graph.Graphon.DegreeWindow
import D5.S3.Combinatorics.Graph.Graphon.SampledHostCuts

/-! Window marginals and sorted prefixes turn uniform deletion cut bounds into common hitting. -/

section

open MeasureTheory Filter Set
open scoped BigOperators Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

variable {n : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Types and the two cut statuses are read from the same outcome. -/
structure EndpointWindow (n : ℕ) (X Ω : Type*) [MeasurableSpace X] [MeasurableSpace Ω] where
  sample : Ω → (Fin n → X) × ArrivalSample (Fin n)
  measurable_sample : Measurable sample
  p : (Fin n → X) → ℝ
  measurable_p : Measurable p
  q : I
  p_nonneg : ∀ x, 0 ≤ p x
  p_le_q : ∀ x, p x ≤ q

namespace EndpointWindow

variable (C : EndpointWindow n X Ω)

def early (ω : Ω) : SimpleGraph (Fin n) := cutGraph pairStatus 1 (C.sample ω).2

def late (ω : Ω) : SimpleGraph (Fin n) := cutGraph pairStatus 2 (C.sample ω).2

variable (W : X → X → I) (hSym : ∀ x y, W x y = W y x)

noncomputable def sliceLaw (x : Fin n → X) : Measure (ArrivalSample (Fin n)) :=
  fixedTypeLaw (fixedTypeWeights W hSym x) (C.p_nonneg x) (C.p_le_q x) C.q.property.2

instance (x : Fin n → X) : IsProbabilityMeasure (C.sliceLaw W hSym x) :=
  fixedTypeLaw_isProbabilityMeasure _ _ _ _

/-- The common law integrates the adaptive two-cut sections over i.i.d. types. -/
def HasWindowSections (μ : Measure Ω) (ν : Measure X) : Prop :=
  ∀ S : Set ((Fin n → X) × ArrivalSample (Fin n)), MeasurableSet S →
    μ.real (C.sample ⁻¹' S) =
      ∫ x, (C.sliceLaw W hSym x).real (Prod.mk x ⁻¹' S) ∂(Measure.pi fun _ => ν)

end EndpointWindow

/-- A connected side of size between two and half the vertices violates the deletion test. -/
def connectedCutFailure (G : Ω → SimpleGraph (Fin n)) (r : ℕ) : Set Ω :=
  {ω | ∃ A : Set (Fin n), 2 ≤ A.ncard ∧ A.ncard ≤ n / 2 ∧
    ((G ω).induce A).Connected ∧ ((G ω).externalNeighborSet A).ncard ≤ r}

def connectedSizeEvent (k : Fin 3) (r j : ℕ) : Set (ArrivalSample (Fin n)) :=
  {z | ∃ A : Finset (Fin n), A.card = j ∧
    ((cutGraph pairStatus k z).induce (A : Set (Fin n))).Connected ∧
    (outsideNeighbors (A : Set (Fin n)) (cutGraph pairStatus k z)).ncard ≤ r}

variable (C : EndpointWindow n X Ω)

def smallFailure (r : ℕ) : Set Ω :=
  C.sample ⁻¹' {s | s.2 ∈ smallCutFailure pairStatus r (C.p s.1)}

def intermediateFailure (r j : ℕ) : Set Ω :=
  C.sample ⁻¹' {s | 1 < C.p s.1 * j ∧ s.2 ∈ connectedSizeEvent 1 r j}

def macroscopicFailure (γ : ℝ) (r : ℕ) : Set Ω :=
  {ω | ∃ A : Finset (Fin n), MacroscopicSide γ A ∧
    ((C.early ω).externalNeighborSet (A : Set (Fin n))).ncard ≤ r}

/-- Only intermediate sizes in this finite range can occur. -/
noncomputable def intermediateSizes (n m : ℕ) (γ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc (max 2 m) (n / 2)).filter fun j => (j : ℝ) ≤ γ * n

private theorem mem_intermediateSizes {m j : ℕ} {γ : ℝ} :
    j ∈ intermediateSizes n m γ ↔
      (2 ≤ j ∧ m ≤ j) ∧ j ≤ n / 2 ∧ (j : ℝ) ≤ γ * n := by
  classical
  simp [intermediateSizes, and_assoc]

/-- Classify each failing witness by its size and the adaptive product p times j. -/
theorem connectedCutFailure_subset (r m : ℕ) {γ : ℝ} (hγ : γ ≤ 1 / 2)
    (hCutoff : ∀ j : ℕ, 1 < (C.q : ℝ) * j → m ≤ j) :
    connectedCutFailure C.early r ⊆
      (smallFailure C r ∪ ⋃ j ∈ intermediateSizes n m γ, intermediateFailure C r j) ∪
        macroscopicFailure C γ r := by
  classical
  rintro ω ⟨A, hTwo, hHalf, hConn, hBoundary⟩
  let s := C.sample ω
  by_cases hSmall : C.p s.1 * A.ncard ≤ 1
  · exact Or.inl (Or.inl ⟨A, hTwo, by simpa using hHalf, hSmall, hConn, hBoundary⟩)
  let F := A.toFinset
  have hF : (F : Set (Fin n)) = A := Set.coe_toFinset A
  have hCard : F.card = A.ncard := by rw [← Set.ncard_coe_finset, hF]
  have hEligible : 1 < C.p s.1 * F.card := by simpa only [hCard] using lt_of_not_ge hSmall
  by_cases hMedium : (F.card : ℝ) ≤ γ * n
  · have hm : m ≤ F.card := hCutoff _ (hEligible.trans_le
        (mul_le_mul_of_nonneg_right (C.p_le_q _) (Nat.cast_nonneg _)))
    have hMem : F.card ∈ intermediateSizes n m γ := mem_intermediateSizes.mpr
      ⟨⟨hCard ▸ hTwo, hm⟩, hCard ▸ hHalf, hMedium⟩
    refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨F.card, hMem, hEligible, F, rfl, ?_⟩))
    change ((C.early ω).induce (F : Set (Fin n))).Connected ∧
      ((C.early ω).externalNeighborSet (F : Set (Fin n))).ncard ≤ r
    rw [hF]
    exact ⟨hConn, hBoundary⟩
  · refine Or.inr ⟨F, ⟨?_, ?_⟩, by rwa [hF]⟩
    · simpa using le_of_lt (lt_of_not_ge hMedium)
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
      have hn : F.card ≤ n := by omega
      have hHalf' : (2 : ℝ) * F.card ≤ n := by
        exact_mod_cast (show 2 * F.card ≤ n by omega)
      rw [Nat.cast_sub hn]
      have hγn := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg n)
      linarith

theorem connectedCutFailure_real_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (r m : ℕ) {γ : ℝ} (hγ : γ ≤ 1 / 2)
    (hCutoff : ∀ j : ℕ, 1 < (C.q : ℝ) * j → m ≤ j) :
    μ.real (connectedCutFailure C.early r) ≤
      μ.real (smallFailure C r) +
        (∑ j ∈ intermediateSizes n m γ, μ.real (intermediateFailure C r j)) +
        μ.real (macroscopicFailure C γ r) := by
  refine (measureReal_mono (connectedCutFailure_subset C r m hγ hCutoff)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
  exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le _ _) _)

variable {ν : Measure X} [IsProbabilityMeasure ν]
variable {W : X → X → I} {hSym : ∀ x y, W x y = W y x}
variable {μ : Measure Ω}

private theorem smallSection_measurable (r : ℕ) :
    MeasurableSet {s : (Fin n → X) × ArrivalSample (Fin n) |
      s.2 ∈ smallCutFailure pairStatus r (C.p s.1)} := by
  classical
  let S (A : Set (Fin n)) : Set ((Fin n → X) × ArrivalSample (Fin n)) :=
    if 2 ≤ A.ncard ∧ A.ncard ≤ n / 2 then
      {x | C.p x * A.ncard ≤ 1} ×ˢ smallCutEvent pairStatus r A else ∅
  have hEq : {s : (Fin n → X) × ArrivalSample (Fin n) |
      s.2 ∈ smallCutFailure pairStatus r (C.p s.1)} = ⋃ A, S A := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, smallCutFailure, Fintype.card_fin]
    exact exists_congr fun A => by by_cases h : 2 ≤ A.ncard ∧ A.ncard ≤ n / 2 <;>
      simp_all [S, and_assoc]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro A
  dsimp [S]
  split_ifs
  · exact (measurableSet_le (C.measurable_p.mul_const _) measurable_const).prod
      MeasurableSet.of_discrete
  · exact MeasurableSet.empty

/-- Average the fixed-type small-cut bound, paying the mass of exceptional types once. -/
theorem smallFailure_real_le (hSections : C.HasWindowSections W hSym μ ν)
    (r : ℕ) (good : Set (Fin n → X)) (hgood : MeasurableSet good) {h : ℝ}
    (hq : (C.q : ℝ) ≤ 1 / 2) (hRatio : Real.exp 3 * (C.q : ℝ) * h ≤ 1 / 2)
    (hMean : ∀ x ∈ good, lowMean pairStatus (C.sliceLaw W hSym x) r ≤ h) :
    μ.real (smallFailure C r) ≤
      (Measure.pi fun _ : Fin n => ν).real goodᶜ + 2 * Real.exp 6 * (C.q : ℝ) * h^2 := by
  classical
  let π := Measure.pi fun _ : Fin n => ν
  let b := 2 * Real.exp 6 * (C.q : ℝ) * h^2
  rw [smallFailure, hSections _ (smallSection_measurable C r)]
  have hb : 0 ≤ b := by
    have := C.q.property.1
    dsimp [b]
    positivity
  have hInt : Integrable (fun x => goodᶜ.indicator (fun _ => (1 : ℝ)) x + b) π :=
    ((integrable_const (1 : ℝ)).indicator hgood.compl).add (integrable_const b)
  calc
    _ ≤ ∫ x, goodᶜ.indicator (fun _ => (1 : ℝ)) x + b ∂π := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        hInt (Eventually.of_forall fun x => ?_)
      change (C.sliceLaw W hSym x).real (smallCutFailure pairStatus r (C.p x)) ≤
        goodᶜ.indicator (fun _ => (1 : ℝ)) x + b
      by_cases hx : x ∈ good
      · rw [Set.indicator_of_notMem (show x ∉ goodᶜ from fun h => h hx), zero_add]
        have hμ : 0 ≤ lowMean pairStatus (C.sliceLaw W hSym x) r :=
          Finset.sum_nonneg fun _ _ => measureReal_nonneg
        have hRatio' : Real.exp 3 * C.p x * lowMean pairStatus (C.sliceLaw W hSym x) r ≤ 1 / 2 :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (C.p_le_q x) (Real.exp_nonneg _))
            (hMean x hx) hμ (mul_nonneg (Real.exp_nonneg _) (C.q.property.1))).trans hRatio
        refine (fixedTypeLaw_smallCutFailure_prob_le (fixedTypeWeights W hSym x) (C.p_nonneg x)
          ((C.p_le_q x).trans hq) (C.p_le_q x) C.q.property.2 r hRatio').trans ?_
        dsimp [b]
        have hPow := pow_le_pow_left₀ hμ (hMean x hx) 2
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (C.p_le_q x) (by positivity)) hPow
          (sq_nonneg _) (mul_nonneg (by positivity) C.q.property.1)
      · rw [Set.indicator_of_mem (show x ∈ goodᶜ from hx)]
        exact measureReal_le_one.trans (le_add_of_nonneg_right hb)
    _ = _ := by
      rw [integral_add ((integrable_const (1 : ℝ)).indicator hgood.compl) (integrable_const b),
        integral_indicator hgood.compl, integral_const, integral_const]
      simp [b, π, Measure.real]

noncomputable def intermediateSliceLaw (j : ℕ) (hj : 0 < j) (x : Fin n → X) :
    Measure (ArrivalSample (Fin n)) :=
  fixedTypeLaw (fixedTypeWeights W hSym x) (p := (j : ℝ)⁻¹) (q := max (j : ℝ)⁻¹ (C.p x))
    (by positivity) (le_max_left _ _)
    (max_le (inv_le_one_of_one_le₀ (by exact_mod_cast hj)) ((C.p_le_q x).trans C.q.property.2))

/-- The early graph has the same conditional marginal as the second cut at
max (1/j) p on the types where p j > 1. Only the size-j event is needed. -/
def HasIntermediateMarginal (r : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : 0 < j) (x : Fin n → X), 1 < C.p x * j →
    (C.sliceLaw W hSym x).real (connectedSizeEvent 1 r j) =
      (intermediateSliceLaw (W := W) (hSym := hSym) C j hj x).real (connectedSizeEvent 2 r j)

theorem intermediateFailure_real_le (hW : Measurable (Function.uncurry W))
    (hSections : C.HasWindowSections W hSym μ ν)
    {r : ℕ} (hMarginal : HasIntermediateMarginal (W := W) (hSym := hSym) C r)
    {j : ℕ} (hj : 0 < j) (hHalf : 2 * j ≤ n) :
    μ.real (intermediateFailure C r j) ≤
      (2 : ℝ)^r * (n.choose j : ℝ) * graphonLaplace ν W (n / (8 * j : ℝ)) ^ j := by
  classical
  rw [intermediateFailure, hSections]
  · calc
      _ = ∫ x : Fin n → X, if 1 < C.p x * j then
        (intermediateSliceLaw (W := W) (hSym := hSym) C j hj x).real (connectedSizeEvent 2 r j)
          else 0 ∂(Measure.pi fun _ => ν) := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : 1 < C.p x * j
        · have hEq : Prod.mk x ⁻¹' {s : (Fin n → X) × ArrivalSample (Fin n) |
              1 < C.p s.1 * j ∧ s.2 ∈ connectedSizeEvent 1 r j} = connectedSizeEvent 1 r j := by
            ext z
            exact and_iff_right hx
          rw [hEq, ite_eq_left hx]
          exact hMarginal j hj x hx
        · simp [hx, Measure.real]
      _ ≤ _ := by
        simpa only [Fintype.card_fin, intermediateSliceLaw, connectedSizeEvent] using
          intermediate_connected_cut_union_bound (ν := ν) hW hSym j r hj
            (by simpa using hHalf) C.p C.measurable_p C.p_le_q C.q.property.2
  · exact (measurableSet_lt measurable_const (C.measurable_p.mul_const _)).prod
      MeasurableSet.of_discrete

/-- The eligibility constraint q j > 1 forces j above the reciprocal cutoff. -/
noncomputable def reciprocalCutoff (q : ℝ) : ℕ := ⌊q⁻¹⌋₊

theorem reciprocalCutoff_le {q : ℝ} (hq : 0 ≤ q) {j : ℕ} (hj : 1 < q * j) :
    reciprocalCutoff q ≤ j := by
  have hq' : 0 < q := lt_of_le_of_ne hq (by rintro rfl; norm_num at hj)
  have hInv : q⁻¹ < (j : ℝ) := by
    rw [← one_div, div_lt_iff₀ hq', mul_comm]
    exact hj
  exact Nat.le_of_lt ((Nat.floor_lt (inv_nonneg.mpr hq)).mpr hInv)

theorem reciprocalCutoff_tendsto_atTop {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (hq₀ : Tendsto q atTop (𝓝 0)) : Tendsto (fun n => reciprocalCutoff (q n)) atTop atTop := by
  have hInv : Tendsto (fun n => (q n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq₀, Eventually.of_forall hq⟩)
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [hInv.eventually_ge_atTop (m : ℝ)] with n hn
  exact Nat.le_floor hn

theorem intermediateGeometric_tendsto_zero (r : ℕ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (2 : ℝ)^r * (1 / 2)^m n / (1 - 1 / 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).comp hm
  simpa only [Function.comp_apply, mul_zero, zero_div] using
    (h.const_mul ((2 : ℝ)^r)).div_const (1 - 1 / 2)

theorem macroCutTime_mem_Icc (n : ℕ) : macroCutTime n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hn : n = 0
  · simp [hn, macroCutTime]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hDen : 0 < (2 : ℝ) * n := by linarith
  refine ⟨div_nonneg (Real.log_nonneg hn') hDen.le, (div_le_iff₀ hDen).mpr ?_⟩
  linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)]

abbrev HostPrioritySample (n : ℕ) := ArrivalSample (Fin n) × ArrivalSample (Fin n)

/-- Read the realized host and the priority indicators at the deterministic lower cut
from the same outcome that carries the adaptive window. -/
structure HasHostPriorityCoupling (μ : Measure Ω)
    (hostLaw : Measure (ArrivalSample (Fin n))) (hostPriority : Ω → HostPrioritySample n) : Prop where
  law : MeasurePreserving hostPriority μ
    (hostLaw.prod (priorityCutLaw (macroCutTime_mem_Icc n).1 (macroCutTime_mem_Icc n).2))
  lower_le_early : ∀ᵐ ω ∂μ,
    thinnedHost (cutGraph pairStatus 1 (hostPriority ω).1) pairStatus (hostPriority ω).2 ≤ C.early ω

theorem macroscopicFailure_real_le [IsProbabilityMeasure μ]
    {hostLaw : Measure (ArrivalSample (Fin n))} [IsProbabilityMeasure hostLaw]
    {hostPriority : Ω → HostPrioritySample n}
    (hHost : HasHostPriorityCoupling C μ hostLaw hostPriority) (γ : ℝ) (r : ℕ) :
    μ.real (macroscopicFailure C γ r) ≤
      (hostLaw.prod (priorityCutLaw (macroCutTime_mem_Icc n).1 (macroCutTime_mem_Icc n).2)).real
        (sampledHostMacroCutEvent γ r) := by
  have hSub : macroscopicFailure C γ r ≤ᵐ[μ] hostPriority ⁻¹' sampledHostMacroCutEvent γ r := by
    filter_upwards [hHost.lower_le_early] with ω hle hω
    obtain ⟨A, hA, hBoundary⟩ := hω
    refine ⟨A, hA, (Set.ncard_le_ncard ?_).trans hBoundary⟩
    rintro v ⟨hv, u, hu, huv⟩
    exact ⟨hv, u, hu, hle huv⟩
  calc
    _ ≤ μ.real (hostPriority ⁻¹' sampledHostMacroCutEvent γ r) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ = _ := by
      simp only [Measure.real, ← hHost.law.map_eq,
        Measure.map_apply hHost.law.measurable MeasurableSet.of_discrete]

/-- Sum the intermediate bounds at every order using the same γ from the degree tail. -/
theorem intermediateFailure_sum_real_le (hW : Measurable (Function.uncurry W))
    (hSections : C.HasWindowSections W hSym μ ν)
    {r : ℕ} (hMarginal : HasIntermediateMarginal (W := W) (hSym := hSym) C r)
    (m : ℕ) {γ : ℝ}
    (hGeom : ∀ (n r m : ℕ) (sizes : Finset ℕ),
      (∀ j ∈ sizes, 0 < j ∧ m ≤ j ∧ (j : ℝ) ≤ γ * n) →
      (∑ j ∈ sizes, (2 : ℝ)^r * (n.choose j : ℝ) *
        graphonLaplace ν W (n / (8 * j : ℝ)) ^ j) ≤ (2 : ℝ)^r * (1 / 2)^m / (1 - 1 / 2)) :
    (∑ j ∈ intermediateSizes n m γ, μ.real (intermediateFailure C r j)) ≤
      (2 : ℝ)^r * (1 / 2)^m / (1 - 1 / 2) := by
  calc
    _ ≤ ∑ j ∈ intermediateSizes n m γ, (2 : ℝ)^r * (n.choose j : ℝ) *
        graphonLaplace ν W (n / (8 * j : ℝ)) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hSize := mem_intermediateSizes.mp hj
      exact intermediateFailure_real_le C hW hSections hMarginal (by omega) (by omega)
    _ ≤ _ := hGeom n r m _ fun j hj => by
      have hSize := mem_intermediateSizes.mp hj
      exact ⟨by omega, hSize.1.2, hSize.2.2⟩

/-- The degree window consists of an early obstruction, a late degree hit, and
the two conditions controlling early low-degree vertices in the bridge. -/
def endpointDegreeWindow (C : EndpointWindow n X Ω) (r : ℕ) : Set Ω :=
  {ω |
    let B := (C.early ω).lowDegreeVertices r
    B.Nonempty ∧ B.ncard < n - r ∧ (C.late ω).lowDegreeVertices r = ∅ ∧
      noNewLowEdges pairStatus r (C.sample ω).2}

/-- Prefix indices and agreement of the two windows with those prefixes. Every index
up to last is valid. The graphs after last play no part in the endpoint event. -/
structure EndpointRanks (n : ℕ) (Ω : Type*) where
  graph : Ω → ℕ → SimpleGraph (Fin n)
  monotone : ∀ ω, Monotone (graph ω)
  last : Ω → ℕ
  earlyRank : Ω → ℕ
  lateRank : Ω → ℕ

def EndpointRanks.Agrees (R : EndpointRanks n Ω) (C : EndpointWindow n X Ω) (ω : Ω) : Prop :=
  R.earlyRank ω ≤ R.lateRank ω ∧ R.lateRank ω ≤ R.last ω ∧
    R.graph ω (R.earlyRank ω) = C.early ω ∧ R.graph ω (R.lateRank ω) = C.late ω

def EndpointRanks.degreeStages (R : EndpointRanks n Ω) (r : ℕ) (ω : Ω) : Set ℕ :=
  {i | i ≤ R.last ω ∧ ∀ v, r + 1 ≤ ((R.graph ω i).neighborSet v).ncard}

def EndpointRanks.connectivityStages (R : EndpointRanks n Ω) (r : ℕ) (ω : Ω) : Set ℕ :=
  {i | i ≤ R.last ω ∧ ∀ T : Set (Fin n), T.ncard ≤ r → ((R.graph ω i).induce Tᶜ).Connected}

/-- Both hitting indices have a common finite witness. -/
def EndpointRanks.coincidentHits (R : EndpointRanks n Ω) (r : ℕ) : Set Ω :=
  {ω | ∃ i, IsLeast (R.degreeStages r ω) i ∧ IsLeast (R.connectivityStages r ω) i}

theorem coincidentHits_of_window (R : EndpointRanks n Ω) (r : ℕ) {ω : Ω}
    (hOrder : r + 1 < n) (hRank : R.Agrees C ω) (hWindow : ω ∈ endpointDegreeWindow C r)
    (hCut : ω ∉ connectedCutFailure C.early r) :
    ω ∈ R.coincidentHits r := by
  classical
  obtain ⟨hEarlyLate, hLateLast, hEarly, hLate⟩ := hRank
  obtain ⟨⟨v, hv⟩, hLow, hLateLow, hNew⟩ := hWindow
  have hLateDegree : R.lateRank ω ∈ R.degreeStages r ω := by
    refine ⟨hLateLast, fun v => ?_⟩
    rw [hLate]
    by_contra! h
    have hv' : v ∈ (C.late ω).lowDegreeVertices r := by
      change ((C.late ω).neighborSet v).ncard ≤ r
      omega
    rw [hLateLow] at hv'
    exact hv'
  have hex : ∃ j, j ∈ R.degreeStages r ω := ⟨R.lateRank ω, hLateDegree⟩
  let i := Nat.find hex
  have hi : i ∈ R.degreeStages r ω := Nat.find_spec hex
  have hHit : IsLeast (R.degreeStages r ω) i := ⟨hi, fun _ hj => Nat.find_min' hex hj⟩
  have hiLate := hHit.2 hLateDegree
  have hiEarly : R.earlyRank ω < i := by
    by_contra! h
    have hDeg := hi.2 v
    have hSub := Set.ncard_le_ncard (show (R.graph ω i).neighborSet v ⊆
        (C.early ω).neighborSet v from by rw [← hEarly]; exact fun _ hAdj => R.monotone ω h hAdj)
    change ((C.early ω).neighborSet v).ncard ≤ r at hv
    omega
  have hMon : C.early ω ≤ R.graph ω i := hEarly ▸ R.monotone ω hiEarly.le
  have hBelowLate : R.graph ω i ≤ C.late ω := hLate ▸ R.monotone ω hiLate
  have hConn := SimpleGraph.connected_after_deleting_of_le hMon
    (fun A hTwo hHalf hConnected hBoundary => hCut
      ⟨A, hTwo, by simpa using hHalf, hConnected, hBoundary⟩)
    (by simpa using hLow)
    (fun _ _ h₁ h₂ hAdj => noNewLowEdges_of_le pairStatus hNew hBelowLate h₁ h₂ hAdj) hi.2
  refine ⟨i, hHit, ⟨⟨hi.1, hConn⟩, ?_⟩⟩
  intro j hj
  exact hHit.2 ⟨hj.1, SimpleGraph.degree_ge_succ_of_connected_after_deleting
    (by simpa using hOrder) hj.2⟩

section Convergence

variable {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
variable (C : ∀ n, EndpointWindow n X (Ωs n))
variable (μ : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (μ n)]
variable {W : X → X → I} {hSym : ∀ x y, W x y = W y x}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Once the conditional small-cut budget has a vanishing exceptional mass and
q h² tends to zero, its integral tends to zero. -/
theorem smallFailure_tendsto_zero
    (hSections : ∀ n, (C n).HasWindowSections W hSym (μ n) ν)
    (r : ℕ) (good : ∀ n, Set (Fin n → X)) (hgood : ∀ n, MeasurableSet (good n))
    (h : ℕ → ℝ)
    (hBad : Tendsto (fun n => (Measure.pi fun _ : Fin n => ν).real (good n)ᶜ) atTop (𝓝 0))
    (hq₀ : Tendsto (fun n => ((C n).q : ℝ)) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop)
    (hqh : Tendsto (fun n => ((C n).q : ℝ) * (h n)^2) atTop (𝓝 0))
    (hMean : ∀ᶠ n in atTop, ∀ x ∈ good n, lowMean pairStatus ((C n).sliceLaw W hSym x) r ≤ h n) :
    Tendsto (fun n => (μ n).real (smallFailure (C n) r)) atTop (𝓝 0) := by
  have hq_mul_h : Tendsto (fun n => ((C n).q : ℝ) * h n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hqh
    · filter_upwards [hh.eventually_ge_atTop 1] with n hn
      exact mul_nonneg (C n).q.property.1 (by linarith)
    · filter_upwards [hh.eventually_ge_atTop 1] with n hn
      apply mul_le_mul_of_nonneg_left _ (C n).q.property.1
      nlinarith [mul_nonneg (show 0 ≤ h n by linarith) (sub_nonneg.mpr hn)]
  have hRatio : Tendsto (fun n => Real.exp 3 * (((C n).q : ℝ) * h n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hq_mul_h.const_mul (Real.exp 3)
  have hBudget := hBad.add (hqh.const_mul (2 * Real.exp 6))
  rw [mul_zero, add_zero] at hBudget
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hBudget
  filter_upwards [hq₀.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hRatio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), hMean]
    with n hnq hnRatio hnMean
  simpa only [mul_assoc] using smallFailure_real_le (C n) (hSections n) r (good n) (hgood n)
    hnq.le (by simpa only [mul_assoc] using hnRatio.le) hnMean

/-- A sampled host with the uniform density bound supplies the vanishing macroscopic
term on the common law. -/
theorem macroscopicFailure_tendsto_zero
    (hostLaw : ∀ n, Measure (ArrivalSample (Fin n))) [∀ n, IsProbabilityMeasure (hostLaw n)]
    (hostPriority : ∀ n, Ωs n → HostPrioritySample n)
    (hCoupling : ∀ᶠ n in atTop, HasHostPriorityCoupling (C n) (μ n) (hostLaw n) (hostPriority n))
    {γ ρ : ℝ} (r : ℕ) (hρ : 0 < ρ)
    (hBadHost : Tendsto (fun n => (hostLaw n).real {s |
      ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (macroscopicFailure (C n) γ r)) atTop (𝓝 0) := by
  have hMacro := sampledHost_macroCut_prob_tendsto_zero hostLaw (fun _ => inferInstance) r hρ
    macroCutTime (fun n => (macroCutTime_mem_Icc n).1) (fun n => (macroCutTime_mem_Icc n).2)
    (Eventually.of_forall fun _ => le_rfl) hBadHost
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (hCoupling.mono fun n hn => macroscopicFailure_real_le (C n) hn γ r) hMacro

/-- One gamma works at every order. For this gamma, the connected-cut failure
vanishes whenever the small and macroscopic inputs do. -/
theorem exists_gamma_connectedCutFailure_tendsto_zero
    (hW : Measurable (Function.uncurry W))
    (htail : (fun t : ℝ => ν.real {x | graphonDegree ν W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (hSections : ∀ n, (C n).HasWindowSections W hSym (μ n) ν)
    (r : ℕ)
    (hMarginal : ∀ n, HasIntermediateMarginal (W := W) (hSym := hSym) (C n) r)
    (hqpos : ∀ n, 0 < ((C n).q : ℝ))
    (hq : Tendsto (fun n => ((C n).q : ℝ)) atTop (𝓝 0)) :
    ∃ γ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      Tendsto (fun n => (μ n).real (smallFailure (C n) r)) atTop (𝓝 0) →
      Tendsto (fun n => (μ n).real (macroscopicFailure (C n) γ r)) atTop (𝓝 0) →
      Tendsto (fun n => (μ n).real (connectedCutFailure (C n).early r)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hGeom⟩ := intermediate_cut_geometric_sum_bound hW htail
  refine ⟨γ, hγ, fun hSmall hMacro => ?_⟩
  let m (n : ℕ) := reciprocalCutoff ((C n).q : ℝ)
  have hDecay := intermediateGeometric_tendsto_zero r (reciprocalCutoff_tendsto_atTop hqpos hq)
  have hBudget := (hSmall.add hDecay).add hMacro
  simp only [add_zero] at hBudget
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hBudget
  refine (connectedCutFailure_real_le (C n) (μ n) r (m n) hγ.2
    (fun _ => reciprocalCutoff_le (C n).q.property.1)).trans ?_
  exact add_le_add_left
    (add_le_add_right (intermediateFailure_sum_real_le (C n) hW
      (hSections n) (hMarginal n) (m n) hGeom) _) _

/-- The joint good window and the cut estimate imply a common first finite hit
with probability tending to one. -/
theorem coincidentHits_tendsto_one_of_cut_window
    (R : ∀ n, EndpointRanks n (Ωs n)) (r : ℕ)
    (hRank : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), (R n).Agrees (C n) ω)
    (hWindow : Tendsto (fun n => (μ n).real (endpointDegreeWindow (C n) r)ᶜ) atTop (𝓝 0))
    (hCut : Tendsto (fun n => (μ n).real (connectedCutFailure (C n).early r)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real ((R n).coincidentHits r)) atTop (𝓝 1) := by
  have hFail : Tendsto (fun n => (μ n).real ((R n).coincidentHits r)ᶜ) atTop (𝓝 0) := by
    have hBudget := hWindow.add hCut
    rw [add_zero] at hBudget
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hBudget
    filter_upwards [hRank, eventually_gt_atTop (r + 1)] with n hn hnOrder
    let Fail := (R n).coincidentHits r
    let Window := endpointDegreeWindow (C n) r
    let Cut := connectedCutFailure (C n).early r
    have hSub : Failᶜ ≤ᵐ[μ n] Windowᶜ ∪ Cut := by
      filter_upwards [hn] with ω hw hf
      by_contra h
      have hW : ω ∈ Window := by
        by_contra hW
        exact h (Or.inl hW)
      have hC : ω ∉ Cut := fun hC => h (Or.inr hC)
      exact hf (coincidentHits_of_window (C n) (R n) r hnOrder hw hW hC)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans
      (measureReal_union_le _ _)
  have hLower := (tendsto_const_nhds (x := (1 : ℝ))).sub hFail
  rw [sub_zero] at hLower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds (fun n => ?_)
    (fun _ => measureReal_le_one)
  have hCover := measureReal_union_le (μ := μ n) ((R n).coincidentHits r)
    ((R n).coincidentHits r)ᶜ
  rw [Set.union_compl_self, probReal_univ] at hCover
  linarith

/-- Conditional endpoint for the finite edge order. The host input is required
only at the gamma selected by the degree-tail estimate, so it suffices to
supply it for every positive gamma at most one half. -/
theorem coincidentHits_tendsto_one
    (hW : Measurable (Function.uncurry W))
    (htail : (fun t : ℝ => ν.real {x | graphonDegree ν W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (hSections : ∀ n, (C n).HasWindowSections W hSym (μ n) ν)
    (R : ∀ n, EndpointRanks n (Ωs n)) (r : ℕ)
    (hMarginal : ∀ n, HasIntermediateMarginal (W := W) (hSym := hSym) (C n) r)
    (hqpos : ∀ n, 0 < ((C n).q : ℝ))
    (hq : Tendsto (fun n => ((C n).q : ℝ)) atTop (𝓝 0))
    (hSmall : Tendsto (fun n => (μ n).real (smallFailure (C n) r)) atTop (𝓝 0))
    (hRank : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), (R n).Agrees (C n) ω)
    (hWindow : Tendsto (fun n => (μ n).real (endpointDegreeWindow (C n) r)ᶜ) atTop (𝓝 0))
    (hostLaw : ∀ n, Measure (ArrivalSample (Fin n))) [∀ n, IsProbabilityMeasure (hostLaw n)]
    (hostPriority : ∀ n, Ωs n → HostPrioritySample n)
    (hCoupling : ∀ᶠ n in atTop, HasHostPriorityCoupling (C n) (μ n) (hostLaw n) (hostPriority n))
    (hHost : ∀ γ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ ρ > 0,
      Tendsto (fun n => (hostLaw n).real {s |
        ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real ((R n).coincidentHits r)) atTop (𝓝 1) := by
  obtain ⟨γ, hγ, hCut⟩ :=
    exists_gamma_connectedCutFailure_tendsto_zero C μ hW htail hSections r hMarginal hqpos hq
  obtain ⟨ρ, hρ, hBad⟩ := hHost γ hγ
  exact coincidentHits_tendsto_one_of_cut_window C μ R r hRank hWindow
    (hCut hSmall (macroscopicFailure_tendsto_zero C μ hostLaw hostPriority hCoupling r hρ hBad))

end Convergence

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

variable {n : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable (C : EndpointWindow n X Ω) (W : X → X → I) (hSym : ∀ x y, W x y = W y x)

def EndpointWindow.earlyTime (x : Fin n → X) : I :=
  ⟨C.p x, C.p_nonneg x, (C.p_le_q x).trans C.q.property.2⟩

theorem EndpointWindow.measurable_earlyTime : Measurable C.earlyTime :=
  C.measurable_p.subtype_mk

/-- The remaining extension coupling has this exact adaptive-window pushforward. -/
def EndpointWindow.HasJointWindowMarginal (μ : Measure Ω) (ν : Measure X)
    (hW : Measurable (Function.uncurry W)) : Prop :=
  MeasurePreserving C.sample μ
    (jointWindowLaw W hSym ν hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q)

open private real_compProd_apply early_mean_eq from D5.S3.Combinatorics.Graph.Graphon.DegreeWindow

/-- Read the section formula directly from the existing adaptive joint law. -/
theorem EndpointWindow.hasWindowSections_of_jointMarginal
    {μ : Measure Ω} {ν : Measure X} [IsProbabilityMeasure ν]
    {hW : Measurable (Function.uncurry W)}
    (hm : C.HasJointWindowMarginal W hSym μ ν hW) :
    C.HasWindowSections W hSym μ ν := by
  intro S hS
  have hMap := hm.map_eq
  change Measure.map C.sample μ = _ at hMap
  rw [← map_measureReal_apply C.measurable_sample hS, hMap]
  let κ := windowKernel W hSym hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q
  let : IsMarkovKernel κ :=
    windowKernel_isMarkov W hSym hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q
  exact real_compProd_apply _ κ hS

/-- The existing one-cut marginal supplies the entire intermediate comparison. -/
theorem EndpointWindow.hasIntermediateMarginal (r : ℕ) :
    HasIntermediateMarginal (W := W) (hSym := hSym) C r := by
  intro j hj x hx
  let t : I := ⟨(j : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg j),
    inv_le_one_of_one_le₀ (by exact_mod_cast hj)⟩
  let s : I := ⟨max (j : ℝ)⁻¹ (C.p x), (C.p_nonneg x).trans (le_max_right _ _),
    max_le t.property.2 ((C.p_le_q x).trans C.q.property.2)⟩
  have hs : s = C.earlyTime x := Subtype.ext (intermediate_time_compare hj (C.p_le_q x) hx).1
  have hearly := (fixedTypeLaw_oneCut_marginals W hSym x (C.earlyTime x) C.q (C.p_le_q x)).1
  have hlate := (fixedTypeLaw_oneCut_marginals W hSym x t s (le_max_left _ _)).2
  have hMaps : (C.sliceLaw W hSym x).map (collapseCut 1) =
      (intermediateSliceLaw (W := W) (hSym := hSym) C j hj x).map (collapseCut 2) := by
    exact hearly.trans ((congrArg (oneCutLaw W hSym x) hs).symm.trans hlate.symm)
  have hPreimage (k : Fin 3) :
      collapseCut k ⁻¹' connectedSizeEvent (n := n) 1 r j = connectedSizeEvent k r j := by
    ext z
    change (∃ A : Finset (Fin n), A.card = j ∧
        ((cutGraph pairStatus 1 (collapseCut k z)).induce (A : Set (Fin n))).Connected ∧
        (outsideNeighbors (A : Set (Fin n)) (cutGraph pairStatus 1 (collapseCut k z))).ncard ≤ r) ↔ _
    rw [cutGraph_collapseCut]
    rfl
  simpa only [map_measureReal_apply (Measurable.of_discrete : Measurable (collapseCut _))
    MeasurableSet.of_discrete, hPreimage] using
    congrArg (fun μ => μ.real (connectedSizeEvent 1 r j)) hMaps

theorem EndpointWindow.lowMean_eq (r : ℕ) (x : Fin n → X) :
    lowMean pairStatus (C.sliceLaw W hSym x) r = degreeLowMean W hSym x r (C.earlyTime x) :=
  early_mean_eq W hSym x (C.earlyTime x) C.q (C.p_le_q x) r

private theorem measurable_degreeLowMean_const (hW : Measurable (Function.uncurry W))
    (r : ℕ) (q : I) : Measurable (fun x : Fin n → X => degreeLowMean W hSym x r q) := by
  cases n with
  | zero => simp [degreeLowMean]
  | succ n => exact measurable_degreeLowMean W hSym hW r measurable_const

/-- Pass the stronger joint degree-window event to the graph event used by the endpoint. -/
theorem endpointDegreeWindow_compl_real_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure X} [IsProbabilityMeasure ν] (hW : Measurable (Function.uncurry W))
    (hm : C.HasJointWindowMarginal W hSym μ ν hW) (r : ℕ) (h : ℝ) :
    μ.real (endpointDegreeWindow C r)ᶜ ≤
      1 - (jointWindowLaw W hSym ν hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q).real
        (jointDegreeWindowEvent W hSym r C.q h) := by
  let S := jointDegreeWindowEvent (V := Fin n) W hSym r C.q h
  have hS : MeasurableSet S := by
    change MeasurableSet ({x : Fin n → X | degreeLowMean W hSym x r C.q ≤ h} ×ˢ degreeWindowEvent r)
    exact (measurableSet_le (measurable_degreeLowMean_const W hSym hW r C.q)
      measurable_const).prod MeasurableSet.of_discrete
  have hSub : (endpointDegreeWindow C r)ᶜ ⊆ C.sample ⁻¹' Sᶜ := by
    intro ω hω hgood
    apply hω
    simpa only [degreeWindowEvent, endpointDegreeWindow, EndpointWindow.early, EndpointWindow.late,
      Fintype.card_fin, Set.mem_ofPred_eq] using hgood.2
  refine (measureReal_mono hSub).trans_eq ?_
  have hMap := hm.map_eq
  change Measure.map C.sample μ = _ at hMap
  let : IsProbabilityMeasure
      (jointWindowLaw W hSym ν hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q) :=
    jointWindowLaw_isProbabilityMeasure W hSym ν hW C.earlyTime C.measurable_earlyTime C.q C.p_le_q
  rw [← map_measureReal_apply C.measurable_sample hS.compl, hMap, measureReal_compl hS, probReal_univ]

section Convergence

variable {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
variable {ν : Measure X} [IsProbabilityMeasure ν]
variable (windows : ∀ n, EndpointWindow n X (Ωs n))
variable (laws : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (laws n)]

/-- Assemble the endpoint directly from the existing adaptive joint-window
law and the common-law host and rank couplings. -/
theorem coincidentHits_tendsto_one_of_joint_marginal
    (hW : Measurable (Function.uncurry W))
    (htail : (fun t : ℝ => ν.real {x | graphonDegree ν W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (hJoint : ∀ n, (windows n).HasJointWindowMarginal W hSym (laws n) ν hW)
    (R : ∀ n, EndpointRanks n (Ωs n)) (r : ℕ) (h : ℕ → ℝ)
    (hqpos : ∀ n, 0 < ((windows n).q : ℝ))
    (hq : Tendsto (fun n => ((windows n).q : ℝ)) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop)
    (hqh : Tendsto (fun n => ((windows n).q : ℝ) * (h n)^2) atTop (𝓝 0))
    (hCross : ∀ᶠ n in atTop, ∀ x : Fin n → X,
      degreeLowMean W hSym x r (windows n).q ≤ h n →
        degreeLowMean W hSym x r ((windows n).earlyTime x) ≤ h n)
    (hBadTypes : Tendsto (fun n => (Measure.pi fun _ : Fin n => ν).real
      {x | h n < degreeLowMean W hSym x r (windows n).q}) atTop (𝓝 0))
    (hWindow : Tendsto (fun n =>
      (jointWindowLaw W hSym ν hW (windows n).earlyTime (windows n).measurable_earlyTime
        (windows n).q (windows n).p_le_q).real
        (jointDegreeWindowEvent W hSym r (windows n).q (h n))) atTop (𝓝 1))
    (hRank : ∀ᶠ n in atTop, ∀ᵐ ω ∂(laws n), (R n).Agrees (windows n) ω)
    (hostLaw : ∀ n, Measure (ArrivalSample (Fin n))) [∀ n, IsProbabilityMeasure (hostLaw n)]
    (hostPriority : ∀ n, Ωs n → HostPrioritySample n)
    (hCoupling : ∀ᶠ n in atTop,
      HasHostPriorityCoupling (windows n) (laws n) (hostLaw n) (hostPriority n))
    (hHost : ∀ γ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ ρ > 0,
      Tendsto (fun n => (hostLaw n).real {s |
        ¬ HasMacroscopicCutBound (cutGraph pairStatus 1 s) γ ρ}) atTop (𝓝 0)) :
    Tendsto (fun n => (laws n).real ((R n).coincidentHits r)) atTop (𝓝 1) := by
  have hSections (n : ℕ) := (windows n).hasWindowSections_of_jointMarginal W hSym (hJoint n)
  have hSmall : Tendsto (fun n => (laws n).real (smallFailure (windows n) r)) atTop (𝓝 0) := by
    let good (n : ℕ) : Set (Fin n → X) := {x | degreeLowMean W hSym x r (windows n).q ≤ h n}
    have hgood (n : ℕ) : MeasurableSet (good n) :=
      measurableSet_le (measurable_degreeLowMean_const W hSym hW r (windows n).q) measurable_const
    have hBad : Tendsto (fun n => (Measure.pi fun _ : Fin n => ν).real (good n)ᶜ) atTop (𝓝 0) := by
      have hcompl (n : ℕ) : (good n)ᶜ =
          {x | h n < degreeLowMean W hSym x r (windows n).q} := by
        ext x
        exact not_le (α := ℝ)
      simpa only [hcompl] using hBadTypes
    refine smallFailure_tendsto_zero windows laws hSections r good hgood h hBad hq hh hqh ?_
    filter_upwards [hCross] with n hn x hx
    rw [(windows n).lowMean_eq W hSym r x]
    exact hn x hx
  have hDegree : Tendsto (fun n => (laws n).real (endpointDegreeWindow (windows n) r)ᶜ)
      atTop (𝓝 0) := by
    have hDecay := (tendsto_const_nhds (x := (1 : ℝ))).sub hWindow
    rw [sub_self] at hDecay
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => endpointDegreeWindow_compl_real_le (windows n) W hSym hW (hJoint n) r (h n)) hDecay
  exact coincidentHits_tendsto_one windows laws hW htail hSections R r
    (fun n => (windows n).hasIntermediateMarginal W hSym r) hqpos hq hSmall
    hRank hDegree hostLaw hostPriority hCoupling hHost

end Convergence


private theorem jointBadTypes_real_le {ν : Measure X} [IsProbabilityMeasure ν]
    (hW : Measurable (Function.uncurry W)) (p : (Fin n → X) → I)
    (hp : Measurable p) (q : I) (hpq : ∀ x, (p x : ℝ) ≤ q) (r : ℕ) (h : ℝ) :
    (Measure.pi fun _ : Fin n => ν).real {x | h < degreeLowMean W hSym x r q} ≤
      1 - (jointWindowLaw W hSym ν hW p hp q hpq).real (jointDegreeWindowEvent W hSym r q h) := by
  let J := jointWindowLaw W hSym ν hW p hp q hpq
  let π := Measure.pi fun _ : Fin n => ν
  let κ := windowKernel W hSym hW p hp q hpq
  let : IsMarkovKernel κ := windowKernel_isMarkov W hSym hW p hp q hpq
  let : IsProbabilityMeasure J := jointWindowLaw_isProbabilityMeasure W hSym ν hW p hp q hpq
  let B : Set (Fin n → X) := {x | h < degreeLowMean W hSym x r q}
  let E := jointDegreeWindowEvent (V := Fin n) W hSym r q h
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_degreeLowMean_const W hSym hW r q)
  have hE : MeasurableSet E := by
    change MeasurableSet ({x : Fin n → X | degreeLowMean W hSym x r q ≤ h} ×ˢ degreeWindowEvent r)
    exact (measurableSet_le (measurable_degreeLowMean_const W hSym hW r q)
      measurable_const).prod MeasurableSet.of_discrete
  have hProj : J.map Prod.fst = π := Measure.fst_compProd π κ
  change π.real B ≤ 1 - J.real E
  rw [← hProj, map_measureReal_apply measurable_fst hB, ← probReal_univ (μ := J),
    ← measureReal_compl hE]
  exact measureReal_mono fun _ hw he => (not_lt_of_ge he.1) hw

/-- The existing joint-window schedule, indexed by the vertex count, supplies
the small-cut mean and the joint good-window convergence for the same selector. -/
theorem exists_endpoint_schedule {ν : Measure X} [IsProbabilityMeasure ν]
    (hW : Measurable (Function.uncurry W)) (r : ℕ)
    (htail : (fun t : ℝ => ν.real {x | graphonDegree ν W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t) :
    ∃ (q : ℕ → I) (h : ℕ → ℝ) (p : ∀ n, (Fin n → X) → I)
      (hp : ∀ n, Measurable (p n)) (hpq : ∀ n x, (p n x : ℝ) ≤ q n),
      (∀ n, 0 < (q n : ℝ)) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) ∧ Tendsto h atTop atTop ∧
      Tendsto (fun n => (q n : ℝ) * (h n)^2) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ x, macroCutTime n ≤ (p n x : ℝ) ∧
        (degreeLowMean W hSym x r (q n) ≤ h n → degreeLowMean W hSym x r (p n x) = h n)) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => ν).real
        {x | h n < degreeLowMean W hSym x r (q n)}) atTop (𝓝 0) ∧
      Tendsto (fun n => (jointWindowLaw W hSym ν hW (p n) (hp n) (q n) (hpq n)).real
        (jointDegreeWindowEvent W hSym r (q n) (h n))) atTop (𝓝 1) := by
  obtain ⟨q', h', p', hp', hpq', hpos, _, hq₀, hh, hqh, hCross, hWin⟩ :=
    exists_joint_degree_window ν W hSym hW r htail
  let q : ℕ → I := fun n => q' (n - 1)
  let h : ℕ → ℝ := fun n => h' (n - 1)
  let p : ∀ n, (Fin n → X) → I := fun
    | 0 => fun _ => q 0
    | n + 1 => p' n
  have hp : ∀ n, Measurable (p n) := fun
    | 0 => measurable_const
    | n + 1 => hp' n
  have hred (n : ℕ) : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hpq : ∀ n x, (p n x : ℝ) ≤ q n := by
    intro n x
    cases n with
    | zero => exact le_rfl
    | succ n => simpa only [p, q, hred] using hpq' n x
  have hWinN : Tendsto (fun n => (jointWindowLaw W hSym ν hW (p n) (hp n) (q n) (hpq n)).real
      (jointDegreeWindowEvent W hSym r (q n) (h n))) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [p, q, h, hred] using hWin)
  refine ⟨q, h, p, hp, hpq, fun n => hpos _, ?_, ?_, ?_, ?_, ?_, hWinN⟩
  · exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [q, hred] using hq₀)
  · exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [h, hred] using hh)
  · exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [q, h, hred] using hqh)
  · rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hCross] with n hn x
    refine ⟨?_, ?_⟩
    · simpa only [initialCut, macroCutTime, Nat.cast_add, Nat.cast_one] using hn.1 x
    · simpa only [p, q, h, hred] using hn.2.1 x
  · have hDecay := (tendsto_const_nhds (x := (1 : ℝ))).sub hWinN
    rw [sub_self] at hDecay
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => jointBadTypes_real_le W hSym hW (p n) (hp n) (q n) (hpq n) r (h n)) hDecay

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Filter Set
open scoped Topology Asymptotics unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

variable {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]

/-- The connected graphon supplies the macroscopic premise under the exact
sampled-host marginal. The same realization supplies the window and the prefix ranks. -/
theorem graphon_coincidentHits_tendsto_one_of_common_law
    {W : I → I → I} (hSym : ∀ x y, W x y = W y x)
    (hW : Measurable (Function.uncurry W)) (hconn : KernelConnected volume (graphonKernel W))
    (htail : (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t})
      =o[𝓝[>] (0 : ℝ)] fun t => t)
    (windows : ∀ n, EndpointWindow n I (Ωs n))
    (laws : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (laws n)]
    (hJoint : ∀ n, (windows n).HasJointWindowMarginal W hSym (laws n) volume hW)
    (R : ∀ n, EndpointRanks n (Ωs n)) (r : ℕ) (h : ℕ → ℝ)
    (hqpos : ∀ n, 0 < ((windows n).q : ℝ))
    (hq : Tendsto (fun n => ((windows n).q : ℝ)) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop)
    (hqh : Tendsto (fun n => ((windows n).q : ℝ) * (h n)^2) atTop (𝓝 0))
    (hCross : ∀ᶠ n in atTop, ∀ x : Fin n → I,
      degreeLowMean W hSym x r (windows n).q ≤ h n →
        degreeLowMean W hSym x r ((windows n).earlyTime x) ≤ h n)
    (hBadTypes : Tendsto (fun n => (Measure.pi fun _ : Fin n => (volume : Measure I)).real
      {x | h n < degreeLowMean W hSym x r (windows n).q}) atTop (𝓝 0))
    (hWindow : Tendsto (fun n =>
      (jointWindowLaw W hSym volume hW (windows n).earlyTime (windows n).measurable_earlyTime
        (windows n).q (windows n).p_le_q).real
        (jointDegreeWindowEvent W hSym r (windows n).q (h n))) atTop (𝓝 1))
    (hRank : ∀ᶠ n in atTop, ∀ᵐ ω ∂(laws n), (R n).Agrees (windows n) ω)
    (hostPriority : ∀ n, Ωs n → HostPrioritySample n)
    (hCoupling : ∀ᶠ n in atTop,
      HasHostPriorityCoupling (windows n) (laws n) (graphonHostLaw W hSym n) (hostPriority n)) :
    Tendsto (fun n => (laws n).real ((R n).coincidentHits r)) atTop (𝓝 1) := by
  let (n : ℕ) : IsProbabilityMeasure (graphonHostLaw W hSym n) :=
    graphonHostLaw_isProbabilityMeasure hSym hW n
  exact coincidentHits_tendsto_one_of_joint_marginal W hSym windows laws hW htail hJoint R r h
    hqpos hq hh hqh hCross hBadTypes hWindow hRank (graphonHostLaw W hSym) hostPriority hCoupling
    (fun _ hγ => graphonHost_badCut_tendsto_zero hSym hW hconn hγ.1)


/-- Read a chosen selector on the underlying type and pair sample. -/
def EndpointWindow.ofSelector {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (sample : Ω → (Fin n → I) × ArrivalSample (Fin n)) (hs : Measurable sample)
    (p : (Fin n → I) → I) (hp : Measurable p) (q : I)
    (hpq : ∀ x, (p x : ℝ) ≤ q) : EndpointWindow n I Ω where
  sample := sample
  measurable_sample := hs
  p := fun x => p x
  measurable_p := measurable_subtype_coe.comp hp
  q := q
  p_nonneg := fun x => (p x).property.1
  p_le_q := hpq

end D5.S3.Combinatorics.Graph.Graphon

end
