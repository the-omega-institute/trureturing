/- GID: D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/IntermediateCuts
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Intermediate-size sides are controlled through low-degree type counts and binomial moments. -/

import D5.S3.Combinatorics.Graph.Graphon.PairArrivals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Graphon.DegreeFirstMoment
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-! Intermediate-size sides are controlled through low-degree type counts and binomial moments. -/

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval ProbabilityTheory

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
variable (ν : Measure X) [IsProbabilityMeasure ν]
variable (W : X → X → I)

noncomputable def graphonDegree (x : X) : ℝ := ∫ y, (W x y : ℝ) ∂ν

noncomputable def graphonLaplace (C : ℝ) : ℝ :=
  ∫ x, Real.exp (-C * graphonDegree ν W x) ∂ν

noncomputable def outsideSuccessAt (t : ℝ) (x : ι → X) (y : X) : ℝ :=
  1 - ∏ i, (1 - t * (W (x i) y : ℝ))

noncomputable def outsideSuccess (t : ℝ) (x : ι → X) : ℝ :=
  ∫ y, outsideSuccessAt W t x y ∂ν

variable {W ν}

omit [MeasurableSpace X] in
theorem outsideSuccessAt_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → X) (y : X) : outsideSuccessAt W t x y ∈ Set.Icc (0 : ℝ) 1 := by
  have h (i : ι) : 0 ≤ 1 - t * (W (x i) y : ℝ) := by
    have := mul_le_mul_of_nonneg_left (W (x i) y).2.2 ht.1
    simp only [mul_one] at this
    linarith [ht.2]
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => h i)
    (fun i _ => sub_le_self _ (mul_nonneg ht.1 (W (x i) y).2.1))),
    sub_le_self _ (Finset.prod_nonneg fun i _ => h i)⟩

theorem integrable_of_mem_Icc {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h x).1]
    exact (h x).2)

theorem measurable_graphonDegree (hW : Measurable (Function.uncurry W)) :
    Measurable (graphonDegree ν W) :=
  ((measurable_subtype_coe.comp hW).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

omit [IsProbabilityMeasure ν] in
theorem graphonDegree_nonneg (x : X) : 0 ≤ graphonDegree ν W x :=
  integral_nonneg fun y => (W x y).2.1

theorem measurable_outsideSuccessAt (hW : Measurable (Function.uncurry W)) (t : ℝ) :
    Measurable (Function.uncurry (outsideSuccessAt (ι := ι) W t)) := by
  change Measurable fun xy : (ι → X) × X => 1 - ∏ i, (1 - t * (W (xy.1 i) xy.2 : ℝ))
  have h (i : ι) : Measurable (fun xy : (ι → X) × X => (W (xy.1 i) xy.2 : ℝ)) := by
    have hxy : Measurable (fun xy : (ι → X) × X => (xy.1 i, xy.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact (measurable_subtype_coe.comp hW).comp hxy
  fun_prop

theorem measurable_outsideSuccess (hW : Measurable (Function.uncurry W)) (t : ℝ) :
    Measurable (outsideSuccess (ι := ι) ν W t) :=
  ((measurable_outsideSuccessAt hW t).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem outsideSuccess_mem_Icc (hW : Measurable (Function.uncurry W)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ι → X) :
    outsideSuccess ν W t x ∈ Set.Icc (0 : ℝ) 1 := by
  have h (y : X) := outsideSuccessAt_mem_Icc (W := W) ht x y
  have hm := (measurable_outsideSuccessAt (ι := ι) hW t).comp
    ((measurable_const (a := x)).prodMk measurable_id)
  refine ⟨integral_nonneg fun y => (h y).1, ?_⟩
  simpa [outsideSuccess] using integral_mono (integrable_of_mem_Icc (μ := ν) hm h) (integrable_const (1 : ℝ))
    (fun y => (h y).2)

private theorem half_sum_le_one_sub_prod (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, a i ≤ 1) :
    (∑ i, a i) / 2 ≤ 1 - ∏ i, (1 - a i) := by
  let s := ∑ i, a i
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun i _ => (ha i).1
  have hProd : ∏ i, (1 - a i) ≤ Real.exp (-s) := by
    rw [show -s = ∑ i, -a i by simp [s], Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (ha i).2)
      (fun i _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a i))
  have hExp : Real.exp (-s) * (1 + s) ≤ 1 := by
    calc
      _ ≤ Real.exp (-s) * Real.exp s :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp s)
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hHalf : (1 + s)⁻¹ ≤ 1 - s / 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 + s)).mpr
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs)]
  have hExp' : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by linarith : 0 < 1 + s)).mpr hExp
  change s / 2 ≤ _
  linarith [hProd.trans (hExp'.trans hHalf)]

theorem card_inv_mem_Icc (hj : 0 < Fintype.card ι) :
    ((Fintype.card ι : ℝ)⁻¹) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hj)⟩

set_option maxHeartbeats 700000 in
/-- At time 1/j, one outside vertex has success probability at least the
sum of the degrees at the inside types divided by 2j. -/
theorem sum_degree_div_le_outsideSuccess (hW : Measurable (Function.uncurry W))
    (hj : 0 < Fintype.card ι) (x : ι → X) :
    (2 * (Fintype.card ι : ℝ))⁻¹ * (∑ i, graphonDegree ν W (x i)) ≤
      outsideSuccess ν W (Fintype.card ι : ℝ)⁻¹ x := by
  let j : ℝ := Fintype.card ι
  have hj' : 0 < j := by dsimp [j]; exact_mod_cast hj
  have ht := card_inv_mem_Icc hj
  have hInt (i : ι) : Integrable (fun y => (W (x i) y : ℝ)) ν :=
    integrable_of_mem_Icc ((measurable_subtype_coe.comp hW).comp
      ((measurable_const (a := x i)).prodMk measurable_id)) (fun y => (W (x i) y).2)
  have hPoint (y : X) :
      (2 * j)⁻¹ * (∑ i, (W (x i) y : ℝ)) ≤ outsideSuccessAt W j⁻¹ x y := by
    have hSum : ∑ i, j⁻¹ * (W (x i) y : ℝ) ≤ 1 := calc
      _ ≤ ∑ _ : ι, j⁻¹ := Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (W (x i) y).2.2 ht.1
      _ = 1 := by simp [j, nsmul_eq_mul, show (Fintype.card ι : ℝ) ≠ 0 from ne_of_gt hj']
    have h := half_sum_le_one_sub_prod (fun i => j⁻¹ * (W (x i) y : ℝ))
      (fun i => ⟨mul_nonneg ht.1 (W (x i) y).2.1,
        (mul_le_of_le_one_right ht.1 (W (x i) y).2.2).trans ht.2⟩) hSum
    simp only [← Finset.mul_sum, div_eq_mul_inv, outsideSuccessAt] at h ⊢
    convert h using 1
    rw [mul_inv_rev]
    ring
  have hbInt : Integrable (outsideSuccessAt W j⁻¹ x) ν :=
    integrable_of_mem_Icc ((measurable_outsideSuccessAt hW _).comp
      ((measurable_const (a := x)).prodMk measurable_id)) (outsideSuccessAt_mem_Icc ht x)
  have h := integral_mono
    ((integrable_finsetSum _ (fun i _ => hInt i)).const_mul ((2 * j)⁻¹)) hbInt hPoint
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hInt i)] at h
  exact h

/-- Averaging the binomial moment bound over the inside type coordinates. -/
theorem integral_outsideMoment_le_laplace (hW : Measurable (Function.uncurry W))
    (n r : ℕ) (hj : 0 < Fintype.card ι) (hSize : 2 * Fintype.card ι ≤ n) :
    (∫ x : ι → X, (2 : ℝ)^r * (1 - outsideSuccess ν W (Fintype.card ι : ℝ)⁻¹ x / 2)
        ^ (n - Fintype.card ι) ∂(Measure.pi fun _ => ν)) ≤
      (2 : ℝ)^r * graphonLaplace ν W (n / (8 * Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let j := Fintype.card ι
  let C : ℝ := n / (8 * j : ℝ)
  have hj' : 0 < (j : ℝ) := by dsimp [j]; exact_mod_cast hj
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let u : (ι → X) → ℝ := outsideSuccess ν W (j : ℝ)⁻¹
  have hu : ∀ x : ι → X, u x ∈ Set.Icc (0 : ℝ) 1 :=
    outsideSuccess_mem_Icc hW (card_inv_mem_Icc hj)
  have hPoint (x : ι → X) :
      (1 - u x / 2) ^ (n - j) ≤ ∏ i, Real.exp (-C * graphonDegree ν W (x i)) := by
    have hNu : (n : ℝ) / 2 ≤ (n - j : ℕ) := by
      rw [Nat.cast_sub (by dsimp [j]; omega : j ≤ n)]
      have : 2 * (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hSize
      dsimp [j]
      linarith
    have hCoeff : C * (∑ i, graphonDegree ν W (x i)) ≤ (n - j : ℕ) * (u x / 2) := calc
      _ = ((n : ℝ) / 2) * (((2 * (j : ℝ))⁻¹ * (∑ i, graphonDegree ν W (x i))) / 2) := by
        dsimp [C]
        field_simp
        ring
      _ ≤ ((n : ℝ) / 2) * (u x / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (sum_degree_div_le_outsideSuccess hW hj x) (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hNu (div_nonneg (hu x).1 (by norm_num))
    calc
      _ ≤ Real.exp (-(u x / 2)) ^ (n - j) :=
        pow_le_pow_left₀ (by have h : u x ≤ 1 := (hu x).2; linarith)
          (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(u x / 2))) _
      _ = Real.exp (-((n - j : ℕ) * (u x / 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(C * (∑ i, graphonDegree ν W (x i)))) :=
        Real.exp_le_exp.mpr (neg_le_neg hCoeff)
      _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
  have hLeft : Integrable (fun x : ι → X => (1 - u x / 2) ^ (n - j))
      (Measure.pi fun _ => ν) := by
    apply integrable_of_mem_Icc
    · exact (measurable_const.sub ((measurable_outsideSuccess hW _).div_const _)).pow_const _
    · intro x
      have hx₀ : 0 ≤ u x := (hu x).1
      have hx₁ : u x ≤ 1 := (hu x).2
      exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hRight : Integrable (fun x => Real.exp (-C * graphonDegree ν W x)) ν :=
    integrable_of_mem_Icc (Real.measurable_exp.comp
      (measurable_const.mul (measurable_graphonDegree hW))) (fun x =>
        ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (graphonDegree_nonneg x))⟩)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ (∫ y, Real.exp (-C * graphonDegree ν W y) ∂ν) ^ j
  rw [← integral_fintype_prod_eq_pow (ι := ι)]
  exact integral_mono hLeft (Integrable.fintype_prod fun _ : ι => hRight) hPoint

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval ProbabilityTheory Classical

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V X : Type*} [Fintype V]
variable [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
variable (W : X → X → I)

section CrossingPairs

variable (A : Set V)
local notation "Out" => Subtype (fun v : V => v ∉ A)

private def crossingPair (v : Out) (i : A) : Sym2 V := s(i.val, v.val)

omit [Fintype V] in
private theorem crossingPair_injective :
    Function.Injective (fun (vi : Out × A) => crossingPair A vi.1 vi.2) := by
  rintro ⟨v, i⟩ ⟨w, k⟩ h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Prod.ext (Subtype.ext h.2) (Subtype.ext h.1)
  · exact (w.property (h.1 ▸ i.property)).elim

private def crossingBlock (v : Out) : Set (Sym2 V) := Set.range (crossingPair A v)

omit [Fintype V] in
private theorem crossingBlock_disjoint :
    Pairwise (fun v w : Out => Disjoint (crossingBlock A v) (crossingBlock A w)) := by
  intro v w hvw
  refine Set.disjoint_left.mpr ?_
  rintro pair ⟨i, rfl⟩ ⟨k, hk⟩
  have h : (w, k) = (v, i) := crossingPair_injective A hk
  exact hvw (congrArg Prod.fst h).symm

private def blockEvent (S : Set (Sym2 V)) (B : Set (S → Fin 3)) : Set (ArrivalSample V) :=
  (fun ω (e : S) => pairStatus e ω) ⁻¹' B

private theorem measure_biInter_crossingBlocks {μ : Measure (ArrivalSample V)}
    (hInd : iIndepFun pairStatus μ)
    (B : ∀ v : Out, Set (crossingBlock A v → Fin 3)) (s : Finset Out) :
    μ (⋂ v ∈ s, blockEvent (crossingBlock A v) (B v)) =
      ∏ v ∈ s, μ (blockEvent (crossingBlock A v) (B v)) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    let S := crossingBlock A v
    let T := ⋃ w ∈ s, crossingBlock A w
    let C : Set (T → Fin 3) := {z | ∀ w, ∀ hw : w ∈ s,
      (fun e : crossingBlock A w => z ⟨e, Set.mem_iUnion₂.mpr ⟨w, hw, e.property⟩⟩) ∈ B w}
    have hC : (⋂ w ∈ s, blockEvent (crossingBlock A w) (B w)) = blockEvent T C := by
      ext ω
      simp only [Set.mem_iInter]
      rfl
    have hST : Disjoint S T := by
      refine Set.disjoint_left.mpr ?_
      intro e he hT
      obtain ⟨w, hw, hew⟩ := Set.mem_iUnion₂.mp hT
      have hne : v ≠ w := fun h => hv (h.symm ▸ hw)
      exact Set.disjoint_left.mp (crossingBlock_disjoint A hne) he hew
    have hIndST : IndepSet (blockEvent S (B v)) (blockEvent T C) μ :=
      (indepFun_iff_indepSet_preimage
        (Measurable.of_eval fun e : S => measurable_pairStatus e.val)
        (Measurable.of_eval fun e : T => measurable_pairStatus e.val)).mp
        (hInd.indepFun_set S T hST measurable_pairStatus) _ _ .of_discrete .of_discrete
    rw [Finset.set_biInter_insert, Finset.prod_insert hv, ← ih, hC, hIndST.measure_inter_eq_mul]

/-- At the early cut, each outside vertex contributes one flag, regardless of how many
edges it has into the inside. -/
def outsideFlag (v : Out) (ω : ArrivalSample V) : Prop :=
  ∃ i : A, pairStatus (crossingPair A v i) ω = 0

omit [Fintype V] in
private theorem outsideFlag_event_eq (v : Out) (B : Set Prop) :
    outsideFlag A v ⁻¹' B = blockEvent (crossingBlock A v)
      {z | (∃ i : A, z ⟨crossingPair A v i, Set.mem_range_self i⟩ = 0) ∈ B} := rfl

theorem iIndepFun_outsideFlag_fixed (μ : Measure (ArrivalSample V))
    (hInd : iIndepFun pairStatus μ) :
    iIndepFun (outsideFlag A) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B _
  simp_rw [outsideFlag_event_eq]
  apply measure_biInter_crossingBlocks A hInd

omit [MeasurableSpace X] in
theorem outsideFlag_fixed_probability
    (hSym : ∀ x y, W x y = W y x) (types : V → X)
    {t q : ℝ} (ht : 0 ≤ t) (htq : t ≤ q) (hq : q ≤ 1) (v : Out) :
    (fixedTypeLaw (fixedTypeWeights W hSym types) ht htq hq).real {ω | outsideFlag A v ω} =
      outsideSuccessAt W t (fun i : A => types i) (types v) := by
  classical
  let w := fixedTypeWeights W hSym types
  let μ := fixedTypeLaw w ht htq hq
  let E (i : A) := statusEvent pairStatus i.val v.val 0
  have hm (i : A) : MeasurableSet (E i) := (measurableSet_singleton _).preimage
    (measurable_pairStatus _)
  have hFlag : {ω | outsideFlag A v ω} = (⋂ i : A, (E i)ᶜ)ᶜ := by
    ext ω
    simp [outsideFlag, E, crossingPair, statusEvent]
  have hI : Function.Injective (crossingPair A v) := fun i k h =>
    congrArg Prod.snd (show (v, i) = (v, k) from crossingPair_injective A h)
  have hInter := ((iIndepFun_pairStatus w ht htq hq).precomp hI).meas_iInter
    (s := fun i => (E i)ᶜ)
    (fun i => ⟨({0} : Set (Fin 3))ᶜ, .of_discrete, rfl⟩)
  change μ.real _ = _
  rw [hFlag, measureReal_compl (MeasurableSet.iInter fun i => (hm i).compl), probReal_univ]
  unfold outsideSuccessAt
  apply congrArg (fun x : ℝ => 1 - x)
  rw [Measure.real, hInter, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change μ.real (E i)ᶜ = _
  rw [measureReal_compl (hm i), probReal_univ]
  simp only [μ, E, fixedTypeLaw_early_prob, w, fixedTypeWeights_mk]

/-- Number of distinct outside vertices adjacent to the inside at the early cut. -/
noncomputable def outsideCount (ω : ArrivalSample V) : ℕ :=
  {v : Out | outsideFlag A v ω}.ncard

/-- Vertices outside the side with at least one neighbor on the side. -/
def outsideNeighbors (G : SimpleGraph V) : Set V :=
  {v | v ∉ A ∧ ∃ i ∈ A, G.Adj i v}

omit [Fintype V] in
theorem outsideCount_eq_outsideNeighbors (ω : ArrivalSample V) :
    outsideCount A ω = (outsideNeighbors A (cutGraph pairStatus 1 ω)).ncard := by
  rw [outsideCount]
  have h : {v : Out | outsideFlag A v ω} =
      {v : Out | v.val ∈ outsideNeighbors A (cutGraph pairStatus 1 ω)} := by
    ext v
    change outsideFlag A v ω ↔ v.val ∉ A ∧ ∃ i ∈ A, (cutGraph pairStatus 1 ω).Adj i v
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨v.property, i.val, i.property, (cutGraph_adj _).mpr
        ⟨by change pairStatus (crossingPair A v i) ω < 1; simp [hi],
          fun he => v.property (he ▸ i.property)⟩⟩
    · rintro ⟨_, i, hi, hadj⟩
      exact ⟨⟨i, hi⟩, by
        have hlt : pairStatus (crossingPair A v ⟨i, hi⟩) ω < 1 := ((cutGraph_adj _).mp hadj).1
        omega⟩
  rw [h, Set.ncard_subtype, Set.inter_eq_left.mpr]
  exact fun v hv => hv.1

end CrossingPairs

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval ProbabilityTheory Classical

namespace D5.S3.Combinatorics.Graph.Graphon

variable {ι : Type*} [Fintype ι]

/-- Draw one Bernoulli flag for each index, including at parameters zero and one. -/
noncomputable def flagLaw (u : ι → I) : Measure (ι → Prop) :=
  Measure.pi fun i => bernoulliMeasure True False (u i)

instance (u : ι → I) : IsProbabilityMeasure (flagLaw u) := by
  unfold flagLaw
  infer_instance

noncomputable def flagCount (z : ι → Prop) : ℕ :=
  {i | z i}.ncard

theorem flagLaw_map_count (u : I) :
    (flagLaw (fun _ : ι => u)).map flagCount = binomial (Fintype.card ι) u := by
  have hs : (flagLaw (fun _ : ι => u)).map (fun z => {i | z i}) =
      setBernoulli (Set.univ : Set ι) u := by
    rw [setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp [flagLaw]
  change (flagLaw (fun _ : ι => u)).map (Set.ncard ∘ (fun z : ι → Prop => {i | z i})) = _
  have hm : Measurable (fun z : ι → Prop => {i | z i}) := MeasurableEquiv.setOfPred.measurable
  rw [← Measure.map_map (f := fun z : ι → Prop => {i | z i}) (by fun_prop) hm, hs]
  apply ext_iff_measureReal_singleton.mpr
  intro k
  rw [map_ncard_setBernoulli_real_singleton Set.finite_univ, binomial_real_singleton]
  simp

private theorem flag_count_moment (z : ι → Prop) :
    (1 / 2 : ℝ) ^ flagCount z = ∏ i, if z i then (1 / 2 : ℝ) else 1 := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [flagCount, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext i
  simp

theorem flagLaw_integral_moment (u : I) :
    ∫ z, (1 / 2 : ℝ) ^ flagCount z ∂(flagLaw (fun _ : ι => u)) =
      (1 - (u : ℝ) / 2) ^ Fintype.card ι := by
  classical
  simp_rw [flag_count_moment]
  let f : Prop → ℝ := fun p => if p then 1 / 2 else 1
  change (∫ z : ι → Prop, ∏ i, f (z i) ∂(Measure.pi fun _ => bernoulliMeasure True False u)) = _
  rw [integral_fintype_prod_eq_pow f]
  congr 1
  rw [integral_bernoulliMeasure]
  norm_num [f]
  ring

theorem flagLaw_count_le (r : ℕ) (u : I) :
    (flagLaw (fun _ : ι => u)).real {z | flagCount z ≤ r} ≤
      (2 : ℝ)^r * (1 - (u : ℝ) / 2) ^ Fintype.card ι := by
  classical
  let μ := flagLaw (fun _ : ι => u)
  let S : Set (ι → Prop) := {z | flagCount z ≤ r}
  have hS : MeasurableSet S := .of_discrete
  have hm : Integrable (fun z : ι → Prop => (1 / 2 : ℝ) ^ flagCount z) μ :=
    integrable_of_mem_Icc .of_discrete (fun z => ⟨by positivity, pow_le_one₀ (by norm_num)
      (by norm_num)⟩)
  have hPoint (z : ι → Prop) :
      S.indicator (fun _ => (1 : ℝ)) z ≤ (2 : ℝ)^r * (1 / 2 : ℝ)^flagCount z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have hPow : (1 / 2 : ℝ)^r ≤ (1 / 2 : ℝ)^flagCount z :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hz
      calc
        _ = (2 : ℝ)^r * (1 / 2 : ℝ)^r := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
    · rw [Set.indicator_of_notMem hz]
      positivity
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator hS)
    (hm.const_mul ((2 : ℝ)^r)) hPoint
  rw [integral_indicator_const 1 hS, smul_eq_mul, mul_one, integral_const_mul,
    flagLaw_integral_moment] at h
  exact h

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval ProbabilityTheory Classical

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X V : Type*} [MeasurableSpace X] [Fintype V]
variable (ν : Measure X) [IsProbabilityMeasure ν] (W : X → X → I)
variable (A : Set V)

local notation "Out" => Subtype (fun v : V => v ∉ A)

theorem measureReal_as_sum {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S] (μ : Measure S) [IsFiniteMeasure μ] (B : Set S) :
    μ.real B = ∑ z ∈ Finset.univ.filter (· ∈ B), μ.real ({z} : Set S) := by
  have h : B = ⋃ z ∈ Finset.univ.filter (· ∈ B), ({z} : Set S) := by ext; simp
  conv_lhs => rw [h]
  exact measureReal_biUnion_finset
    (fun i _ j _ hij => Set.disjoint_singleton.mpr hij) (fun z _ => measurableSet_singleton z)
    (fun _ _ => measure_ne_top _ _)

private theorem flagLaw_singleton_real {ι : Type*} [Fintype ι] (u : ι → I) (z : ι → Prop) :
    (flagLaw u).real {z} = ∏ i, if z i then (u i : ℝ) else 1 - (u i : ℝ) := by
  simp only [flagLaw, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (bernoulliMeasure True False (u i)).real {z i} = _
  by_cases h : z i
  · have hTrue : z i = True := eq_true h
    simp [hTrue]
  · have hFalse : z i = False := eq_false h
    simp [hFalse]

private theorem map_prop_eq_bernoulli {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → Prop} (hf : Measurable f)
    (u : I) (h : μ.real {s | f s} = (u : ℝ)) :
    μ.map f = bernoulliMeasure True False u := by
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hTrue : {True} = ({s : Prop | s} : Set Prop) := by ext p; simp
  have hFalse : {False} = ({s : Prop | s} : Set Prop)ᶜ := by ext p; simp
  apply ext_iff_measureReal_singleton.mpr
  intro p
  by_cases hp : p
  · rw [eq_true hp, map_measureReal_apply hf (measurableSet_singleton _), hTrue]
    simpa [bernoulliMeasure_real_apply] using h
  · rw [eq_false hp, hFalse, measureReal_compl (.of_discrete), probReal_univ,
      ← hTrue, map_measureReal_apply hf (measurableSet_singleton _), hTrue]
    simpa [bernoulliMeasure_real_apply] using congrArg (fun x : ℝ => 1 - x) h

variable {ν W A}

set_option maxHeartbeats 450000 in
omit [MeasurableSpace X] in
theorem fixedTypeLaw_map_outsideFlag (hSym : ∀ x y, W x y = W y x)
    (types : V → X) {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htq : t ≤ q) (hq : q ≤ 1) :
    let μ := fixedTypeLaw (fixedTypeWeights W hSym types) ht.1 htq hq
    μ.map (fun ω (v : Out) => outsideFlag A v ω) =
      flagLaw (fun v : Out => ⟨outsideSuccessAt W t (fun i : A => types i) (types v),
        outsideSuccessAt_mem_Icc ht _ _⟩) := by
  intro μ
  have hMeas (v : Out) : Measurable (outsideFlag A v) := .of_discrete
  have hInd : iIndepFun (outsideFlag A) μ :=
    iIndepFun_outsideFlag_fixed A μ (iIndepFun_pairStatus _ ht.1 htq hq)
  rw [hInd.map_fun_eq_pi_map (fun i => (hMeas i).aemeasurable), flagLaw]
  congr 1
  funext v
  exact map_prop_eq_bernoulli (hMeas v) _
    (outsideFlag_fixed_probability W A hSym types ht.1 htq hq v)

set_option maxHeartbeats 500000 in
/-- After integrating the outside types, the neighbor flags are independent Bernoulli
coordinates whose common success probability depends only on the inside types. -/
theorem integral_flagLaw_eq_outsideSuccess
    (hW : Measurable (Function.uncurry W)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : A → X) (B : Set (Out → Prop)) :
    (∫ y : Out → X, (flagLaw (fun v : Out =>
      ⟨outsideSuccessAt W t x (y v), outsideSuccessAt_mem_Icc ht x (y v)⟩)).real B
      ∂(Measure.pi fun _ => ν)) =
    (flagLaw (fun _ : Out => ⟨outsideSuccess ν W t x, outsideSuccess_mem_Icc hW ht x⟩)).real B := by
  let S : Finset (Out → Prop) := Finset.univ.filter (· ∈ B)
  let f (p : Prop) (y : X) := if p then outsideSuccessAt W t x y else 1 - outsideSuccessAt W t x y
  have hm : Measurable (outsideSuccessAt W t x) :=
    (measurable_outsideSuccessAt hW t).comp ((measurable_const (a := x)).prodMk measurable_id)
  have hBase : Integrable (outsideSuccessAt W t x) ν :=
    integrable_of_mem_Icc hm (outsideSuccessAt_mem_Icc ht x)
  have hf (p : Prop) : Integrable (f p) ν := by
    by_cases hp : p
    · simp only [f, ite_eq_left hp]
      exact hBase
    · simp only [f, ite_eq_right hp]
      exact (integrable_const (1 : ℝ)).sub hBase
  have hi (p : Prop) : (∫ y, f p y ∂ν) =
      if p then outsideSuccess ν W t x else 1 - outsideSuccess ν W t x := by
    by_cases hp : p
    · simp only [f, ite_eq_left hp, outsideSuccess]
    · simp only [f, ite_eq_right hp]
      rw [integral_sub (integrable_const _) hBase]
      simp [outsideSuccess]
  conv_lhs => enter [2, y]; rw [measureReal_as_sum]
  rw [measureReal_as_sum]
  simp_rw [flagLaw_singleton_real]
  change (∫ y : Out → X, ∑ z ∈ S, ∏ v, f (z v) (y v) ∂(Measure.pi fun _ => ν)) = _
  rw [integral_finsetSum _ (fun z _ => Integrable.fintype_prod fun v => hf (z v))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_fintype_prod_eq_prod (f := fun v => f (z v))]
  exact Finset.prod_congr rfl fun v _ => hi (z v)

theorem integral_fixedTypeLaw_outsideCount_eq_binomial
    (hW : Measurable (Function.uncurry W)) (hSym : ∀ x y, W x y = W y x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : (V → X) → ℝ)
    (htq : ∀ z, t ≤ q z) (hq : ∀ z, q z ≤ 1) (x : A → X) (B : Set ℕ) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => X) (· ∈ A)
    (∫ y : Out → X, (fixedTypeLaw (fixedTypeWeights W hSym (e.symm (x, y))) ht.1
      (htq (e.symm (x, y))) (hq (e.symm (x, y)))).real
      (outsideCount A ⁻¹' B) ∂(Measure.pi fun _ => ν)) =
    (binomial (Fintype.card Out) ⟨outsideSuccess ν W t x, outsideSuccess_mem_Icc hW ht x⟩).real B := by
  intro e
  let S : Set (Out → Prop) := flagCount ⁻¹' B
  have h (y : Out → X) :
      (fixedTypeLaw (fixedTypeWeights W hSym (e.symm (x, y))) ht.1
        (htq (e.symm (x, y))) (hq (e.symm (x, y)))).real
        (outsideCount A ⁻¹' B) =
          (flagLaw (fun v : Out =>
            ⟨outsideSuccessAt W t x (y v), outsideSuccessAt_mem_Icc ht x (y v)⟩)).real S := by
    change (fixedTypeLaw (fixedTypeWeights W hSym (e.symm (x, y))) ht.1
      (htq _) (hq _)).real ((fun ω (v : Out) => outsideFlag A v ω) ⁻¹' S) = _
    rw [← map_measureReal_apply (f := fun ω (v : Out) => outsideFlag A v ω)
      Measurable.of_discrete (MeasurableSet.of_discrete (s := S)),
      fixedTypeLaw_map_outsideFlag hSym _ ht (htq _) (hq _)]
    have hh := e.apply_symm_apply (x, y)
    have hx : (fun i : A => e.symm (x, y) i) = x := congrArg Prod.fst hh
    have hy : (fun v : Out => e.symm (x, y) v) = y := congrArg Prod.snd hh
    apply congrArg (fun u : Out → I => (flagLaw u).real S)
    funext v
    apply Subtype.ext
    change outsideSuccessAt W t (fun i : A => e.symm (x, y) i) ((fun v : Out => e.symm (x, y) v) v) = _
    rw [hx, hy]
  simp_rw [h]
  rw [integral_flagLaw_eq_outsideSuccess hW ht x S]
  rw [← flagLaw_map_count (ι := Out), map_measureReal_apply .of_discrete .of_discrete]

end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval ProbabilityTheory Classical

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X V : Type*} [MeasurableSpace X] [Fintype V]
variable {ν : Measure X} [IsProbabilityMeasure ν] {W : X → X → I}

open private pairLaw cutStatusMass cutStatusPMF from D5.S3.Combinatorics.Graph.Graphon.PairArrivals

private theorem measurable_fixedTypeLaw_real
    (hW : Measurable (Function.uncurry W)) (hSym : ∀ x y, W x y = W y x)
    {t : ℝ} (ht : 0 ≤ t) (q : (V → X) → ℝ) (hmq : Measurable q)
    (htq : ∀ x, t ≤ q x) (hq : ∀ x, q x ≤ 1) (S : Set (ArrivalSample V)) :
    Measurable (fun x => (fixedTypeLaw (fixedTypeWeights W hSym x) ht (htq x) (hq x)).real S) := by
  conv => enter [1, x]; rw [measureReal_as_sum]
  apply Finset.measurable_sum
  intro z _
  simp only [fixedTypeLaw, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.measurable_prod
  intro e _
  have hw : Measurable (fun x : V → X => (fixedTypeWeights W hSym x e : ℝ)) := by
    induction e using Sym2.ind with
    | _ i k =>
      simp only [fixedTypeWeights_mk]
      have hm : Measurable (fun x : V → X => (x i, x k)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      exact (measurable_subtype_coe.comp hW).comp hm
  simp only [pairLaw, cutStatusPMF, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, cutStatusMass]
  split_ifs <;> fun_prop

set_option maxHeartbeats 550000 in
private theorem oneSide_integral_le
    (hW : Measurable (Function.uncurry W)) (hSym : ∀ x y, W x y = W y x)
    (A : Set V) {j : ℕ} (hAj : Fintype.card A = j)
    (hj : 0 < j) (hSize : 2 * j ≤ Fintype.card V)
    (r : ℕ) (q : (V → X) → ℝ) (hmq : Measurable q)
    (htq : ∀ z, (j : ℝ)⁻¹ ≤ q z) (hq : ∀ z, q z ≤ 1) :
    (∫ x : V → X, (fixedTypeLaw (fixedTypeWeights W hSym x) (by positivity)
      (htq x) (hq x)).real {ω | outsideCount A ω ≤ r} ∂(Measure.pi fun _ => ν)) ≤
    (2 : ℝ)^r * graphonLaplace ν W (Fintype.card V / (8 * j : ℝ)) ^ j := by
  subst j
  let j := Fintype.card A
  let t : ℝ := (j : ℝ)⁻¹
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := card_inv_mem_Icc hj
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => X) (· ∈ A)
  let f (x : V → X) :=
    (fixedTypeLaw (fixedTypeWeights W hSym x) ht.1 (htq x) (hq x)).real
      (outsideCount A ⁻¹' Set.Iic r)
  have hf : Measurable f :=
    measurable_fixedTypeLaw_real hW hSym ht.1 q hmq htq hq _
  have hfB (x : V → X) : f x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  let μ := Measure.pi (fun _ : V => ν)
  let μA := Measure.pi (fun _ : A => ν)
  let μOut := Measure.pi (fun _ : Subtype (fun v : V => v ∉ A) => ν)
  have he : MeasurePreserving e μ (μA.prod μOut) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : V => ν) (· ∈ A)
  have hi : Integrable (f ∘ e.symm) (μA.prod μOut) :=
    integrable_of_mem_Icc (hf.comp e.symm.measurable) (fun z => hfB (e.symm z))
  change (∫ x, f x ∂μ) ≤ _
  rw [← (he.symm e).integral_comp']
  change (∫ z, (f ∘ e.symm) z ∂(μA.prod μOut)) ≤ _
  rw [integral_prod _ hi]
  have hPoint (x : A → X) :
      (∫ y, f (e.symm (x, y)) ∂μOut) ≤
        (2 : ℝ)^r * (1 - outsideSuccess ν W t x / 2) ^ (Fintype.card V - j) := by
    change (∫ y, (fixedTypeLaw (fixedTypeWeights W hSym (e.symm (x, y))) ht.1
      (htq _) (hq _)).real (outsideCount A ⁻¹' Set.Iic r) ∂μOut) ≤ _
    rw [integral_fixedTypeLaw_outsideCount_eq_binomial hW hSym ht q htq hq x (Set.Iic r),
      ← Fintype.card_subtype_compl (· ∈ A), ← flagLaw_map_count,
      map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
    exact flagLaw_count_le r _
  have hInt : Integrable (fun x : A → X =>
      (2 : ℝ)^r * (1 - outsideSuccess ν W t x / 2) ^ (Fintype.card V - j)) μA := by
    apply Integrable.const_mul
    apply integrable_of_mem_Icc
    · exact (measurable_const.sub ((measurable_outsideSuccess hW t).div_const _)).pow_const _
    · intro x
      have h := outsideSuccess_mem_Icc (ν := ν) hW ht x
      exact ⟨pow_nonneg (by linarith [h.2]) _, pow_le_one₀ (by linarith [h.2])
        (by linarith [h.1])⟩
  exact (integral_mono hi.integral_prod_left hInt hPoint).trans
    (integral_outsideMoment_le_laplace hW (Fintype.card V) r hj hSize)

set_option maxHeartbeats 550000 in
/-- At the deterministic time 1/j, the probability of an outside neighborhood of size
at most r for some j-set is bounded by the exact union bound. The later time may depend
measurably on the types. -/
theorem intermediate_cut_union_bound
    (hW : Measurable (Function.uncurry W)) (hSym : ∀ x y, W x y = W y x)
    (j r : ℕ) (hj : 0 < j) (hSize : 2 * j ≤ Fintype.card V)
    (q : (V → X) → ℝ) (hmq : Measurable q)
    (htq : ∀ x, (j : ℝ)⁻¹ ≤ q x) (hq : ∀ x, q x ≤ 1) :
    (∫ x : V → X, (fixedTypeLaw (fixedTypeWeights W hSym x) (by positivity)
      (htq x) (hq x)).real {ω | ∃ A : Finset V, A.card = j ∧
        outsideCount (A : Set V) ω ≤ r} ∂(Measure.pi fun _ => ν)) ≤
      (2 : ℝ)^r * (Nat.choose (Fintype.card V) j : ℝ) *
        graphonLaplace ν W (Fintype.card V / (8 * j : ℝ)) ^ j := by
  let μ := Measure.pi (fun _ : V => ν)
  let sides := (Finset.univ : Finset V).powersetCard j
  let E (A : Finset V) : Set (ArrivalSample V) := {ω | outsideCount (A : Set V) ω ≤ r}
  let P (S : Set (ArrivalSample V)) (x : V → X) :=
    (fixedTypeLaw (fixedTypeWeights W hSym x) (by positivity) (htq x) (hq x)).real S
  have hInt (S : Set (ArrivalSample V)) : Integrable (P S) μ :=
    integrable_of_mem_Icc (measurable_fixedTypeLaw_real hW hSym _ q hmq htq hq S)
      (fun x => ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hUnion : {ω | ∃ A : Finset V, A.card = j ∧ outsideCount (A : Set V) ω ≤ r} =
      ⋃ A ∈ sides, E A := by
    ext ω
    simp [sides, E]
  rw [hUnion]
  change (∫ x, P (⋃ A ∈ sides, E A) x ∂μ) ≤ _
  calc
    _ ≤ ∫ x, ∑ A ∈ sides, P (E A) x ∂μ :=
      integral_mono (hInt _) (integrable_finsetSum _ (fun A _ => hInt (E A)))
        (fun x => measureReal_biUnion_finset_le sides E)
    _ = ∑ A ∈ sides, ∫ x, P (E A) x ∂μ :=
      integral_finsetSum _ (fun A _ => hInt (E A))
    _ ≤ ∑ _ ∈ sides, (2 : ℝ)^r *
        graphonLaplace ν W (Fintype.card V / (8 * j : ℝ)) ^ j := by
      apply Finset.sum_le_sum
      intro A hA
      let Aset : Set V := A
      let sideFintype : Fintype Aset :=
        @Subtype.fintype V (· ∈ Aset) (fun a => Classical.propDecidable (a ∈ Aset)) _
      have hAj : @Fintype.card Aset sideFintype = j := by
        exact (Fintype.card_coe A).trans (Finset.mem_powersetCard.mp hA).2
      exact oneSide_integral_le hW hSym Aset hAj hj hSize r q hmq htq hq
    _ = _ := by
      simp [sides, Finset.card_powersetCard, nsmul_eq_mul]
      ring

set_option maxHeartbeats 550000 in
/-- The connected-cut event at a type-dependent time with pj > 1 is tested at 1/j.
The later cut is represented by max (1/j) p, which equals p on the event. -/
theorem intermediate_connected_cut_union_bound
    (hW : Measurable (Function.uncurry W)) (hSym : ∀ x y, W x y = W y x)
    (j r : ℕ) (hj : 0 < j) (hSize : 2 * j ≤ Fintype.card V)
    (p : (V → X) → ℝ) (hmp : Measurable p) {q : ℝ} (hpq : ∀ x, p x ≤ q) (hq : q ≤ 1) :
    let t := (j : ℝ)⁻¹
    let s := fun x => max t (p x)
    let B : Set (ArrivalSample V) := {ω | ∃ A : Finset V, A.card = j ∧
      ((cutGraph pairStatus 2 ω).induce (A : Set V)).Connected ∧
      (outsideNeighbors (A : Set V) (cutGraph pairStatus 2 ω)).ncard ≤ r}
    (∫ x : V → X, if 1 < p x * j then
      (fixedTypeLaw (fixedTypeWeights W hSym x) (q := s x) (by positivity)
        (le_max_left t (p x)) (max_le (inv_le_one_of_one_le₀
          (show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj)) ((hpq x).trans hq))).real B else 0 ∂(Measure.pi fun _ => ν)) ≤
    (2 : ℝ)^r * (Nat.choose (Fintype.card V) j : ℝ) *
      graphonLaplace ν W (Fintype.card V / (8 * j : ℝ)) ^ j := by
  intro t s B
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have ht₀ : 0 ≤ t := inv_nonneg.mpr hj'.le
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hs (x : V → X) : s x ≤ 1 := max_le ht₁ ((hpq x).trans hq)
  have hms : Measurable s := measurable_const.max hmp
  let μ := Measure.pi (fun _ : V => ν)
  let E : Set (ArrivalSample V) := {ω | ∃ A : Finset V, A.card = j ∧
    outsideCount (A : Set V) ω ≤ r}
  let P (C : Set (ArrivalSample V)) (x : V → X) :=
    (fixedTypeLaw (fixedTypeWeights W hSym x) ht₀ (le_max_left t (p x)) (hs x)).real C
  have hPm (C : Set (ArrivalSample V)) : Measurable (P C) :=
    measurable_fixedTypeLaw_real hW hSym ht₀ s hms (fun x => le_max_left _ _) hs C
  let f : (V → X) → ℝ := fun x => if 1 < p x * j then P B x else 0
  have hElig : MeasurableSet {x : V → X | 1 < p x * j} :=
    measurableSet_lt measurable_const (hmp.mul_const _)
  have hInt : Integrable f μ := by
    apply integrable_of_mem_Icc (Measurable.ite hElig (hPm B) measurable_const)
    · intro x
      split_ifs
      · exact ⟨measureReal_nonneg, measureReal_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hSub : B ⊆ E := by
    rintro ω ⟨A, hA, _, hn⟩
    refine ⟨A, hA, ?_⟩
    rw [outsideCount_eq_outsideNeighbors]
    apply (Set.ncard_le_ncard ?_).trans hn
    rintro v ⟨hv, i, hi, hadj⟩
    exact ⟨hv, i, hi, cutGraph_mono pairStatus ω (by decide : (1 : Fin 3) ≤ 2) hadj⟩
  change (∫ x, f x ∂μ) ≤ _
  calc
    _ ≤ ∫ x, P E x ∂μ :=
      integral_mono hInt (integrable_of_mem_Icc (hPm E) (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩))
        (fun x => by
          dsimp [f]
          split_ifs
          · exact measureReal_mono hSub
          · exact measureReal_nonneg)
    _ ≤ _ := intermediate_cut_union_bound hW hSym j r hj hSize s hms
      (fun x => le_max_left _ _) hs

/-- Eligibility makes the second cut equal to the original adaptive time, and forces qj > 1. -/
theorem intermediate_time_compare {p q : ℝ} {j : ℕ} (hj : 0 < j)
    (hpq : p ≤ q) (h : 1 < p * j) :
    max (j : ℝ)⁻¹ p = p ∧ 1 < q * j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  refine ⟨max_eq_right (le_of_lt ?_), h.trans_le (mul_le_mul_of_nonneg_right hpq hj'.le)⟩
  rw [← one_div, div_lt_iff₀ hj']
  exact h

open scoped Asymptotics Topology

private theorem choose_mul_laplace_pow_le (n j : ℕ) (hj : 0 < j) {L : ℝ} (hL : 0 ≤ L) :
    (n.choose j : ℝ) * L ^ j ≤ (Real.exp 1 * (n / (j : ℝ)) * L) ^ j := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hpow : (j : ℝ) ^ j ≠ 0 := pow_ne_zero _ hj0
  calc
    _ ≤ (n : ℝ) ^ j / j.factorial * L ^ j :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (pow_nonneg hL _)
    _ = ((j : ℝ) ^ j / j.factorial) * ((n / (j : ℝ)) * L) ^ j := by
      rw [mul_pow, div_pow]
      field_simp
    _ ≤ Real.exp j * ((n / (j : ℝ)) * L) ^ j :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j) (by positivity)
    _ = _ := by
      have hExp : Real.exp j = Real.exp 1 ^ j := by
        simpa only [mul_one] using Real.exp_nat_mul 1 j
      simp only [hExp, mul_assoc, mul_pow]

/-- The degree-tail condition gives a uniform geometric majorant for the intermediate
cut bounds. The index set may include just those sizes eligible at the adaptive time. -/
theorem intermediate_cut_geometric_sum_bound
    (hW : Measurable (Function.uncurry W))
    (htail : (fun t : ℝ => ν.real {x | graphonDegree ν W x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    ∃ γ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ (n r m : ℕ) (sizes : Finset ℕ),
      (∀ j ∈ sizes, 0 < j ∧ m ≤ j ∧ (j : ℝ) ≤ γ * n) →
      (∑ j ∈ sizes, (2 : ℝ)^r * (n.choose j : ℝ) *
        graphonLaplace ν W (n / (8 * j : ℝ)) ^ j) ≤ (2 : ℝ)^r * (1 / 2)^m / (1 - 1 / 2) := by
  have hRange (x : X) : graphonDegree ν W x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨graphonDegree_nonneg x, ?_⟩
    simpa [graphonDegree] using (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => (W x y).2.1) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun y => (W x y).2.2) (μ := ν))
  have hLimit : Filter.Tendsto (fun C : ℝ => C * graphonLaplace ν W C) Filter.atTop (𝓝 0) :=
    D5.S3.Analytic.Probability.DegreeTailLaplace.tendsto_mul_integral_exp_neg_degree_of_tail_isLittleO ν
      (measurable_graphonDegree hW) hRange htail
  have hE : 0 < Real.exp 1 := Real.exp_pos _
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp
    (hLimit.eventually (gt_mem_nhds (show 0 < 1 / (16 * Real.exp 1) by positivity)))
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let γ : ℝ := 1 / (8 * C)
  have hγ : γ ≤ 1 / 2 := by
    exact (div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)).2 (by linarith)
  refine ⟨γ, ⟨by dsimp [γ]; positivity, hγ⟩, ?_⟩
  intro n r m sizes hSizes
  have hPoint (j : ℕ) (hj : j ∈ sizes) :
      (2 : ℝ)^r * (n.choose j : ℝ) * graphonLaplace ν W (n / (8 * j : ℝ)) ^ j ≤
        (2 : ℝ)^r * (1 / 2)^j := by
    obtain ⟨hjpos, _, hSize⟩ := hSizes j hj
    let c : ℝ := n / (8 * j : ℝ)
    have hjpos' : 0 < (j : ℝ) := by exact_mod_cast hjpos
    have hCc : C ≤ c := by
      change (j : ℝ) ≤ (1 / (8 * C)) * n at hSize
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 8 * C)] at hSize
      exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [hSize])
    have hSmall : c * graphonLaplace ν W c < 1 / (16 * Real.exp 1) :=
      hC₀ _ ((le_max_left _ _).trans hCc)
    have hL : 0 ≤ graphonLaplace ν W c := integral_nonneg fun _ => (Real.exp_pos _).le
    have hRatio : Real.exp 1 * (n / (j : ℝ)) * graphonLaplace ν W c ≤ 1 / 2 := by
      have hScale : (n / (j : ℝ)) = 8 * c := by
        dsimp [c]
        field_simp
      have hSmall' := (lt_div_iff₀ (show 0 < 16 * Real.exp 1 by positivity)).1 hSmall
      rw [hScale]
      calc
        _ = (c * graphonLaplace ν W c * (16 * Real.exp 1)) / 2 := by ring
        _ ≤ 1 / 2 := (div_le_div_iff_of_pos_right (by norm_num)).2 hSmall'.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((choose_mul_laplace_pow_le n j hjpos hL).trans
        (pow_le_pow_left₀ (by positivity) hRatio _)) (by positivity)
  have hSub : sizes ⊆ Finset.Ico m (n + 1) := by
    intro j hj
    obtain ⟨_, hm, hSize⟩ := hSizes j hj
    have hle : (j : ℝ) ≤ n := hSize.trans
      ((mul_le_mul_of_nonneg_right (hγ.trans (by norm_num)) (Nat.cast_nonneg n)).trans_eq
        (one_mul _))
    exact Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_of_le (by exact_mod_cast hle)⟩
  calc
    _ ≤ ∑ j ∈ sizes, (2 : ℝ)^r * (1 / 2)^j := Finset.sum_le_sum hPoint
    _ ≤ ∑ j ∈ Finset.Ico m (n + 1), (2 : ℝ)^r * (1 / 2)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by positivity)

end D5.S3.Combinatorics.Graph.Graphon

end
