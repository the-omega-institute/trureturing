/- GID: D5/S3/Combinatorics/Graph/Graphon/KernelCutGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/KernelCutGap
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Connected kernels have a positive crossing integral uniformly over fractional balanced cuts. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Connected kernels have a positive crossing integral uniformly over fractional balanced cuts. -/

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Graphon

variable {ι : Type*} [Fintype ι]

/-- The sum of absolute differences between two vectors of cell masses. -/
noncomputable def rowError (p q : ι → ℝ) : ℝ := ∑ i, |p i - q i|

theorem fraction_mass_change (p q t : ι → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i, p i * t i) - ∑ i, q i * t i| ≤ rowError p q := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (ht i).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (ht i).2

/-- Changing cell masses while keeping the cut's fractions changes its crossing
weight by at most twice the sum of absolute cell-mass errors. -/
theorem step_cut_mass_change (p q t : ι → ℝ) (c : ι → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i ≤ 1) (hqs : ∑ i, q i ≤ 1)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ i j, c i j ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i, ∑ j, c i j * (p i * t i) * (p j * (1 - t j))) -
      ∑ i, ∑ j, c i j * (q i * t i) * (q j * (1 - t j))| ≤ 2 * rowError p q := by
  have hpoint (i j : ι) :
      |c i j * (p i * t i) * (p j * (1 - t j)) -
        c i j * (q i * t i) * (q j * (1 - t j))| ≤
        |p i - q i| * p j + q i * |p j - q j| := by
    have h : c i j * (p i * t i) * (p j * (1 - t j)) -
        c i j * (q i * t i) * (q j * (1 - t j)) =
        (c i j * t i * (1 - t j)) * ((p i - q i) * p j + q i * (p j - q j)) := by ring
    have hn : 0 ≤ c i j * t i * (1 - t j) :=
      mul_nonneg (mul_nonneg (hc i j).1 (ht i).1) (sub_nonneg.mpr (ht j).2)
    have hb : c i j * t i * (1 - t j) ≤ 1 := by
      have htj : 1 - t j ≤ 1 := sub_le_self 1 (ht j).1
      exact (mul_le_of_le_one_right (mul_nonneg (hc i j).1 (ht i).1) htj).trans
        ((mul_le_of_le_one_right (hc i j).1 (ht i).2).trans (hc i j).2)
    rw [h, abs_mul, abs_of_nonneg hn]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb).trans ?_
    calc
      |(p i - q i) * p j + q i * (p j - q j)| ≤
          |(p i - q i) * p j| + |q i * (p j - q j)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hp j), abs_of_nonneg (hq i)]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (|p i - q i| * p j + q i * |p j - q j|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpoint i j)
    _ = rowError p q * (∑ j, p j) + (∑ i, q i) * rowError p q := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rfl
    _ ≤ 2 * rowError p q := by
      have hn : 0 ≤ rowError p q := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [mul_le_of_le_one_right hn hps, mul_le_of_le_one_left hn hqs]

omit [Fintype ι] in
/-- Every split of an empirical cell mass can be written as a cut fraction. -/
theorem exists_cell_fractions (p a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, p i = a i + b i) :
    ∃ t : ι → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, a i = p i * t i) ∧ (∀ i, b i = p i * (1 - t i)) := by
  let t : ι → ℝ := fun i => a i / p i
  have hpn (i : ι) : 0 ≤ p i := by rw [hp]; exact add_nonneg (ha i) (hb i)
  have hleft (i : ι) : a i = p i * t i := by
    by_cases h : p i = 0
    · have hz := hp i
      rw [h] at hz ⊢
      rw [zero_mul]
      linarith [ha i, hb i]
    · dsimp [t]
      field_simp
  refine ⟨t, ?_, hleft, ?_⟩
  · intro i
    refine ⟨div_nonneg (ha i) (hpn i), ?_⟩
    by_cases h : p i = 0
    · simp [t, h]
    · exact (div_le_one (lt_of_le_of_ne (hpn i) (Ne.symm h))).mpr
        (by rw [hp]; linarith [hb i])
  · intro i
    rw [mul_sub, mul_one, ← hleft i, hp]
    ring


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every measurable cut with two non-null sides has positive crossing mass. -/
def KernelConnected (μ : Measure X) (W : X × X → ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → 0 < μ A → 0 < μ Aᶜ →
    0 < ∫ z in A ×ˢ Aᶜ, W z ∂(μ.prod μ)

/-- The crossing mass of a fractional cut. -/
noncomputable def fractionalCut (μ : Measure X) (W : X × X → ℝ) (f : X → ℝ) : ℝ :=
  ∫ z, W z * (f z.1 * (1 - f z.2)) ∂(μ.prod μ)

theorem fractionalCut_pos {W : X × X → ℝ} (hW : Measurable W)
    (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1) (hconn : KernelConnected μ W)
    (hspace : ∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧ 0 < μ Sᶜ)
    {f : X → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hleft : 0 < ∫ x, f x ∂μ) (hright : ∫ x, f x ∂μ < 1) :
    0 < fractionalCut μ W f := by
  let A : Set X := {x | 0 < f x}
  let B : Set X := {x | f x < 1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hB : MeasurableSet B := measurableSet_lt hf measurable_const
  have hfi : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hf01)
  have hAi : 0 < μ A := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hf01 x).1) hfi] at hleft
    simpa only [A, Function.support, Set.ofPred_mem_eq, lt_iff_le_and_ne,
      show ∀ x, 0 ≤ f x from fun x => (hf01 x).1, true_and, ne_comm] using hleft
  have hBi : 0 < μ B := by
    have hi : Integrable (fun x => 1 - f x) μ := (integrable_const 1).sub hfi
    have hp : 0 < ∫ x, (1 - f x) ∂μ := by
      rw [integral_sub (integrable_const 1) hfi]
      simpa using sub_pos.mpr hright
    rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hf01 x).2) hi] at hp
    have heq : Function.support (fun x => 1 - f x) = B := by
      ext x
      change 1 - f x ≠ 0 ↔ f x < 1
      rw [← sub_pos, lt_iff_le_and_ne, and_iff_right (sub_nonneg.mpr (hf01 x).2), ne_comm]
    exact heq ▸ hp
  have hn : ∀ z : X × X, 0 ≤ W z * (f z.1 * (1 - f z.2)) :=
    fun z => mul_nonneg (hW01 z).1
      (mul_nonneg (hf01 z.1).1 (sub_nonneg.mpr (hf01 z.2).2))
  have hi : Integrable (fun z : X × X => W z * (f z.1 * (1 - f z.2))) (μ.prod μ) := by
    apply Integrable.of_mem_Icc 0 1
    · exact (hW.mul ((hf.comp measurable_fst).mul
        (measurable_const.sub (hf.comp measurable_snd)))).aemeasurable
    · refine ae_of_all _ fun z => ⟨hn z, ?_⟩
      have hsub : 1 - f z.2 ≤ 1 := by linarith [(hf01 z.2).1]
      calc
        W z * (f z.1 * (1 - f z.2)) ≤ 1 * (1 * 1) :=
          mul_le_mul (hW01 z).2
            (mul_le_mul (hf01 z.1).2 hsub (sub_nonneg.mpr (hf01 z.2).2) zero_le_one)
            (mul_nonneg (hf01 z.1).1 (sub_nonneg.mpr (hf01 z.2).2)) zero_le_one
        _ = 1 := by simp
  by_contra! h
  have hz : (fun z : X × X => W z * (f z.1 * (1 - f z.2))) =ᵐ[μ.prod μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hn hi).mp
      (le_antisymm h (integral_nonneg hn))
  have hzero : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ A → z.2 ∈ B → W z = 0 := by
    filter_upwards [hz] with z hz ha hb
    have hp : 0 < f z.1 * (1 - f z.2) := mul_pos ha (sub_pos.mpr hb)
    exact (mul_eq_zero.mp hz).resolve_right hp.ne'
  have zeroCut (S : Set X) (hS : MeasurableSet S)
      (hzeroS : ∀ᵐ z ∂(μ.prod μ), z ∈ S ×ˢ Sᶜ → W z = 0) :
      ∫ z in S ×ˢ Sᶜ, W z ∂(μ.prod μ) = 0 := by
    rw [← integral_indicator (hS.prod hS.compl)]
    apply integral_eq_zero_of_ae
    filter_upwards [hzeroS] with z hz
    by_cases hmem : z ∈ S ×ˢ Sᶜ
    · simp [hmem, hz hmem]
    · simp [hmem]
  by_cases hAc : 0 < μ Aᶜ
  · refine (hconn A hA hAi hAc).ne' (zeroCut A hA ?_)
    filter_upwards [hzero] with z hz hzmem
    refine hz hzmem.1 ?_
    have hle : ¬ 0 < f z.2 := hzmem.2
    exact lt_of_le_of_lt (le_of_not_gt hle) zero_lt_one
  have haeA : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ A := by
    rw [ae_iff]
    have heq : {z : X × X | z.1 ∉ A} = Aᶜ ×ˢ univ := by ext; simp
    rw [heq, Measure.prod_prod, (le_antisymm (le_of_not_gt hAc) bot_le), zero_mul]
  by_cases hBc : 0 < μ Bᶜ
  · refine (hconn Bᶜ hB.compl hBc (by simpa using hBi)).ne'
      (zeroCut Bᶜ hB.compl ?_)
    filter_upwards [hzero, haeA] with z hz ha hzmem
    exact hz ha (by simpa using hzmem.2)
  have haeB : ∀ᵐ z ∂(μ.prod μ), z.2 ∈ B := by
    rw [ae_iff]
    have heq : {z : X × X | z.2 ∉ B} = univ ×ˢ Bᶜ := by ext; simp
    rw [heq, Measure.prod_prod, (le_antisymm (le_of_not_gt hBc) bot_le), mul_zero]
  obtain ⟨S, hS, hSi, hSci⟩ := hspace
  refine (hconn S hS hSi hSci).ne' (zeroCut S hS ?_)
  filter_upwards [hzero, haeA, haeB] with z hz ha hb _
  exact hz ha hb


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private abbrev DensityDual (μ : Measure X) := WeakDual ℝ (Lp ℝ 2 μ)

private noncomputable def density (d : DensityDual μ) : Lp ℝ 2 μ :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual d)

private noncomputable def moment (d : DensityDual μ) (S : Set X) (hS : MeasurableSet S) : ℝ :=
  d (indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ))

private theorem continuous_moment (S : Set X) (hS : MeasurableSet S) :
    Continuous (fun d : DensityDual μ => moment d S hS) :=
  WeakDual.eval_continuous _

private theorem moment_eq (d : DensityDual μ) (S : Set X) (hS : MeasurableSet S) :
    moment d S hS = ∫ x in S, density d x ∂μ := by
  rw [moment, ← L2.inner_indicatorConstLp_one hS (measure_ne_top μ S), real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply.symm

private def admissible (μ : Measure X) [IsProbabilityMeasure μ] (γ : ℝ) : Set (DensityDual μ) :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩
    ((⋂ (S : Set X) (hS : MeasurableSet S),
        (fun d => moment d S hS) ⁻¹' Icc 0 (μ.real S)) ∩
      (fun d => moment d univ MeasurableSet.univ) ⁻¹' Icc γ (1 - γ))

private theorem admissible_compact (γ : ℝ) : IsCompact (admissible μ γ) := by
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) 1).inter_right
  refine IsClosed.inter (isClosed_iInter fun S => isClosed_iInter fun hS => ?_) ?_
  · exact isClosed_Icc.preimage (continuous_moment S hS)
  · exact isClosed_Icc.preimage (continuous_moment univ MeasurableSet.univ)

private theorem density_integrable (d : DensityDual μ) : Integrable (density d) μ :=
  integrableOn_univ.mp (integrableOn_Lp_of_measure_ne_top (density d) (by norm_num)
    (measure_ne_top μ univ))

private theorem exists_density_representative {γ : ℝ} {d : DensityDual μ}
    (hd : d ∈ admissible μ γ) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      f =ᵐ[μ] density d ∧ (∫ x, f x ∂μ) ∈ Icc γ (1 - γ) := by
  have hint := density_integrable d
  have hbounds (S : Set X) (hS : MeasurableSet S) :
      (∫ x in S, density d x ∂μ) ∈ Icc 0 (μ.real S) := by
    rw [← moment_eq d S hS]
    exact mem_iInter.mp (mem_iInter.mp hd.2.1 S) hS
  have hnonneg : (0 : X → ℝ) ≤ᵐ[μ] density d := by
    refine ae_le_of_forall_setIntegral_le (integrable_const 0) hint fun S hS _ => ?_
    simpa using (hbounds S hS).1
  have hone : (density d : X → ℝ) ≤ᵐ[μ] 1 := by
    refine ae_le_of_forall_setIntegral_le hint (integrable_const 1) fun S hS _ => ?_
    simpa [setIntegral_const] using (hbounds S hS).2
  let g := hint.aestronglyMeasurable.mk (density d)
  let f : X → ℝ := fun x => max 0 (min 1 (g x))
  have hfae : f =ᵐ[μ] density d := by
    filter_upwards [hnonneg, hone, hint.aestronglyMeasurable.ae_eq_mk] with x h0 h1 hg
    change max 0 (min 1 (g x)) = density d x
    change density d x = g x at hg
    change 0 ≤ density d x at h0
    change density d x ≤ 1 at h1
    rw [← hg, min_eq_right h1, max_eq_right h0]
  refine ⟨f, measurable_const.max (measurable_const.min
    hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hfae, ?_⟩
  rw [integral_congr_ae hfae, ← setIntegral_univ, ← moment_eq d univ MeasurableSet.univ]
  exact hd.2.2

omit [IsProbabilityMeasure μ] in
private theorem fractionalCut_congr {W : X × X → ℝ} {f g : X → ℝ}
    (hfg : f =ᵐ[μ] g) : fractionalCut μ W f = fractionalCut μ W g := by
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp hfg,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hfg] with z h1 h2
  change f z.1 = g z.1 at h1
  change f z.2 = g z.2 at h2
  rw [h1, h2]

/-- A finite linear combination of measurable rectangle indicators. -/
noncomputable def rectangleKernel (m : ℕ) (c : Fin m → ℝ) (S T : Fin m → Set X) :
    X × X → ℝ := fun z => ∑ i, (S i ×ˢ T i).indicator (fun _ => c i) z

private theorem rectangleKernel_integrable {m : ℕ} (c : Fin m → ℝ)
    {S T : Fin m → Set X} (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i)) :
    Integrable (rectangleKernel m c S T) (μ.prod μ) :=
  integrable_finsetSum _ fun i _ => (integrable_const _).indicator ((hS i).prod (hT i))

private theorem fractionalCut_rectangleKernel {m : ℕ} (c : Fin m → ℝ)
    {S T : Fin m → Set X} (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i))
    {f : X → ℝ} (hf : Integrable f μ) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    fractionalCut μ (rectangleKernel m c S T) f =
      ∑ i, c i * ((∫ x in S i, f x ∂μ) * (μ.real (T i) - ∫ x in T i, f x ∂μ)) := by
  let weight : X × X → ℝ := fun z => f z.1 * (1 - f z.2)
  have hi : Integrable weight (μ.prod μ) := hf.mul_prod ((integrable_const 1).sub hf)
  have hw : ∀ᵐ z ∂(μ.prod μ), ‖weight z‖ ≤ (1 : ℝ) := by
    apply ae_of_all
    intro z
    have hl := hf01 z.1
    have hr := hf01 z.2
    have h : 1 - f z.2 ≤ 1 := by linarith [hr.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl.1 (sub_nonneg.mpr hr.2))]
    simpa using mul_le_mul hl.2 h (sub_nonneg.mpr hr.2) zero_le_one
  simp only [fractionalCut, rectangleKernel, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have heq (z : X × X) : (S i ×ˢ T i).indicator (fun _ => c i) z * weight z =
        (S i ×ˢ T i).indicator (fun z => c i * weight z) z := by
      by_cases h : z ∈ S i ×ˢ T i <;> simp [h]
    change (∫ z, (S i ×ˢ T i).indicator (fun _ => c i) z * weight z ∂(μ.prod μ)) = _
    simp_rw [heq]
    rw [integral_indicator ((hS i).prod (hT i)), integral_const_mul]
    change c i * (∫ z in S i ×ˢ T i, f z.1 * (1 - f z.2) ∂(μ.prod μ)) = _
    rw [setIntegral_prod_mul (μ := μ) (ν := μ) f (fun x => 1 - f x) (S i) (T i),
      integral_sub (integrable_const 1).integrableOn hf.integrableOn]
    simp
  · intro i _
    exact ((integrable_const (c i)).indicator ((hS i).prod (hT i))).mul_bdd
      hi.aestronglyMeasurable hw

theorem fractionalCut_diff_le {W U : X × X → ℝ}
    (hW : Integrable W (μ.prod μ)) (hU : Integrable U (μ.prod μ))
    {f : X → ℝ} (hf : Integrable f μ) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    |fractionalCut μ W f - fractionalCut μ U f| ≤ ∫ z, |W z - U z| ∂(μ.prod μ) := by
  let weight : X × X → ℝ := fun z => f z.1 * (1 - f z.2)
  have hi : Integrable weight (μ.prod μ) := hf.mul_prod ((integrable_const 1).sub hf)
  have hw (z : X × X) : |weight z| ≤ 1 := by
    have hl := hf01 z.1
    have hr := hf01 z.2
    have h : 1 - f z.2 ≤ 1 := by linarith [hr.1]
    rw [abs_of_nonneg (mul_nonneg hl.1 (sub_nonneg.mpr hr.2))]
    simpa using mul_le_mul hl.2 h (sub_nonneg.mpr hr.2) zero_le_one
  have hmul {V : X × X → ℝ} (hV : Integrable V (μ.prod μ)) :
      Integrable (fun z => V z * weight z) (μ.prod μ) :=
    hV.mul_bdd hi.aestronglyMeasurable (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hw z)
  change |(∫ z, W z * weight z ∂(μ.prod μ)) -
    (∫ z, U z * weight z ∂(μ.prod μ))| ≤ _
  rw [← integral_sub (hmul hW) (hmul hU)]
  simp_rw [← sub_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg ?_ (hW.sub hU).abs ?_)
  · exact ae_of_all _ fun z => abs_nonneg _
  · exact ae_of_all _ fun z => by
      change |(W z - U z) * weight z| ≤ |W z - U z|
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hw z) (abs_nonneg (W z - U z))

/-- Positive crossing mass has a uniform gap, given density of rectangle kernels in L1. -/
theorem uniform_fractionalCut_gap {W : X × X → ℝ} (hW : Measurable W)
    (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1) (hconn : KernelConnected μ W)
    (hspace : ∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧ 0 < μ Sᶜ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℝ) (S T : Fin m → Set X),
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, MeasurableSet (T i)) ∧
       (∫ z, |W z - rectangleKernel m c S T z| ∂(μ.prod μ)) < ε)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : X → ℝ), Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      (∫ x, f x ∂μ) ∈ Icc γ (1 - γ) → ρ ≤ fractionalCut μ W f := by
  have hWi : Integrable W (μ.prod μ) :=
    Integrable.of_mem_Icc 0 1 hW.aemeasurable (ae_of_all _ hW01)
  let F : DensityDual μ → ℝ := fun d => fractionalCut μ W (density d)
  have hc : ContinuousOn F (admissible μ γ) := by
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro u hu
    obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
    obtain ⟨m, c, S, T, hS, hT, hclose⟩ := happrox ε hε
    let G : DensityDual μ → ℝ := fun d =>
      ∑ i, c i * (moment d (S i) (hS i) * (μ.real (T i) - moment d (T i) (hT i)))
    refine ⟨G, ?_, ?_⟩
    · exact (continuous_finsetSum _ fun i _ => continuous_const.mul
        ((continuous_moment (S i) (hS i)).mul
          (continuous_const.sub (continuous_moment (T i) (hT i))))).continuousOn
    · intro d hd
      apply hsub
      change dist (F d) (G d) < ε
      obtain ⟨f, hfm, hb, heq, _⟩ := exists_density_representative hd
      have hfi := Integrable.of_mem_Icc 0 1 hfm.aemeasurable (ae_of_all μ hb)
      have hmoment (A : Set X) (hA : MeasurableSet A) :
          moment d A hA = ∫ x in A, f x ∂μ := by
        rw [moment_eq]
        exact setIntegral_congr_ae hA (heq.symm.mono fun _ h _ => h)
      have hG : G d = fractionalCut μ (rectangleKernel m c S T) f := by
        rw [fractionalCut_rectangleKernel c hS hT hfi hb]
        simp only [G, hmoment]
      rw [hG, Real.dist_eq, show F d = fractionalCut μ W f from
        (fractionalCut_congr heq).symm]
      exact (fractionalCut_diff_le hWi (rectangleKernel_integrable c hS hT) hfi hb).trans_lt hclose
  have hpos (d : DensityDual μ) (hd : d ∈ admissible μ γ) : 0 < F d := by
    obtain ⟨f, hfm, hb, heq, hm⟩ := exists_density_representative hd
    rw [show F d = fractionalCut μ W f from (fractionalCut_congr heq).symm]
    exact fractionalCut_pos hW hW01 hconn hspace hfm hb (hγ.trans_le hm.1)
      (hm.2.trans_lt (sub_lt_self _ hγ))
  have hoftest (f : X → ℝ) (hfm : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1)
      (hm : (∫ x, f x ∂μ) ∈ Icc γ (1 - γ)) :
      ∃ d ∈ admissible μ γ, F d = fractionalCut μ W f := by
    have hmem : MemLp f 2 μ :=
      memLp_of_bounded (ae_of_all μ hb) hfm.aestronglyMeasurable 2
    let g := hmem.toLp f
    let d : DensityDual μ := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ g)
    have hd : density d = g := by simp [density, d]
    have heq : (density d : X → ℝ) =ᵐ[μ] f := by rw [hd]; exact hmem.coeFn_toLp
    have hn : ‖g‖ ≤ 1 := by
      have hs : ∀ᵐ x ∂μ, ‖g x‖ ≤ (1 : ℝ) := by
        filter_upwards [hmem.coeFn_toLp] with x hx
        change g x = f x at hx
        rw [hx, Real.norm_eq_abs, abs_of_nonneg (hb x).1]
        exact (hb x).2
      have hμ : (measureUnivNNReal μ : ℝ) = 1 := by
        change (μ univ).toReal = 1
        simp
      simpa [hμ] using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hs
    have hmoment (A : Set X) (hA : MeasurableSet A) :
        moment d A hA = ∫ x in A, f x ∂μ := by
      rw [moment_eq]
      exact setIntegral_congr_ae hA (heq.mono fun _ h _ => h)
    refine ⟨d, ⟨?_, ?_, ?_⟩, fractionalCut_congr heq⟩
    · change dist (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) g) 0 ≤ 1
      simpa using hn
    · refine mem_iInter.mpr fun A => mem_iInter.mpr fun hA => ?_
      change moment d A hA ∈ Icc 0 (μ.real A)
      rw [hmoment]
      constructor
      · exact setIntegral_nonneg hA fun x _ => (hb x).1
      · have hfi := Integrable.of_mem_Icc 0 1 hfm.aemeasurable (ae_of_all μ hb)
        have h := setIntegral_mono_on hfi.integrableOn (integrable_const (1 : ℝ)).integrableOn hA
          (fun x _ => (hb x).2)
        simpa [setIntegral_const] using h
    · change moment d univ MeasurableSet.univ ∈ Icc γ (1 - γ)
      rwa [hmoment, setIntegral_univ]
  by_cases hne : (admissible μ γ).Nonempty
  · obtain ⟨d, hd, hmin⟩ := (admissible_compact γ).exists_isMinOn hne hc
    refine ⟨F d, hpos d hd, fun f hfm hb hm => ?_⟩
    obtain ⟨e, he, hF⟩ := hoftest f hfm hb hm
    exact (hmin he).trans_eq hF
  · refine ⟨1, zero_lt_one, fun f hfm hb hm => ?_⟩
    obtain ⟨e, he, _⟩ := hoftest f hfm hb hm
    exact (hne ⟨e, he⟩).elim


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

/-- On each half-open dyadic interval, this gives its left endpoint index.
The endpoint one has its own cell. -/
noncomputable def dyadicCell (k : ℕ) (x : I) : Fin (2 ^ k + 1) :=
  ⟨⌊((2 ^ k : ℕ) : ℝ) * (x : ℝ)⌋₊, by
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_of_le (mul_le_of_le_one_right
      (show 0 ≤ ((2 ^ k : ℕ) : ℝ) by positivity) x.2.2)⟩

theorem measurable_dyadicCell (k : ℕ) : Measurable (dyadicCell k) := by
  apply measurable_to_countable'
  intro i
  have h : dyadicCell k ⁻¹' {i} =
      (fun x : I => ⌊((2 ^ k : ℕ) : ℝ) * (x : ℝ)⌋₊) ⁻¹' {i.val} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, ← Fin.val_inj]
    rfl
  rw [h]
  exact (measurableSet_singleton _).preimage
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

/-- The point at which a continuous approximation is sampled for each cell. -/
noncomputable def dyadicPoint (k : ℕ) (i : Fin (2 ^ k + 1)) : I :=
  ⟨(i.val : ℝ) / ((2 ^ k : ℕ) : ℝ), by
    have h : (i.val : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨by positivity, (div_le_one (by positivity)).mpr h⟩⟩

theorem dist_dyadicPoint_lt (k : ℕ) (x : I) :
    dist x (dyadicPoint k (dyadicCell k x)) < 1 / ((2 ^ k : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hn : 0 ≤ ((2 ^ k : ℕ) : ℝ) * (x : ℝ) := mul_nonneg hp.le x.2.1
  change |(x : ℝ) - (⌊((2 ^ k : ℕ) : ℝ) * (x : ℝ)⌋₊ : ℝ) /
    ((2 ^ k : ℕ) : ℝ)| < 1 / ((2 ^ k : ℕ) : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
    (by simpa [mul_comm] using Nat.floor_le hn)))]
  apply (lt_div_iff₀ hp).mpr
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  have hf := Nat.lt_floor_add_one (((2 ^ k : ℕ) : ℝ) * (x : ℝ))
  linarith

set_option maxHeartbeats 650000 in
/-- A bounded kernel admits bounded dyadic step approximants in L1. -/
theorem exists_dyadic_L1 {W : I × I → ℝ} (hW : Measurable W)
    (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin (2 ^ k + 1) → Fin (2 ^ k + 1) → ℝ),
      (∀ i j, c i j ∈ Icc (0 : ℝ) 1) ∧
      (∫ z, |W z - c (dyadicCell k z.1) (dyadicCell k z.2)|
        ∂((volume : Measure I).prod volume)) < ε := by
  let ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hWi : Integrable W ν :=
    Integrable.of_mem_Icc 0 1 hW.aemeasurable (Filter.Eventually.of_forall hW01)
  obtain ⟨g, hg, hGi⟩ := hWi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 4) (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hk' : 1 / ((2 ^ k : ℕ) : ℝ) < δ := by
    simpa [Nat.cast_pow, one_div, inv_pow] using hk
  let c (i j : Fin (2 ^ k + 1)) := max 0 (min 1 (g (dyadicPoint k i, dyadicPoint k j)))
  refine ⟨k, c, fun i j => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  let U : I × I → ℝ := fun z => c (dyadicCell k z.1) (dyadicCell k z.2)
  have hpoint (z : I × I) : |W z - U z| ≤ |W z - g z| + ε / 4 := by
    let y := (dyadicPoint k (dyadicCell k z.1), dyadicPoint k (dyadicCell k z.2))
    have hy : dist z y < δ := by
      change max (dist z.1 y.1) (dist z.2 y.2) < δ
      exact max_lt ((dist_dyadicPoint_lt k z.1).trans hk')
        ((dist_dyadicPoint_lt k z.2).trans hk')
    have hb : |g z - g y| < ε / 4 := by simpa [Real.dist_eq] using huc hy
    have hclamp : |W z - U z| ≤ |W z - g y| := by
      change |W z - max 0 (min 1 (g y))| ≤ |W z - g y|
      rcases le_or_gt (g y) 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0,
          abs_of_nonneg (sub_nonneg.mpr (hW01 z).1),
          abs_of_nonneg (sub_nonneg.mpr (h0.trans (hW01 z).1))]
        linarith
      rcases le_or_gt (g y) 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right h0.le]
      · rw [min_eq_left h1.le, max_eq_right zero_le_one,
          abs_of_nonpos (sub_nonpos.mpr (hW01 z).2),
          abs_of_nonpos (sub_nonpos.mpr ((hW01 z).2.trans h1.le))]
        linarith
    refine hclamp.trans ?_
    exact (abs_sub_le (W z) (g z) (g y)).trans (add_le_add_right hb.le _)
  have h := integral_mono_of_nonneg (μ := ν) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((hWi.sub hGi).abs.add (integrable_const (ε / 4))) (Filter.Eventually.of_forall hpoint)
  change (∫ z, |W z - U z| ∂ν) ≤ ∫ z, (|W z - g z| + ε / 4) ∂ν at h
  have hi : Integrable (fun z => |W z - g z|) ν := (hWi.sub hGi).abs
  rw [integral_add hi (integrable_const (ε / 4)), integral_const] at h
  have hν : ν.real univ = 1 := by simp [Measure.real]
  simp only [hν, smul_eq_mul, one_mul] at h
  have hg' : (∫ z, |W z - g z| ∂ν) ≤ ε / 2 := by
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hg
  exact h.trans_lt (by linarith)


end D5.S3.Combinatorics.Graph.Graphon

end

section

open MeasureTheory Set
open scoped BigOperators ENNReal unitInterval

namespace D5.S3.Combinatorics.Graph.Graphon

private theorem unitInterval_has_nontrivial_cut :
    ∃ A : Set I, MeasurableSet A ∧ 0 < volume A ∧ 0 < volume Aᶜ := by
  let x : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨Iic x, measurableSet_Iic, ?_, ?_⟩
  · rw [unitInterval.volume_Iic]
    norm_num [x, ENNReal.ofReal_pos]
  · rw [compl_Iic, unitInterval.volume_Ioi]
    norm_num [x, ENNReal.ofReal_pos]

private theorem dyadic_rectangleKernel (k : ℕ)
    (c : Fin (2 ^ k + 1) → Fin (2 ^ k + 1) → ℝ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (S T : Fin m → Set I),
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, MeasurableSet (T i)) ∧
      rectangleKernel m a S T = fun z => c (dyadicCell k z.1) (dyadicCell k z.2) := by
  classical
  let Y := Fin (2 ^ k + 1) × Fin (2 ^ k + 1)
  let m := Fintype.card Y
  let e : Y ≃ Fin m := Fintype.equivFin Y
  let S (i : Fin m) := dyadicCell k ⁻¹' {(e.symm i).1}
  let T (i : Fin m) := dyadicCell k ⁻¹' {(e.symm i).2}
  let a (i : Fin m) := c (e.symm i).1 (e.symm i).2
  refine ⟨m, a, S, T, fun i => (measurableSet_singleton _).preimage (measurable_dyadicCell k),
    fun i => (measurableSet_singleton _).preimage (measurable_dyadicCell k), ?_⟩
  funext z
  let j := e (dyadicCell k z.1, dyadicCell k z.2)
  have heq (i : Fin m) : z ∈ S i ×ˢ T i ↔ i = j := by
    change dyadicCell k z.1 ∈ ({(e.symm i).1} : Set _) ∧
      dyadicCell k z.2 ∈ ({(e.symm i).2} : Set _) ↔ _
    simp only [mem_singleton_iff]
    rw [← Prod.mk.injEq]
    exact ⟨fun h => by simpa [j] using (congrArg e h).symm,
      fun h => by subst i; simp [j]⟩
  unfold rectangleKernel
  rw [Finset.sum_eq_single j]
  · rw [indicator_of_mem ((heq j).mpr rfl)]
    simp [a, j]
  · intro i _ hij
    exact indicator_of_notMem (mt (heq i).mp hij) _
  · simp

/-- The uniform gap for all fractional cuts of a connected graphon. -/
theorem unitInterval_uniform_fractionalCut_gap {W : I × I → ℝ} (hW : Measurable W)
    (hW01 : ∀ z, W z ∈ Icc (0 : ℝ) 1) (hconn : KernelConnected volume W)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : I → ℝ), Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      (∫ x, f x ∂volume) ∈ Icc γ (1 - γ) → ρ ≤ fractionalCut volume W f := by
  apply uniform_fractionalCut_gap hW hW01 hconn unitInterval_has_nontrivial_cut _ hγ
  intro ε hε
  obtain ⟨k, c, _, hclose⟩ := exists_dyadic_L1 hW hW01 hε
  obtain ⟨m, a, S, T, hS, hT, heq⟩ := dyadic_rectangleKernel k c
  exact ⟨m, a, S, T, hS, hT, by simpa only [heq] using hclose⟩


end D5.S3.Combinatorics.Graph.Graphon

end
