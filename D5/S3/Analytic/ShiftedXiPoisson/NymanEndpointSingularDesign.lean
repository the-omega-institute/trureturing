/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Construct a singular Nyman grid ending at depth one for every odd size. -/

import D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient

/-! Odd finite Nyman sampling designs can be singular at the right endpoint.
The proof varies the first node after continuously extending the scaled coefficient at zero. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Polynomial
open scoped BigOperators

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign

open TranslatedSamplingCoefficient
  (translationCoeff translationCoeff_formula translated_sampling_classification)
open PositiveMultiplicitySamples
  (kernel kernel_formula continuousAt_kernel positive_samples_collision_of_odd
    positive_samples_injective_iff)
open AnchoredMultiplicitySamples
  (depth depth_strict finiteMultiplicityWeights)
open MultiplicityInversion (multiplicityCoefficient)

private theorem depth_open {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    depth k ∈ Ioo (0 : ℝ) 1 := by
  have h₀ : depth 0 = 0 := by norm_num [depth]
  have h₁ : depth 1 = 1 := by norm_num [depth]
  exact ⟨h₀ ▸ depth_strict ⟨le_rfl, zero_le_one⟩ ⟨hk.1.le, hk.2.le⟩ hk.1,
    h₁ ▸ depth_strict ⟨hk.1.le, hk.2.le⟩ ⟨zero_le_one, le_rfl⟩ hk.2⟩

private theorem negative_endpoint (n : ℕ) (hn : Even (n+1)) :
    ∃ (x : Fin (n+2) → ℝ), StrictMono x ∧ 0 < x 0 ∧ x (Fin.last (n+1)) = 1 ∧
      translationCoeff n x 0 < 0 := by
  obtain ⟨k, hkmono, hk, w, v, hne, _, _, heq⟩ :=
    positive_samples_collision_of_odd hn (Nat.succ_pos n)
  let r : Fin (n+2) → ℝ := depth ∘ k
  have hr (i : Fin (n+2)) : r i ∈ Ioo (0 : ℝ) 1 := depth_open (hk i)
  have hrmono : StrictMono r := by
    intro i j hij
    exact depth_strict ⟨(hk i).1.le, (hk i).2.le⟩ ⟨(hk j).1.le, (hk j).2.le⟩ (hkmono hij)
  let a := r 0
  let u (i : Fin (n+2)) := r i - a
  have humono : StrictMono u := fun _ _ h => sub_lt_sub_right (hrmono h) _
  have hu0 : u 0 = 0 := sub_self _
  have ha : 0 < a := (hr 0).1
  let b := 1 - u (Fin.last (n+1))
  have hab : a < b := by
    have h := (hr (Fin.last (n+1))).2
    dsimp [b, u]
    linarith
  have hmax : u (Fin.last (n+1)) < 1 := by dsimp [b] at hab; linarith
  have hnodes : (fun i => a + u i) = r := funext fun i => by dsimp [u]; ring
  have hnoninj : ¬Function.Injective (fun (z : Fin (n+2) → ℝ) i =>
      multiplicityCoefficient (finiteMultiplicityWeights z) (k i)) :=
    fun h => hne (h (funext heq))
  have htop :
      (Lagrange.interpolate Finset.univ r
        (fun i => (1 + Real.sqrt (1 - r i)) ^ 2 / (r i) ^ 2)).coeff (n+1) = 0 := by
    apply not_ne_iff.mp
    apply mt (positive_samples_injective_iff (Nat.succ_pos n) k hkmono
      (fun i => ⟨(hk i).1, (hk i).2.le⟩)).mpr hnoninj
  obtain ⟨hformula, hslope, _⟩ := translated_sampling_classification n hn u humono hu0 hmax
  have hzero := hformula a ⟨ha, hab.le⟩
  simp_rw [show ∀ i, a + u i = r i from fun i => congrFun hnodes i] at hzero
  rw [htop] at hzero
  have hneg := hslope a ⟨ha, hab.le⟩ b ⟨ha.trans hab, le_rfl⟩ hab
  rw [hzero, sub_zero] at hneg
  have hbound : -2 * (n + 2 : ℝ) * (b - a) < 0 :=
    mul_neg_of_neg_of_pos (by
      have hs : (0 : ℝ) < n + 2 := by positivity
      linarith) (sub_pos.mpr hab)
  let x (i : Fin (n+2)) := b + u i
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [x]
    linarith [humono hij]
  · simpa [x, hu0] using ha.trans hab
  · dsimp [x, b]; ring
  · simpa only [translationCoeff, x, zero_add] using hneg.trans_lt hbound

private theorem update_mono {n : ℕ} (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : t < x 1) : StrictMono (Function.update x 0 t) := by
  intro i j hij
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
  rw [Function.update_of_ne hj]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Function.update_self]
    apply ht.trans_le (hx.monotone _)
    exact Fin.le_iff_val_le_val.mpr (by
      have hval := Fin.lt_def.mp hij
      change (Fin.val (1 : Fin (n+2))) ≤ j.val
      simpa only [Fin.val_one, Fin.val_zero, Nat.succ_le_iff] using hval)
  · rw [Function.update_of_ne hi]
    exact hx hij

private def nodes {n : ℕ} (x : Fin (n+2) → ℝ) (t : ℝ) : Fin (n + 2) → ℝ :=
  Function.update x 0 t

private def den {n : ℕ} (x : Fin (n+2) → ℝ) (t : ℝ) (i : Fin (n+2)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (nodes x t i - nodes x t j)

private theorem continuous_nodes {n : ℕ} (x : Fin (n+2) → ℝ) (i : Fin (n+2)) :
    Continuous (fun t => nodes x t i) := by
  by_cases h : i = 0
  · subst i
    simp only [nodes, Function.update_self]
    fun_prop
  · simpa [nodes, Function.update_of_ne h] using continuous_const (y := x i)

private theorem continuous_den {n : ℕ} (x : Fin (n+2) → ℝ) (i : Fin (n+2)) :
    Continuous (fun t => den x t i) := by
  unfold den
  exact continuous_finsetProd _ fun j _ => (continuous_nodes x i).sub (continuous_nodes x j)

private theorem den_ne_zero {n : ℕ} (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : t < x 1) (i : Fin (n+2)) : den x t i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr fun he => (Finset.ne_of_mem_erase hj) ((update_mono x hx ht).injective he).symm

private def coefficient {n : ℕ} (x : Fin (n+2) → ℝ) (t : ℝ) : ℝ :=
  translationCoeff n (nodes x t) 0

private theorem coefficient_eq_sum {n : ℕ} (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : t < x 1) :
    coefficient x t = ∑ i, kernel (nodes x t i) / den x t i := by
  unfold coefficient den
  simpa only [zero_add] using translationCoeff_formula n (nodes x t) (update_mono x hx ht) 0


private def scaledCoefficient {n : ℕ} (x : Fin (n+2) → ℝ) (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t)) ^ 2 / den x t 0 +
    ∑ i ∈ Finset.univ.erase 0, t ^ 2 * (kernel (x i) / den x t i)

private theorem scaledCoefficient_eq {n : ℕ} (x : Fin (n+2) → ℝ)
    (hx : StrictMono x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ht₁ : t < x 1) :
    scaledCoefficient x t = t ^ 2 * coefficient x t := by
  rw [scaledCoefficient, coefficient_eq_sum x hx ht₁,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+2))), mul_add, Finset.mul_sum]
  congr 1
  · rw [show nodes x t 0 = t from Function.update_self _ _ _,
      kernel_formula ht]
    field_simp [ht.1.ne', den_ne_zero x hx ht₁ 0]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [show nodes x t i = x i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]

private theorem scaledCoefficient_continuousOn {n : ℕ} (x : Fin (n+2) → ℝ)
    (hx : StrictMono x) (hx₁ : x 0 < x 1) :
    ContinuousOn (scaledCoefficient x) (Icc (0 : ℝ) (x 0)) := by
  have hden i (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (x 0)) : den x t i ≠ 0 :=
    den_ne_zero x hx (ht.2.trans_lt hx₁) i
  have hNum : Continuous (fun t : ℝ => (1 + Real.sqrt (1 - t)) ^ 2) := by fun_prop
  have hRecip i : ContinuousOn (fun t => (kernel (x i) : ℝ) / den x t i) (Icc 0 (x 0)) :=
    continuousOn_const.div (continuous_den x i).continuousOn (hden i)
  have hsq : ContinuousOn (fun t : ℝ => t ^ 2) (Icc 0 (x 0)) := by fun_prop
  unfold scaledCoefficient
  refine (hNum.continuousOn.div (continuous_den x 0).continuousOn (hden 0)).add ?_
  exact continuousOn_finsetSum _ (fun i _ => hsq.mul (hRecip i))

private theorem scaledCoefficient_zero_pos {n : ℕ} (hn : Even (n+1))
    (x : Fin (n+2) → ℝ) (hx : StrictMono x) (hx₀ : 0 < x 0) :
    0 < scaledCoefficient x 0 := by
  have hden₀ : 0 < den x 0 0 := by
    unfold den
    simp only [nodes, Function.update_self, zero_sub, Finset.prod_neg]
    rw [show ((Finset.univ : Finset (Fin (n+2))).erase 0).card = n + 1 by simp,
      hn.neg_one_pow, one_mul]
    apply Finset.prod_pos
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hx₀.trans_le (hx.monotone (Fin.zero_le _))
  simpa [scaledCoefficient] using (div_pos (by norm_num : (0 : ℝ) < 4) hden₀)

/-- Every design size of the form `n + 2` with `n + 1` even admits a strictly
increasing positive depth array ending at one whose leading coefficient vanishes. -/
theorem singular_right_endpoint_exists (n : ℕ) (hn : Even (n + 1)) :
    ∃ (x : Fin (n + 2) → ℝ), StrictMono x ∧ 0 < x 0 ∧ x (Fin.last (n + 1)) = 1 ∧
      translationCoeff n x 0 = 0 := by
  obtain ⟨x, hx, h0, hlast, hneg⟩ := negative_endpoint n hn
  have hx₁ : x 0 < x 1 := hx (Fin.one_pos' (n := n+1))
  have hxle : x 0 ≤ 1 := hlast ▸ hx.monotone (Fin.zero_le _)
  have hneg' : scaledCoefficient x (x 0) < 0 := by
    rw [scaledCoefficient_eq x hx ⟨h0, hxle⟩ hx₁]
    have hc : coefficient x (x 0) < 0 := by
      simpa [coefficient, nodes, Function.update_eq_self] using hneg
    exact mul_neg_of_pos_of_neg (pow_pos h0 _) hc
  have hpos := scaledCoefficient_zero_pos hn x hx h0
  obtain ⟨t, ht, heq⟩ :=
    intermediate_value_Icc' h0.le (scaledCoefficient_continuousOn x hx hx₁)
      (show (0 : ℝ) ∈ Icc (scaledCoefficient x (x 0)) (scaledCoefficient x 0) from ⟨hneg'.le, hpos.le⟩)
  have ht₀ : 0 < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    exact hpos.ne' heq
  have ht₁ := ht.2.trans_lt hx₁
  rw [scaledCoefficient_eq x hx ⟨ht₀, ht.2.trans hxle⟩ ht₁] at heq
  refine ⟨nodes x t, update_mono x hx ht₁, ?_, ?_,
    (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ ht₀.ne')⟩
  · simpa only [nodes, Function.update_self] using ht₀
  · simpa only [nodes, Function.update_of_ne (Fin.last_pos' (n := n+1)).ne'] using hlast

end D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign
