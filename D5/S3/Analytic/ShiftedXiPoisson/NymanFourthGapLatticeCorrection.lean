/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Identify the signed first cutoff coefficient of the four-rate lattice sum. -/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate

/-! The boundary term of the triangle mesh and the geometric first moment determine
the cutoff coefficient on every rate interval bounded away from one. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapLatticeCorrection

open Finset Set
open scoped ContDiff

private theorem closedMesh_trapezoid {f : ℝ → ℝ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (∑ i ∈ range (n + 1), f ((i : ℝ) / k)) / k - (f 0 + f ((n : ℝ) / k)) / (2 * k) =
      trapezoidal_integral f n 0 ((n : ℝ) / k) := by
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmesh (i : ℕ) :
      (0 : ℝ) + (↑i + 1) * ((n : ℝ) / k - 0) / n = (↑(i + 1) : ℝ) / k := by
    push_cast
    field_simp
    ring
  have hs :
      (∑ i ∈ range (n + 1), f ((i : ℝ) / k)) =
        f 0 + (∑ i ∈ range (n - 1), f ((↑(i + 1) : ℝ) / k)) + f ((n : ℝ) / k) := by
    rw [Finset.sum_range_succ]
    conv_lhs =>
      rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast (show n - 1 + 1 = n by omega)
    simp [add_comm, hn_cast]
  rw [hs, trapezoidal_integral, sub_zero]
  simp_rw [show ∀ i : ℕ, (0 : ℝ) + (↑i + 1) * ((n : ℝ) / k) / n =
    (↑(i + 1) : ℝ) / k by simpa only [sub_zero] using hmesh]
  field_simp
  ring

private theorem closedMesh_error {f : ℝ → ℝ} {k n : ℕ} (hk : 0 < k) (hnk : n ≤ k)
    (hf : ContDiff ℝ 2 f) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x ∈ Icc 0 ((n : ℝ) / k), |iteratedDeriv 2 f x| ≤ K) :
    |(∑ i ∈ range (n + 1), f ((i : ℝ) / k)) / k -
      ((∫ x in (0 : ℝ)..((n : ℝ) / k), f x) + (f 0 + f ((n : ℝ) / k)) / (2 * k))| ≤
      K / (12 * (k : ℝ)^2) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hz : n = 0
  · subst n
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_div,
      intervalIntegral.integral_same, zero_add]
    rw [show f 0 / (k : ℝ) - (f 0 + f 0) / (2 * k) = 0 by field_simp; ring, abs_zero]
    positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) / k := div_pos hn₀ hk₀
  have hderiv (x : ℝ) : |iteratedDerivWithin 2 f (uIcc 0 ((n : ℝ) / k)) x| ≤ K := by
    rw [uIcc_of_le hd.le]
    by_cases hx : x ∈ Icc 0 ((n : ℝ) / k)
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd) hf.contDiffAt hx]
      exact hbound x hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),
        abs_zero]
      exact hK
  have htrap := trapezoidal_error_le_of_c2 (a := 0) (b := (n : ℝ) / k) hf.contDiffOn hderiv hn
  rw [trapezoidal_error, ← closedMesh_trapezoid hk hn, sub_zero, abs_of_nonneg hd.le] at htrap
  rw [← sub_sub, sub_right_comm]
  refine htrap.trans ?_
  calc
    _ = ((n : ℝ) / k) * (K / (12 * (k : ℝ)^2)) := by field_simp
    _ ≤ _ := by
      have hle : ((n : ℝ) / k) ≤ 1 := (div_le_one hk₀).2 (by exact_mod_cast hnk)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hle (show 0 ≤ K / (12 * (k : ℝ)^2) by positivity)



private theorem triangleMesh_error
    {k n : ℕ} (hk : 0 < k) (hnk : n ≤ k) (f : ℝ → ℝ → ℝ)
    {Kinner Karea Kedge Kends : ℝ}
    (hKinner : 0 ≤ Kinner) (hKarea : 0 ≤ Karea) (hKedge : 0 ≤ Kedge) (_hKends : 0 ≤ Kends)
    (hinner : ∀ i ≤ n, ContDiff ℝ 2 (f ((i : ℝ) / k)) ∧
      ∀ y ∈ Icc 0 (((n - i : ℕ) : ℝ) / k), |iteratedDeriv 2 (f ((i : ℝ) / k)) y| ≤ Kinner)
    (harea : let area := fun x : ℝ => ∫ y in (0 : ℝ)..((n : ℝ) / k - x), f x y
      ContDiff ℝ 2 area ∧
        ∀ x ∈ Icc 0 ((n : ℝ) / k), |iteratedDeriv 2 area x| ≤ Karea)
    (hedge : let edge := fun x : ℝ => f x 0 + f x ((n : ℝ) / k - x)
      ContDiff ℝ 2 edge ∧ (∀ x ∈ Icc 0 ((n : ℝ) / k), |iteratedDeriv 2 edge x| ≤ Kedge) ∧
        |edge 0 + edge ((n : ℝ) / k)| ≤ Kends) :
    let s := (n : ℝ) / k
    let area := fun x : ℝ => ∫ y in (0 : ℝ)..(s - x), f x y
    let edge := fun x : ℝ => f x 0 + f x (s - x)
    |(∑ i ∈ range (n + 1), (∑ j ∈ range (n - i + 1), f ((i : ℝ) / k) ((j : ℝ) / k)) / k) / k -
      ((∫ x in (0 : ℝ)..s, area x) +
        (area 0 + area s + (∫ x in (0 : ℝ)..s, edge x)) / (2 * k))| ≤
      (Kinner / 6 + Karea / 12 + Kedge / 24 + Kends / 4) / (k : ℝ)^2 := by
  let s := (n : ℝ) / k
  let area := fun x : ℝ => ∫ y in (0 : ℝ)..(s - x), f x y
  let edge := fun x : ℝ => f x 0 + f x (s - x)
  let part (i : ℕ) := (∑ j ∈ range (n - i + 1), f ((i : ℝ) / k) ((j : ℝ) / k)) / k
  let delta (i : ℕ) := part i - (area ((i : ℝ) / k) + edge ((i : ℝ) / k) / (2 * k))
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdelta (i : ℕ) (hi : i ∈ range (n+1)) : |delta i| ≤ Kinner / (12 * (k : ℝ)^2) := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨hf, hderiv⟩ := hinner i hi'
    have heq : ((n - i : ℕ) : ℝ) / k = s - (i : ℝ) / k := by
      rw [Nat.cast_sub hi']
      dsimp only [s]
      ring
    simpa only [delta, part, area, edge, heq] using
      closedMesh_error (n := n - i) hk ((Nat.sub_le n i).trans hnk) hf hKinner hderiv
  have hsum : |(∑ i ∈ range (n+1), delta i) / k| ≤ Kinner / (6 * (k : ℝ)^2) := by
    rw [abs_div, abs_of_nonneg hk₀.le]
    have hcard : (↑(n + 1) : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      linarith
    calc
      _ ≤ (∑ i ∈ range (n+1), |delta i|) / k :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hk₀.le
      _ ≤ (∑ _ ∈ range (n+1), Kinner / (12 * (k : ℝ)^2)) / k :=
        div_le_div_of_nonneg_right (sum_le_sum hdelta) hk₀.le
      _ = (↑(n + 1) : ℝ) * (Kinner / (12 * (k : ℝ)^2)) / k := by simp [sum_const]
      _ ≤ (2 * (k : ℝ)) * (Kinner / (12 * (k : ℝ)^2)) / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hk₀.le
      _ = _ := by field_simp; ring
  change ContDiff ℝ 2 area ∧ _ at harea
  change ContDiff ℝ 2 edge ∧ _ at hedge
  have hA := closedMesh_error hk hnk harea.1 hKarea harea.2
  have hE := closedMesh_error hk hnk hedge.1 hKedge hedge.2.1
  let A := ∫ x in (0 : ℝ)..s, area x
  let B := ∫ x in (0 : ℝ)..s, edge x
  let X := (∑ i ∈ range (n+1), area ((i : ℝ) / k)) / k -
    (A + (area 0 + area s) / (2 * k))
  let Y := (∑ i ∈ range (n+1), edge ((i : ℝ) / k)) / k -
    (B + (edge 0 + edge s) / (2 * k))
  have hX : |X| ≤ Karea / (12 * (k : ℝ)^2) := hA
  have hY : |Y| ≤ Kedge / (12 * (k : ℝ)^2) := hE
  have hY' : |Y / (2 * k)| ≤ Kedge / (24 * (k : ℝ)^2) := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
    calc
      _ ≤ (Kedge / (12 * (k : ℝ)^2)) / (2 * k) :=
        div_le_div_of_nonneg_right hY (by positivity)
      _ = (Kedge / (24 * (k : ℝ)^2)) / k := by ring
      _ ≤ _ := (div_le_self (by positivity) hk₁)
  have hends : |(edge 0 + edge s) / (4 * (k : ℝ)^2)| ≤ Kends / (4 * (k : ℝ)^2) := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 4 * (k : ℝ)^2)]
    exact div_le_div_of_nonneg_right hedge.2.2 (by positivity)
  change |(∑ i ∈ range (n+1), part i) / k -
    (A + (area 0 + area s + B) / (2 * k))| ≤ _
  have heq : (∑ i ∈ range (n+1), part i) / k -
      (A + (area 0 + area s + B) / (2 * k)) =
        (∑ i ∈ range (n+1), delta i) / k + X + Y / (2 * k) + (edge 0 + edge s) / (4 * (k : ℝ)^2) := by
    dsimp only [delta, X, Y]
    have hsumDiv :
        (∑ i ∈ range (n + 1), edge ((i : ℝ) / k) / (2 * k)) =
          (∑ i ∈ range (n + 1), edge ((i : ℝ) / k)) / (2 * k) := by
      rw [Finset.sum_div]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumDiv]
    ring
  rw [heq]
  calc
    _ ≤ |(∑ i ∈ range (n+1), delta i) / k| + |X| + |Y / (2 * k)| +
        |(edge 0 + edge s) / (4 * (k : ℝ)^2)| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      calc
        _ ≤ Kinner / (6 * (k : ℝ)^2) + Karea / (12 * (k : ℝ)^2) +
            Kedge / (24 * (k : ℝ)^2) + Kends / (4 * (k : ℝ)^2) :=
          add_le_add (add_le_add (add_le_add hsum hX) hY') hends
        _ = _ := by ring



private theorem uniform_second_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) {f : P × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 2 (fun y => f (p,y)) x| ≤ C := by
  let D := fun q : P × ℝ => ‖iteratedFDeriv ℝ 2 f q‖
  have hD : Continuous D := (hf.continuous_iteratedFDeriv le_rfl).norm
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).bddAbove_image hD.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro p hp x hx
  let emb := ContinuousLinearMap.inr ℝ P ℝ
  let g : P × ℝ → ℝ := fun q => f ((p, 0) + q)
  have hg : ContDiff ℝ 2 g := by
    unfold g
    exact hf.comp (show ContDiff ℝ 2 (fun q : P × ℝ => (p, 0) + q) by fun_prop)
  have heq : (fun y => f (p,y)) = g ∘ emb := by
    funext y
    simp [g, emb, Prod.mk_add_mk]
  rw [heq, iteratedDeriv_eq_iteratedFDeriv,
    emb.iteratedFDeriv_comp_right hg x (i := 2) le_rfl]
  change |iteratedFDeriv ℝ 2 g (emb x) (fun _ => emb 1)| ≤ max 0 C
  have htranslate : iteratedFDeriv ℝ 2 g (emb x) = iteratedFDeriv ℝ 2 f (p, x) := by
    rw [show g = (fun q => f ((p, 0) + q)) from rfl, iteratedFDeriv_comp_add_left]
    simp [emb, Prod.mk_add_mk]
  rw [htranslate, ← Real.norm_eq_abs]
  have hnorm : ‖emb (1 : ℝ)‖ ≤ 1 := by
    simp [emb, Prod.norm_def]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 f (p, x)‖ * 1 ^ (2 : ℕ) :=
      (iteratedFDeriv ℝ 2 f (p, x)).le_opNorm_mul_pow_of_le (by
        simpa only [pi_norm_const] using hnorm)
    _ = D (p, x) := by simp [D]
    _ ≤ C := hC ⟨(p, x), ⟨hp, hx⟩, rfl⟩
    _ ≤ _ := le_max_right _ _



private noncomputable def expIntegral (c t : ℝ) : ℝ :=
  if c = 0 then t else (Real.exp (c * t) - 1) / c

private theorem expIntegral_zero (c : ℝ) : expIntegral c 0 = 0 := by simp [expIntegral]

private theorem expIntegral_deriv (c t : ℝ) :
    HasDerivAt (expIntegral c) (Real.exp (c * t)) t := by
  unfold expIntegral
  by_cases hc : c = 0
  · simp only [hc, ite_true, zero_mul, Real.exp_zero]
    exact hasDerivAt_id t
  · have h := ((((hasDerivAt_id t).const_mul c).exp).sub_const 1).div_const c
    have heq : Real.exp (c * t) * (c * 1) / c = Real.exp (c * t) := by
      simp only [mul_one]
      field_simp
    simpa only [hc, ite_false, id_eq, heq] using h

private theorem expIntegral_smooth (c : ℝ) (n : ℕ) : ContDiff ℝ n (expIntegral c) := by
  unfold expIntegral
  by_cases hc : c = 0
  · simp only [hc, ite_true]
    fun_prop
  · simp only [hc, ite_false]
    fun_prop

private theorem expIntegral_eq (c t : ℝ) :
    (∫ x in (0 : ℝ)..t, Real.exp (c * x)) = expIntegral c t := by
  have h : Continuous (fun x : ℝ => Real.exp (c * x)) := by fun_prop
  simpa only [expIntegral_zero, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => expIntegral_deriv c x)
      (h.intervalIntegrable 0 t)

private noncomputable def intervalFace (α β s : ℝ) : ℝ :=
  Real.exp (β * s) * expIntegral (α - β) s

private theorem intervalFace_smooth (α β : ℝ) (n : ℕ) :
    ContDiff ℝ n (intervalFace α β) := by
  unfold intervalFace
  have he : ContDiff ℝ n (fun s : ℝ => Real.exp (β * s)) := by fun_prop
  exact he.mul (expIntegral_smooth (α - β) n)

private theorem intervalFace_deriv (α β s : ℝ) :
    HasDerivAt (intervalFace α β) (β * intervalFace α β s + Real.exp (α * s)) s := by
  have h := (((hasDerivAt_id s).const_mul β).exp).mul (expIntegral_deriv (α - β) s)
  have hexp : Real.exp (β * s) * Real.exp ((α - β) * s) = Real.exp (α * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [id_eq, mul_one, hexp] at h
  change HasDerivAt (fun x => Real.exp (β * x) * expIntegral (α - β) x) _ s
  convert h using 1
  unfold intervalFace
  ring

private theorem intervalFace_eq (α β s : ℝ) :
    (∫ t in (0 : ℝ)..s, Real.exp (α * t + β * (s - t))) = intervalFace α β s := by
  have heq (t : ℝ) : Real.exp (α * t + β * (s - t)) =
      Real.exp (β * s) * Real.exp ((α - β) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, expIntegral_eq]
  rfl

private noncomputable def triangleSlice (α β γ s x : ℝ) : ℝ :=
  Real.exp (α * x + γ * (s - x)) * expIntegral (β - γ) (s - x)

private theorem triangleSlice_eq (α β γ s x : ℝ) :
    (∫ y in (0 : ℝ)..(s - x), Real.exp (α * x + β * y + γ * (s - x - y))) =
      triangleSlice α β γ s x := by
  have heq (y : ℝ) : Real.exp (α * x + β * y + γ * (s - x - y)) =
      Real.exp (α * x + γ * (s - x)) * Real.exp ((β - γ) * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, expIntegral_eq]
  rfl

private theorem triangleSlice_smooth (α β γ : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => triangleSlice α β γ p.1 p.2) := by
  unfold triangleSlice
  have he : ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.exp (α * p.2 + γ * (p.1 - p.2))) := by fun_prop
  exact he.mul ((expIntegral_smooth (β - γ) 2).comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 - p.2) by fun_prop))



private noncomputable def triangularWeight (α β γ s x y : ℝ) : ℝ :=
  Real.exp (α * x + β * y + γ * (s - x - y))

private noncomputable def triangleArea (α β γ s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..s, triangleSlice α β γ s x

private noncomputable def triangleEdges (α β γ s : ℝ) : ℝ :=
  intervalFace α β s + intervalFace β γ s + intervalFace α γ s

private theorem triangleEdges_smooth (α β γ : ℝ) (n : ℕ) :
    ContDiff ℝ n (triangleEdges α β γ) :=
  ((intervalFace_smooth α β n).add (intervalFace_smooth β γ n)).add (intervalFace_smooth α γ n)

private theorem triangleSlice_endpoints (α β γ s : ℝ) :
    triangleSlice α β γ s 0 = intervalFace β γ s ∧ triangleSlice α β γ s s = 0 := by
  simp [triangleSlice, intervalFace, expIntegral_zero]

private theorem expTriangle_mesh_error (α β γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → n ≤ k →
      let s := (n : ℝ) / k
      |(∑ i ∈ range (n + 1),
          (∑ j ∈ range (n - i + 1),
            triangularWeight α β γ s ((i : ℝ) / k) ((j : ℝ) / k)) / k) / k -
        (triangleArea α β γ s + triangleEdges α β γ s / (2 * k))| ≤ C / (k : ℝ)^2 := by
  let vert := fun p : (ℝ × ℝ) × ℝ => triangularWeight α β γ p.1.1 p.1.2 p.2
  let edge := fun p : ℝ × ℝ => triangularWeight α β γ p.1 p.2 0 +
    triangularWeight α β γ p.1 p.2 (p.1 - p.2)
  have hv : ContDiff ℝ 2 vert := by dsimp [vert, triangularWeight]; fun_prop
  have he : ContDiff ℝ 2 edge := by dsimp [edge, triangularWeight]; fun_prop
  have hcorner : Continuous (fun s : ℝ => |edge (s, 0) + edge (s, s)|) := by
    have hc := he.continuous
    fun_prop
  obtain ⟨Ci, hCi, hi⟩ := uniform_second_partial (isCompact_Icc.prod isCompact_Icc) hv
  obtain ⟨Ca, hCa, ha⟩ := uniform_second_partial isCompact_Icc (triangleSlice_smooth α β γ)
  obtain ⟨Ce, hCe, he'⟩ := uniform_second_partial isCompact_Icc he
  obtain ⟨Cv, hv'⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image hcorner.continuousOn
  let C := Ci / 6 + Ca / 12 + Ce / 24 + max 0 Cv / 4
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k n hk hnk
  dsimp only
  let s := (n : ℝ) / k
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s]; positivity,
    (div_le_one hk₀).2 (by exact_mod_cast hnk)⟩
  have hinner (i : ℕ) (hin : i ≤ n) :
      ContDiff ℝ 2 (triangularWeight α β γ s ((i : ℝ) / k)) ∧
      ∀ y ∈ Icc 0 (((n - i : ℕ) : ℝ) / k),
        |iteratedDeriv 2 (triangularWeight α β γ s ((i : ℝ) / k)) y| ≤ Ci := by
    refine ⟨by unfold triangularWeight; fun_prop, ?_⟩
    intro y hy
    exact hi (s, (i : ℝ) / k)
      ⟨hs, by exact ⟨by positivity, (div_le_one hk₀).2 (by exact_mod_cast hin.trans hnk)⟩⟩ y
      ⟨hy.1, hy.2.trans ((div_le_one hk₀).2 (by exact_mod_cast (Nat.sub_le n i).trans hnk))⟩
  have hleft : (fun x : ℝ => ∫ y in (0 : ℝ)..(s - x), triangularWeight α β γ s x y) =
      triangleSlice α β γ s := funext (triangleSlice_eq α β γ s)
  have harea : ContDiff ℝ 2 (triangleSlice α β γ s) ∧
      ∀ x ∈ Icc 0 s, |iteratedDeriv 2 (triangleSlice α β γ s) x| ≤ Ca := by
    refine ⟨(triangleSlice_smooth α β γ).comp (show ContDiff ℝ 2 (fun x : ℝ => (s,x)) by fun_prop), ?_⟩
    intro x hx
    exact ha s hs x ⟨hx.1, hx.2.trans hs.2⟩
  have hedge : ContDiff ℝ 2 (fun x => edge (s, x)) ∧
      (∀ x ∈ Icc 0 s, |iteratedDeriv 2 (fun x => edge (s, x)) x| ≤ Ce) ∧
      |edge (s, 0) + edge (s, s)| ≤ max 0 Cv := by
    refine ⟨he.comp (show ContDiff ℝ 2 (fun x : ℝ => (s,x)) by fun_prop), ?_, ?_⟩
    · intro x hx
      exact he' s hs x ⟨hx.1, hx.2.trans hs.2⟩
    · exact (hv' ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hbound := triangleMesh_error hk hnk (triangularWeight α β γ s) hCi hCa hCe
    (le_max_left 0 Cv) hinner
    (show ContDiff ℝ 2 _ ∧ _ by rw [hleft]; exact harea)
    hedge
  dsimp only at hbound
  change |(∑ i ∈ range (n + 1), (∑ j ∈ range (n - i + 1),
      triangularWeight α β γ s ((i : ℝ) / k) ((j : ℝ) / k)) / k) / k -
    (triangleArea α β γ s + triangleEdges α β γ s / (2 * k))| ≤ C / (k : ℝ)^2
  suffices heq : (∫ x in (0 : ℝ)..s, edge (s, x)) = intervalFace α γ s + intervalFace α β s by
    have hzero := triangleSlice_endpoints α β γ s
    let F := fun x : ℝ => ∫ y in (0 : ℝ)..(s - x), triangularWeight α β γ s x y
    change |(∑ i ∈ range (n + 1), (∑ j ∈ range (n - i + 1),
        triangularWeight α β γ s ((i : ℝ) / k) ((j : ℝ) / k)) / k) / k -
      ((∫ x in (0 : ℝ)..s, F x) +
        (F 0 + F s + (∫ x in (0 : ℝ)..s,
          triangularWeight α β γ s x 0 + triangularWeight α β γ s x (s - x))) / (2 * k))|
      ≤ C / (k : ℝ)^2 at hbound
    rw [show F = triangleSlice α β γ s from hleft, hzero.1, hzero.2, add_zero] at hbound
    have heq' : (∫ x in (0 : ℝ)..s,
          triangularWeight α β γ s x 0 + triangularWeight α β γ s x (s - x)) =
        intervalFace α γ s + intervalFace α β s := heq
    rw [heq'] at hbound
    have hedge_eq : triangleEdges α β γ s =
        intervalFace β γ s + (intervalFace α γ s + intervalFace α β s) := by
      unfold triangleEdges
      ring
    simpa only [triangleArea, hedge_eq] using hbound
  have h0 (x : ℝ) : triangularWeight α β γ s x 0 = Real.exp (α * x + γ * (s - x)) := by
    simp [triangularWeight]
  have h1 (x : ℝ) : triangularWeight α β γ s x (s - x) = Real.exp (α * x + β * (s - x)) := by
    simp [triangularWeight]
  simp only [edge, h0, h1]
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous (fun x : ℝ =>
        Real.exp (α * x + γ * (s - x)))).intervalIntegrable ..)
      (by exact (by fun_prop : Continuous (fun x : ℝ =>
        Real.exp (α * x + β * (s - x)))).intervalIntegrable ..),
    intervalFace_eq, intervalFace_eq]



private theorem triangleSlice_mul (α β γ s x : ℝ) :
    (β - γ) * triangleSlice α β γ s x =
      Real.exp (α * x + β * (s - x)) - Real.exp (α * x + γ * (s - x)) := by
  by_cases h : β = γ
  · subst β
    simp
  have hn : β - γ ≠ 0 := sub_ne_zero.mpr h
  have heq :
      Real.exp (α * x + γ * (s - x)) * Real.exp ((β - γ) * (s - x)) =
        Real.exp (α * x + β * (s - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold triangleSlice expIntegral
  rw [ite_eq_right hn]
  calc
    _ = Real.exp (α * x + γ * (s - x)) *
          (Real.exp ((β - γ) * (s - x)) - 1) := by
      field_simp
    _ = _ := by rw [mul_sub, heq, mul_one]

private theorem triangleArea_mul (α β γ s : ℝ) :
    (β - γ) * triangleArea α β γ s = intervalFace α β s - intervalFace α γ s := by
  unfold triangleArea
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [triangleSlice_mul]
  have hc (η : ℝ) : Continuous (fun x : ℝ => Real.exp (α * x + η * (s - x))) := by fun_prop
  rw [intervalIntegral.integral_sub ((hc β).intervalIntegrable 0 s) ((hc γ).intervalIntegrable 0 s),
    intervalFace_eq, intervalFace_eq]

private theorem triangleArea_same (α γ s : ℝ) :
    triangleArea α γ γ s = Real.exp (γ * s) *
      (s * expIntegral (α - γ) s - ∫ x in (0 : ℝ)..s, x * Real.exp ((α - γ) * x)) := by
  unfold triangleArea
  have hslice (x : ℝ) : triangleSlice α γ γ s x =
      Real.exp (γ * s) * ((s - x) * Real.exp ((α - γ) * x)) := by
    have heq : Real.exp (α * x + γ * (s - x)) =
        Real.exp (γ * s) * Real.exp ((α - γ) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [triangleSlice, sub_self, expIntegral, ite_true, heq]
    ring
  simp_rw [hslice]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [show ∀ x : ℝ, (s - x) * Real.exp ((α - γ) * x) =
      s * Real.exp ((α - γ) * x) - x * Real.exp ((α - γ) * x) from
    fun x => sub_mul _ _ _]
  have hc : Continuous (fun x : ℝ => Real.exp ((α - γ) * x)) := by fun_prop
  have hx : Continuous (fun x : ℝ => x * Real.exp ((α - γ) * x)) := by fun_prop
  rw [intervalIntegral.integral_sub ((hc.const_mul s).intervalIntegrable 0 s)
    (hx.intervalIntegrable 0 s), intervalIntegral.integral_const_mul, expIntegral_eq]

private theorem triangleArea_deriv (α β γ s : ℝ) :
    HasDerivAt (triangleArea α β γ)
      (γ * triangleArea α β γ s + intervalFace α β s) s := by
  by_cases h : β = γ
  · subst β
    let p := fun x : ℝ => x * Real.exp ((α - γ) * x)
    have hc : Continuous p := by dsimp [p]; fun_prop
    have hb : HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, p x) (p s) s :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have ha := ((hasDerivAt_id s).mul (expIntegral_deriv (α - γ) s)).sub hb
    have he := (((hasDerivAt_id s).const_mul γ).exp).mul ha
    simp only [id_eq, mul_one] at he
    rw [show triangleArea α γ γ = (fun x => Real.exp (γ * x) *
      (x * expIntegral (α - γ) x - ∫ y in (0 : ℝ)..x, p y)) from funext (triangleArea_same α γ)]
    convert he using 1
    · rfl
    · change _ = Real.exp (γ * s) * γ * (s * expIntegral (α - γ) s -
          ∫ x in (0 : ℝ)..s, p x) + Real.exp (γ * s) *
          (1 * expIntegral (α - γ) s + s * Real.exp ((α - γ) * s) - p s)
      dsimp [p, intervalFace]
      ring
  · have hn := sub_ne_zero.mpr h
    have heq (x : ℝ) : triangleArea α β γ x =
        (intervalFace α β x - intervalFace α γ x) / (β - γ) :=
      (eq_div_iff hn).2 (by rw [mul_comm]; exact triangleArea_mul α β γ x)
    rw [funext heq]
    have hd := ((intervalFace_deriv α β s).sub (intervalFace_deriv α γ s)).div_const (β - γ)
    convert hd using 1
    field_simp
    ring

private theorem continuousTriangleArea_smooth (α β γ : ℝ) :
    ContDiff ℝ 2 (triangleArea α β γ) := by
  have hd : ∀ s : ℝ, deriv (triangleArea α β γ) s =
      γ * triangleArea α β γ s + intervalFace α β s := fun s => (triangleArea_deriv α β γ s).deriv
  have hf : Differentiable ℝ (triangleArea α β γ) :=
    fun s => (triangleArea_deriv α β γ s).differentiableAt
  have h₁ : ContDiff ℝ 1 (triangleArea α β γ) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hf, by rw [funext hd]; exact
      (hf.continuous.const_mul γ).add (intervalFace_smooth α β 0).continuous⟩
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (triangleArea α β γ)
  rw [contDiff_succ_iff_deriv]
  refine ⟨hf, by intro h; norm_num at h, ?_⟩
  rw [funext hd]
  have hc : ContDiff ℝ 1 (fun _ : ℝ => γ) := contDiff_const
  exact (hc.mul h₁).add (intervalFace_smooth α β 1)



private theorem triangleFaces_endpointTaylor (α β γ : ℝ) :
    ∃ CA CE : ℝ, 0 ≤ CA ∧ 0 ≤ CE ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      |triangleArea α β γ (1 - t) -
        (triangleArea α β γ 1 - t * (intervalFace α β 1 + γ * triangleArea α β γ 1))|
          ≤ CA * t^2 ∧
      |triangleEdges α β γ (1 - t) - triangleEdges α β γ 1| ≤ CE * t := by
  let A := fun t : ℝ => triangleArea α β γ (1 - t)
  let E := fun t : ℝ => triangleEdges α β γ (1 - t)
  have hA : ContDiff ℝ 2 A :=
    (continuousTriangleArea_smooth α β γ).comp (by fun_prop)
  have hE : ContDiff ℝ 1 E :=
    (triangleEdges_smooth α β γ 1).comp (by fun_prop)
  obtain ⟨CA, hCA⟩ := exists_taylor_mean_remainder_bound
    (f := A) (n := 1) zero_le_one hA.contDiffOn
  obtain ⟨CE, hCE⟩ := exists_taylor_mean_remainder_bound
    (f := E) (n := 0) zero_le_one hE.contDiffOn
  refine ⟨max 0 CA, max 0 CE, le_max_left _ _, le_max_left _ _, ?_⟩
  intro t ht
  have hD0 : HasDerivAt A (-(γ * triangleArea α β γ 1 + intervalFace α β 1)) 0 := by
    have he : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id 0).const_sub 1
    have hd := (triangleArea_deriv α β γ (1 - 0)).comp 0 he
    rw [sub_zero, mul_neg, mul_one] at hd
    exact hd
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hdw : iteratedDerivWithin 1 A (Icc 0 1) 0 =
      -(γ * triangleArea α β γ 1 + intervalFace α β 1) := by
    rw [iteratedDerivWithin_one, hD0.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 hzero)]
  have hpoly : taylorWithinEval A 1 (Icc 0 1) 0 t =
      triangleArea α β γ 1 - t * (intervalFace α β 1 + γ * triangleArea α β γ 1) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval, hdw]
    dsimp [A]
    simp only [Nat.cast_one, mul_one, sub_zero, pow_one]
    ring
  constructor
  · have h := hCA t ht
    rw [hpoly, Real.norm_eq_abs, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · have h := hCE t ht
    rw [taylor_within_zero_eval, Real.norm_eq_abs, sub_zero, show (0 : ℕ) + 1 = 1 from rfl, pow_one] at h
    simpa only [E, sub_zero] using h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 CE) ht.1)



private noncomputable def latticeSlice (α β γ : ℝ) (k n : ℕ) : ℝ :=
  (∑ i ∈ range (n + 1),
    (∑ j ∈ range (n - i + 1), triangularWeight α β γ ((n : ℝ) / k)
      ((i : ℝ) / k) ((j : ℝ) / k)) / k) / k

private theorem latticeSlice_error (α β γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k j : ℕ), 0 < k → j ≤ k →
      |latticeSlice α β γ k (k-j) -
        (triangleArea α β γ 1 + (triangleEdges α β γ 1 / 2) / k -
          (j : ℝ) * (intervalFace α β 1 + γ * triangleArea α β γ 1) / k)| ≤
        C * (1 + (j : ℝ)^2) / (k : ℝ)^2 := by
  obtain ⟨C₀, hC₀, hmesh⟩ := expTriangle_mesh_error α β γ
  obtain ⟨CA, CE, hCA, hCE, hfaces⟩ := triangleFaces_endpointTaylor α β γ
  let C := C₀ + CA + CE / 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k j hk hj
  let t := (j : ℝ) / k
  let s := ((k - j : ℕ) : ℝ) / k
  let A := triangleArea α β γ
  let E := triangleEdges α β γ
  let D := intervalFace α β 1 + γ * A 1
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : t ∈ Set.Icc 0 1 :=
    ⟨by dsimp [t]; positivity, (div_le_one hk₀).2 (by exact_mod_cast hj)⟩
  have hs : s = 1 - t := by
    dsimp [s, t]
    rw [Nat.cast_sub hj]
    field_simp
  obtain ⟨hA, hE⟩ := hfaces t ht
  have hM :
      |latticeSlice α β γ k (k-j) - (A s + E s / (2 * k))| ≤ C₀ / (k : ℝ)^2 :=
    hmesh k (k-j) hk (Nat.sub_le k j)
  have heq : latticeSlice α β γ k (k-j) -
        (A 1 + (E 1 / 2) / k - (j : ℝ) * D / k) =
      (latticeSlice α β γ k (k-j) - (A s + E s / (2 * k))) +
        (A s - (A 1 - t * D)) + (E s - E 1) / (2 * k) := by
    dsimp only [t]
    ring
  have hE' : |(E s - E 1) / (2 * k)| ≤ CE * t / (2 * k) := by
    rw [hs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
    exact div_le_div_of_nonneg_right hE (by positivity)
  change |latticeSlice α β γ k (k-j) -
    (A 1 + (E 1 / 2) / k - (j : ℝ) * D / k)| ≤ _
  rw [heq]
  calc
    _ ≤ |latticeSlice α β γ k (k-j) - (A s + E s / (2 * k))| +
          |A s - (A 1 - t * D)| + |(E s - E 1) / (2 * k)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C₀ / (k : ℝ)^2 + CA * t^2 + CE * t / (2 * k) :=
      add_le_add (add_le_add hM (by rw [hs]; exact hA)) hE'
    _ = (C₀ + CA * (j : ℝ)^2 + (CE / 2) * j) / (k : ℝ)^2 := by dsimp [t]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp only [C]
      have hJ : (j : ℝ) ≤ 1 + (j : ℝ)^2 := by nlinarith [sq_nonneg ((j : ℝ) - 1)]
      have h1 := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ 1 + (j : ℝ)^2 from le_add_of_nonneg_right (sq_nonneg _)) hC₀
      have h2 := mul_le_mul_of_nonneg_left
        (show (j : ℝ)^2 ≤ 1 + (j : ℝ)^2 from le_add_of_nonneg_left zero_le_one) hCA
      have h3 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ CE / 2 by positivity)
      linarith


open Finset

private theorem hasSum_weighted_geom_first {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun j : ℕ => (1 - r) * r ^ j * (j : ℝ)) (r / (1 - r)) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr₀] using hr₁
  have h₀ := hasSum_geometric_of_lt_one hr₀ hr₁
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have h := ((h₁.sub h₀).mul_left (1 - r))
  convert h using 1
  · ext j
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    ring
  · field_simp [show 1 - r ≠ 0 by linarith]
    ring

private theorem choose_two_cast (j : ℕ) :
    2 * ((j + 2).choose 2 : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) := by
  have h := Nat.add_one_mul_choose_eq (j + 1) 1
  simp only [Nat.choose_one_right] at h
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
    2 * (j + 2).choose 2 = (j + 2) * (j + 1))

private theorem geom_second_bound {r R : ℝ} (hr₀ : 0 ≤ r) (hR : r ≤ R) (hR₁ : R < 1) :
    Summable (fun j : ℕ => (1 - r) * r ^ j * (1 + (j : ℝ)^2)) ∧
      (∑' j : ℕ, (1 - r) * r ^ j * (1 + (j : ℝ)^2)) ≤ 2 / (1 - R)^3 := by
  have hr₁ : r < 1 := hR.trans_lt hR₁
  have hR₀ := hr₀.trans hR
  have hn : ‖R‖ < 1 := by simpa [Real.norm_of_nonneg hR₀] using hR₁
  have hc := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left (2 : ℝ)
  have hnonneg (j : ℕ) : 0 ≤ (1 - r) * r ^ j * (1 + (j : ℝ)^2) := by positivity
  have hle (j : ℕ) :
      (1 - r) * r ^ j * (1 + (j : ℝ)^2) ≤ 2 * (((j + 2).choose 2 : ℝ) * R ^ j) := by
    rw [← mul_assoc, choose_two_cast]
    have hj : 1 + (j : ℝ)^2 ≤ ((j : ℝ) + 2) * ((j : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hp : r ^ j ≤ R ^ j := pow_le_pow_left₀ hr₀ hR _
    have hw : (1 - r) * r ^ j ≤ R ^ j := by
      calc
        _ ≤ 1 * r ^ j := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r ^ j := one_mul _
        _ ≤ _ := hp
    simpa only [mul_comm (R ^ j)] using
      mul_le_mul hw hj (by positivity : (0 : ℝ) ≤ 1 + (j : ℝ)^2) (by positivity : 0 ≤ R ^ j)
  have hs := Summable.of_nonneg_of_le hnonneg hle hc.summable
  refine ⟨hs, ?_⟩
  simpa only [mul_one_div, show (2 + 1 : ℕ) = 3 by decide, Nat.reduceAdd] using
    (hs.tsum_le_tsum hle hc.summable).trans_eq hc.tsum_eq



private theorem geom_slice_transfer (A B D K R : ℝ) (hK : 0 ≤ K) (hR₁ : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ) (F : ℕ → ℝ), 0 < k → 0 ≤ r → r ≤ R →
      (∀ j ≤ k, |F j - (A + B / k - (j : ℝ) * D / k)| ≤ K * (1 + (j : ℝ)^2) / (k : ℝ)^2) →
      |(∑ j ∈ range (k + 1), (1 - r) * r ^ j * F j) -
        (A + (B - r / (1 - r) * D) / k)| ≤ C / (k : ℝ)^2 := by
  let M := K + |A| + |B| + |D|
  let N := 2 / (1 - R)^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨M * N, mul_nonneg hM hN, ?_⟩
  intro k r F hk hr₀ hrR hslice
  have hr₁ := hrR.trans_lt hR₁
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let W (j : ℕ) := (1 - r) * r ^ j
  let G (j : ℕ) := if j ≤ k then F j else 0
  let P (j : ℕ) := A + B / k - (j : ℝ) * D / k
  have hW (j : ℕ) : 0 ≤ W j := by dsimp [W]; positivity
  have hG (j : ℕ) : |G j - P j| ≤ M * (1 + (j : ℝ)^2) / (k : ℝ)^2 := by
    by_cases hj : j ≤ k
    · rw [show G j = F j from ite_eq_left hj]
      refine (hslice j hj).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [abs_nonneg A, abs_nonneg B, abs_nonneg D]) (by positivity)
    · rw [show G j = 0 from ite_eq_right hj, zero_sub, abs_neg]
      have hjk : (k : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hj))
      have hj₀ : (0 : ℝ) ≤ ↑j := Nat.cast_nonneg _
      have hAk : |A| * (k : ℝ)^2 ≤ |A| * (1 + (j : ℝ)^2) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hjk) (by positivity : 0 ≤ (j : ℝ) + k)])
          (abs_nonneg _)
      have hBk : |B| * k ≤ |B| * (1 + (j : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((j : ℝ) - 1)]) (abs_nonneg _)
      have hDk : |D| * ((j : ℝ) * k) ≤ |D| * (1 + (j : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hj₀ (sub_nonneg.mpr hjk)])
          (abs_nonneg _)
      calc
        |P j| ≤ |A| + |B| / k + (j : ℝ) * |D| / k := by
          dsimp only [P]
          simpa only [sub_eq_add_neg, abs_neg, abs_div, abs_mul, abs_of_nonneg hk₀.le,
            abs_of_nonneg hj₀] using
            (abs_add_le (A + B / k) (-((j : ℝ) * D / k))).trans
              (add_le_add (abs_add_le A (B / k)) le_rfl)
        _ ≤ _ := by
          apply (le_div_iff₀ (by positivity : 0 < (k : ℝ)^2)).2
          have heq : (|A| + |B| / k + (j : ℝ) * |D| / k) * (k : ℝ)^2 =
              |A| * (k : ℝ)^2 + |B| * k + |D| * ((j : ℝ) * k) := by
            field_simp
          rw [heq]
          dsimp only [M]
          nlinarith [mul_nonneg hK (show 0 ≤ 1 + (j : ℝ)^2 by positivity)]
  have hmass : HasSum W 1 := by
    have h := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (1 - r)
    convert h using 1
    field_simp
  have hmean := hasSum_weighted_geom_first hr₀ hr₁
  have hP : HasSum (fun j => W j * P j) (A + (B - r / (1 - r) * D) / k) := by
    have h := ((hmass.mul_right (A + B / k)).sub ((hmean.mul_right D).div_const (k : ℝ)))
    convert h using 1
    · ext j
      dsimp [P, W]
      ring
    · ring
  have hfinite : HasSum (fun j => W j * G j) (∑ j ∈ range (k + 1), W j * F j) := by
    have h : HasSum (fun j => W j * G j) (∑ j ∈ range (k + 1), W j * G j) :=
      hasSum_sum_of_ne_finset_zero (s := range (k + 1)) (f := fun j => W j * G j) (by
        intro j hj
        have hj' : ¬j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        simp [G, hj'])
    convert h using 1
    apply sum_congr rfl
    intro j hj
    simp [G, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  have herr := hfinite.sub hP
  obtain ⟨hsum, hbound⟩ := geom_second_bound hr₀ hrR hR₁
  have hscaled := (hsum.mul_left (M / (k : ℝ)^2))
  have hpoint (j : ℕ) : ‖W j * G j - W j * P j‖ ≤
      (M / (k : ℝ)^2) * ((1 - r) * r ^ j * (1 + (j : ℝ)^2)) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW j)]
    calc
      _ ≤ W j * (M * (1 + (j : ℝ)^2) / (k : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (hG j) (hW j)
      _ = _ := by dsimp [W]; ring
  have herrNorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hscaled
  rw [← herr.tsum_eq]
  calc
    _ ≤ ∑' j, ‖W j * G j - W j * P j‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm herrNorm
    _ ≤ ∑' j : ℕ, (M / (k : ℝ)^2) * ((1 - r) * r ^ j * (1 + (j : ℝ)^2)) :=
      herrNorm.tsum_le_tsum hpoint hscaled
    _ = (M / (k : ℝ)^2) * (∑' j : ℕ, (1 - r) * r ^ j * (1 + (j : ℝ)^2)) := tsum_mul_left
    _ ≤ (M / (k : ℝ)^2) * N := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring



open NymanFiniteGapMovingDepth (positiveRemainder)
open NymanThreeGapSplitting (homogeneous_cons homogeneous_triple rate)

private theorem weightedSlice_eq_remainder (α β γ : ℝ) (k n : ℕ) :
    latticeSlice α β γ k n =
      positiveRemainder [rate α k, rate β k, rate γ k] n 0 / (k : ℝ)^2 := by
  have heq : positiveRemainder [rate α k, rate β k, rate γ k] n 0 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
        rate α k ^ i * rate β k ^ j * rate γ k ^ (n - i - j) :=
    homogeneous_triple _ _ _ _
  unfold latticeSlice
  rw [heq]
  have hterm (i j : ℕ) (hi : i ∈ range (n + 1)) (hj : j ∈ range (n - i + 1)) :
      triangularWeight α β γ ((n : ℝ) / k) ((i : ℝ) / k) ((j : ℝ) / k) =
        rate α k ^ i * rate β k ^ j * rate γ k ^ (n - i - j) := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [triangularWeight, rate, ← Real.exp_nat_mul, ← Real.exp_add,
      Nat.cast_sub hi', Nat.cast_sub hj']
    congr 1
    ring
  rw [← Finset.sum_div]
  have hsum : (∑ i ∈ range (n + 1),
      ∑ j ∈ range (n - i + 1), triangularWeight α β γ ((n : ℝ) / k) ((i : ℝ) / k) ((j : ℝ) / k)) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
        rate α k ^ i * rate β k ^ j * rate γ k ^ (n - i - j) := by
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => hterm i j hi hj
  rw [hsum]
  ring

private theorem latticeSigned_correction (α β γ R : ℝ) (hR : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ R →
      |(1-r) * positiveRemainder [r, rate α k, rate β k, rate γ k] k 0 / (k : ℝ)^2 -
        (triangleArea α β γ 1 +
          (triangleEdges α β γ 1 / 2 - r / (1-r) * (intervalFace α β 1 + γ * triangleArea α β γ 1)) /
            k)| ≤ C / (k : ℝ)^2 := by
  obtain ⟨K, hK, hslice⟩ := latticeSlice_error α β γ
  obtain ⟨C, hC, htransfer⟩ := geom_slice_transfer (triangleArea α β γ 1)
    (triangleEdges α β γ 1 / 2) (intervalFace α β 1 + γ * triangleArea α β γ 1) K R hK hR
  refine ⟨C, hC, ?_⟩
  intro k r hk hr hrR
  have h := htransfer k r (fun j => latticeSlice α β γ k (k-j)) hk hr hrR (fun j hj => hslice k j hk hj)
  have heq :
      (∑ j ∈ range (k + 1), (1-r) * r^j * latticeSlice α β γ k (k-j)) =
        (1-r) * positiveRemainder [r, rate α k, rate β k, rate γ k] k 0 / (k : ℝ)^2 := by
    rw [homogeneous_cons, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [weightedSlice_eq_remainder]
    ring
  rw [heq] at h
  exact h


open MeasureTheory
open NymanThreeGapSplitting (triangle simplexExp)

private theorem triangleArea_one (α β γ : ℝ) :
    triangleArea α β γ 1 = ∫ u in triangle, simplexExp α β γ u := by
  rw [(NymanSimplexEndpointRate.triangle_slicing α β γ).2, triangleArea,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  rw [← triangleSlice_eq, intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext y
  congr 1
  ring

private theorem intervalFace_swap (α β : ℝ) :
    intervalFace α β 1 = intervalFace β α 1 := by
  rw [← intervalFace_eq, ← intervalFace_eq]
  let f (x : ℝ) := Real.exp (β * x + α * (1 - x))
  have heq : (fun x : ℝ => Real.exp (α * x + β * (1 - x))) = (fun x => f (1 - x)) := by
    funext x
    dsimp only [f]
    congr 1
    ring
  rw [heq, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- The signed first cutoff correction of the four-rate lattice sum at zero spectral argument,
uniform on each interval of fourth rates bounded away from one. -/
theorem fourthGap_lattice_first_correction (α β γ R : ℝ) (hR : R < 1) :
    let A := ∫ u in triangle, simplexExp α β γ u
    let L := fun a b : ℝ => ∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x))
    let S := L α β + L β γ + L γ α
    let D := L α β + γ * A
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ R →
      |(1 - r) * positiveRemainder [r, rate α k, rate β k, rate γ k] k 0 / (k : ℝ)^2 -
        (A + (S / 2 - r / (1 - r) * D) / k)| ≤ C / (k : ℝ)^2 := by
  have h := latticeSigned_correction α β γ R hR
  rw [triangleArea_one, show triangleEdges α β γ 1 =
      intervalFace α β 1 + intervalFace β γ 1 + intervalFace γ α 1 by
      unfold triangleEdges
      rw [intervalFace_swap α γ],
    ← intervalFace_eq α β 1, ← intervalFace_eq β γ 1, ← intervalFace_eq γ α 1] at h
  exact h

end D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapLatticeCorrection
