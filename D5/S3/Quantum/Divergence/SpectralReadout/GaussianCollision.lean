/- GID: D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/SpectralReadout/GaussianCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Gaussian readout collisions with arbitrarily different positive-part traces. -/

import D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
import D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification
import D5.S3.Quantum.Dynamics.EntropyProductionCoherenceDeletionIdentity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Exact collisions for finitely many prescribed Gaussian spectral readings. -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Module Set
open scoped BigOperators ContDiff ComplexOrder MatrixOrder Topology

namespace D5.S3.Quantum.Divergence.SpectralReadout.GaussianJacobianAnchors

open D5.S3.Analytic.ExponentialSum.DescartesRule (exponentialSum zero_bound)
open D5.S3.Quantum.Divergence.SpectralReadout.GaussianReadoutIdentification (erf)

private theorem hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  have hGaussian : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hPrimitive := intervalIntegral.integral_hasDerivAt_right
    (hGaussian.intervalIntegrable (0 : ℝ) x)
    hGaussian.aestronglyMeasurable.stronglyMeasurableAtFilter hGaussian.continuousAt
  exact hPrimitive.const_mul (2 / Real.sqrt Real.pi)

private theorem hasDerivAt_erf_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ => erf (a * y))
      ((2 / Real.sqrt Real.pi) * Real.exp (-((a * x) ^ 2)) * a) x := by
  have hlinear : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  exact (hasDerivAt_erf (a * x)).comp x hlinear

private theorem coeff_eq_zero_of_sum_deriv_eq_zero {k : ℕ} {a : Fin k → ℝ}
    (ha : StrictMono a) (hapos : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b)
    (c : Fin k → ℝ)
    (hzero : ∀ x ∈ Ioo (0 : ℝ) b,
      (∑ j, c j * deriv (fun y : ℝ => y * erf (a j * y)) x) = 0) :
    ∀ i, c i = 0 := by
  let F : ℝ → ℝ := fun x => ∑ j, c j * (x * erf (a j * x))
  have hF (x : ℝ) :
      HasDerivAt F (∑ j, c j * deriv (fun y : ℝ => y * erf (a j * y)) x) x := by
    dsimp only [F]
    apply HasDerivAt.fun_sum
    intro j _
    have hG : DifferentiableAt ℝ (fun y : ℝ => y * erf (a j * y)) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_erf_mul (a j) x)).differentiableAt
    exact hG.hasDerivAt.const_mul (c j)
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hF0 : F 0 = 0 := by simp [F]
  have hFzero (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) : F x = 0 := by
    -- The endpoint at zero uses continuity. The derivative is needed only inside the interval.
    obtain ⟨t, ht, hmean⟩ := exists_hasDerivAt_eq_slope F
      (fun y => ∑ j, c j * deriv (fun z : ℝ => z * erf (a j * z)) y)
      hx.1 hFcont.continuousOn (fun y _ => hF y)
    have hslope : F x / x = 0 := by
      simpa only [hF0, sub_zero] using (hmean.symm.trans (hzero t ⟨ht.1, ht.2.trans hx.2⟩))
    exact (div_eq_zero_iff.mp hslope).resolve_right hx.1.ne'
  let H : ℝ → ℝ := fun x => ∑ j, c j * erf (a j * x)
  have hHzero : Set.EqOn H (fun _ : ℝ => (0 : ℝ)) (Ioo 0 b) := by
    intro x hx
    have hfactor : F x = x * H x := by
      dsimp only [F, H]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h := hFzero x hx
    rw [hfactor] at h
    exact (mul_eq_zero.mp h).resolve_left hx.1.ne'
  let coeff : Fin k → ℝ := fun j => c j * ((2 / Real.sqrt Real.pi) * a j)
  let μ : Fin k → ℝ := fun j => -(a j ^ 2)
  have hH (x : ℝ) : HasDerivAt H (exponentialSum coeff μ (x ^ 2)) x := by
    unfold H exponentialSum
    apply HasDerivAt.fun_sum
    intro j _
    refine ((hasDerivAt_erf_mul (a j) x).const_mul (c j)).congr_deriv ?_
    dsimp only [coeff, μ]
    rw [show -((a j * x) ^ 2) = -(a j ^ 2) * x ^ 2 by ring]
    ring
  have hroot (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) :
      exponentialSum coeff μ (x ^ 2) = 0 := by
    have h := hHzero.deriv isOpen_Ioo hx
    simpa only [(hH x).deriv, deriv_const] using h
  have hμ : StrictAnti μ := by
    intro i j hij
    exact neg_lt_neg ((sq_lt_sq₀ (hapos i).le (hapos j).le).2 (ha hij))
  intro i
  by_contra hci
  have hscale : 0 < (2 / Real.sqrt Real.pi) * a i :=
    mul_pos (div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)) (hapos i)
  have hcoeff : ∃ j, coeff j ≠ 0 := ⟨i, mul_ne_zero hci hscale.ne'⟩
  -- Sample directly in the squared variable and pull the zeros back by sqrt.
  have hinterval : (Ioo (0 : ℝ) (b ^ 2)).Infinite := Set.Ioo_infinite (pow_pos hb 2)
  obtain ⟨Z, hZ, hcard⟩ := hinterval.exists_subset_card_eq k
  have hbound := zero_bound coeff μ hμ hcoeff Z (by
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) (b ^ 2) := hZ ht
    have hsqrt : Real.sqrt t ∈ Ioo (0 : ℝ) b :=
      ⟨Real.sqrt_pos.2 ht'.1, (Real.sqrt_lt' hb).2 ht'.2⟩
    simpa only [Real.sq_sqrt ht'.1.le] using hroot (Real.sqrt t) hsqrt)
  have hvar : (List.ofFn coeff).signVariations ≤ k - 1 := by
    unfold List.signVariations
    apply Nat.sub_le_sub_right _ 1
    calc
      _ ≤ ((List.ofFn coeff).map SignType.sign |>.filter (· ≠ 0)).length :=
        (List.destutter_sublist _ _).length_le
      _ ≤ ((List.ofFn coeff).map SignType.sign).length := List.length_filter_le _ _
      _ = k := by simp
  rw [hcard] at hbound
  have hik := i.isLt
  omega

/-- At finitely many positive, strictly increasing inverse widths, there are
anchors in `(0, b)` whose Gaussian readout derivative columns form a basis. -/
private theorem exists_gaussianJacobian_basis {k : ℕ} (a : Fin k → ℝ)
    (ha : StrictMono a) (hapos : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b) :
    ∃ (x : Fin k → ℝ) (B : Basis (Fin k) ℝ (Fin k → ℝ)),
      (∀ i, x i ∈ Ioo (0 : ℝ) b) ∧
      ∀ i j, B i j = deriv (fun y : ℝ => y * erf (a j * y)) (x i) := by
  classical
  let column : ℝ → Fin k → ℝ := fun x j =>
    deriv (fun y : ℝ => y * erf (a j * y)) x
  let S := column '' Ioo (0 : ℝ) b
  let standard := Pi.basisFun ℝ (Fin k)
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra hproper
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hproper) inferInstance
    let c : Fin k → ℝ := fun j => φ (standard j)
    have hpair (v : Fin k → ℝ) : φ v = ∑ j, c j * v j := by
      calc
        φ v = φ (∑ j, standard.repr v j • standard j) :=
          congrArg φ (standard.sum_repr v).symm
        _ = ∑ j, c j * v j := by
          simp only [map_sum, map_smul, smul_eq_mul, c, standard, Pi.basisFun_repr, mul_comm]
    have hann (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) : φ (column x) = 0 := by
      have hmem : φ (column x) ∈ (Submodule.span ℝ S).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_image_of_mem column hx))
      simpa only [hmap, Submodule.mem_bot] using hmem
    have hc : ∀ j, c j = 0 :=
      coeff_eq_zero_of_sum_deriv_eq_zero ha hapos hb c (by
        intro x hx
        have h := hann x hx
        rw [hpair] at h
        exact h)
    apply hφ
    apply LinearMap.ext
    intro v
    simp [hpair, hc]
  let raw := Basis.ofSpan hspan.ge
  let e := raw.indexEquiv standard
  let B := raw.reindex e
  have hpick (i : Fin k) : ∃ x ∈ Ioo (0 : ℝ) b, column x = B i := by
    have hmem : B i ∈ S := by
      dsimp only [B]
      rw [Basis.reindex_apply]
      exact Basis.ofSpan_subset hspan.ge (Set.mem_range_self _)
    exact (Set.mem_image column (Ioo (0 : ℝ) b) (B i)).mp hmem
  choose x hx hcolumn using hpick
  exact ⟨x, B, hx, fun i j => congrFun (hcolumn i).symm j⟩

end D5.S3.Quantum.Divergence.SpectralReadout.GaussianJacobianAnchors

namespace D5.S3.Quantum.Divergence.SpectralReadout.GaussianDiffuseCore

open GaussianReadoutIdentification (erf)

open GaussianJacobianAnchors (hasDerivAt_erf)

private theorem contDiff_erf : ContDiff ℝ 1 erf := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_erf x).differentiableAt, ?_⟩
  have he : deriv erf = fun x : ℝ => (2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2)) := by
    funext x
    exact (hasDerivAt_erf x).deriv
  rw [he]
  fun_prop

private def remainder {k : ℕ} (y : Fin k → ℝ) := 1 - ∑ i, y i

private def residual {k : ℕ} (a : Fin k → ℝ) (p : ℝ × (Fin k → ℝ)) (j : Fin k) :=
  (∑ i, p.2 i * erf (a j * p.2 i)) +
    remainder p.2 * erf (a j * p.1 * remainder p.2)

private theorem column_derivative {k : ℕ}
    (a x : Fin k → ℝ) (B : Basis (Fin k) ℝ (Fin k → ℝ))
    (hB : ∀ i j, B i j = deriv (fun v : ℝ => v * erf (a j * v)) (x i)) :
    HasFDerivAt (fun y => residual a (0, y))
      (B.equivFun.symm.toContinuousLinearEquiv : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) x := by
  have h0 : erf 0 = 0 := by simp [erf]
  have hzero : (fun y => residual a (0, y)) =
      fun y j => ∑ i, y i * erf (a j * y i) := by
    funext y j
    simp [residual, h0]
  rw [hzero]
  apply hasFDerivAt_pi''
  intro j
  let P (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : Fin k) :
      HasFDerivAt (fun y : Fin k → ℝ => y i * erf (a j * y i))
        (B i j • P i) x := by
    have hg : DifferentiableAt ℝ (fun v : ℝ => v * erf (a j * v)) (x i) := by
      have hh := contDiff_erf.differentiable (by norm_num)
      fun_prop
    have hcomp := hg.hasDerivAt.hasFDerivAt.comp x (P i).hasFDerivAt
    apply hcomp.congr_fderiv
    ext y
    rw [hB i j]
    simp [P, mul_comm]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  apply hsum.congr_fderiv
  ext y
  simp [P, Basis.equivFun_symm_apply, mul_comm]

private theorem exists_diffuse_split {k : ℕ} (a x : Fin k → ℝ)
    (hx : ∀ i, 0 < x i) (hs : (∑ i, x i) < 1)
    (B : Basis (Fin k) ℝ (Fin k → ℝ))
    (hB : ∀ i j, B i j = deriv (fun v : ℝ => v * erf (a j * v)) (x i)) :
    ∃ (n : ℕ) (y : Fin k → ℝ) (u : ℝ), 0 < n ∧ (∀ i, 0 < y i) ∧ 0 < u ∧
      (∑ i, y i) + u = 1 ∧ ∀ j, (∑ i, x i * erf (a j * x i)) =
        (∑ i, y i * erf (a j * y i)) + u * erf (a j * (u / n)) := by
  let F := residual a
  have hf : ContDiff ℝ 1 F := by
    unfold F residual remainder
    apply contDiff_pi.mpr
    intro j
    have hsum : ContDiff ℝ 1 (fun p : ℝ × (Fin k → ℝ) => ∑ i, p.2 i) := by fun_prop
    have hrem : ContDiff ℝ 1 (fun p : ℝ × (Fin k → ℝ) => 1 - ∑ i, p.2 i) :=
      contDiff_const.sub hsum
    apply ContDiff.add
    · apply ContDiff.sum
      intro i _
      have hi : ContDiff ℝ 1 (fun p : ℝ × (Fin k → ℝ) => p.2 i) := by fun_prop
      exact hi.mul (contDiff_erf.comp (contDiff_const.mul hi))
    · exact hrem.mul
        (contDiff_erf.comp ((contDiff_const.mul contDiff_fst).mul hrem))
  have hF := hf.contDiffAt (x := (0, x))
  have hne : (1 : ℕ∞ω) ≠ 0 := by norm_num
  have hderiv : fderiv ℝ F (0, x) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ) =
      (B.equivFun.symm.toContinuousLinearEquiv : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
    exact (((hF.differentiableAt hne).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 x)).unique (column_derivative a x B hB)
  have hinv : (fderiv ℝ F (0, x) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)).IsInvertible := by
    rw [hderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let branch := hF.implicitFunction hne hinv
  have hbase : branch 0 = x := hF.implicitFunction_apply_self hne hinv
  have hcont : ContinuousAt branch (0 : ℝ) :=
    (hF.hasStrictFDerivAt_implicitFunction hne hinv).continuousAt
  have hmatch : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, branch t) = F (0, x) :=
    hF.eventually_apply_implicitFunction hne hinv
  have hp (j : Fin k) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < branch t j := by
    have hcoord : ContinuousAt (fun t => branch t j) 0 :=
      (continuous_apply j).continuousAt.comp hcont
    exact hcoord.eventually (lt_mem_nhds (by simpa only [hbase] using hx j))
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < remainder (branch t) := by
    have hrem : Continuous (remainder (k := k)) := by unfold remainder; fun_prop
    have hcoord : ContinuousAt (fun t => remainder (branch t)) 0 :=
      hrem.continuousAt.comp hcont
    exact hcoord.eventually (lt_mem_nhds
      (by simpa only [hbase, remainder, sub_pos] using hs))
  have hgood := hmatch.and ((eventually_all.2 hp).and hr)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hgood)
  let n := N + 1
  let y := branch ((1 : ℝ) / n)
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨heq, hy, hu⟩ := hN n (Nat.le_succ N)
  refine ⟨n, y, remainder y, hn, hy, hu, ?_, ?_⟩
  · unfold remainder
    ring
  · intro j
    have h := (congrFun heq j).symm
    have h0 : erf 0 = 0 := by simp [erf]
    have hmul : a j * (1 / (n : ℝ)) * remainder y = a j * (remainder y / n) := by ring
    change (∑ i, x i * erf (a j * x i)) +
      remainder x * erf (a j * 0 * remainder x) =
      (∑ i, y i * erf (a j * y i)) +
      remainder y * erf (a j * (1 / (n : ℝ)) * remainder y) at h
    simpa only [mul_zero, zero_mul, h0, add_zero, hmul] using h

end D5.S3.Quantum.Divergence.SpectralReadout.GaussianDiffuseCore

namespace D5.S3.Quantum.Divergence.SpectralReadout.GaussianDiagonalStates

/-- Every finite real spectrum with the prescribed positive and negative masses is realized
by the difference of two diagonal density matrices at scale `γ`. A nonempty index type
also permits a trace-one choice when the spectrum is identically zero. -/
private theorem exists_diagonal_density_pair {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℝ) {E N γ : ℝ} (hE : (∑ i, max (x i) 0) = E)
    (hN : (∑ i, max (-x i) 0) = N) (hEone : E ≤ 1) (hγ : N = E + γ - 1) :
    ∃ ρ σ : Matrix ι ι ℂ,
      ρ.IsDiag ∧ σ.IsDiag ∧ ρ.PosSemidef ∧ σ.PosSemidef ∧
      Matrix.trace ρ = 1 ∧ Matrix.trace σ = 1 ∧
      ρ - (γ : ℂ) • σ = Matrix.diagonal (fun i => (x i : ℂ)) := by
  let p (i : ι) : ℝ := max (x i) 0
  let q (i : ι) : ℝ := max (-x i) 0
  have hpsum : (∑ i, p i) = E := hE
  have hqsum : (∑ i, q i) = N := hN
  have hp (i : ι) : 0 ≤ p i := le_max_right _ _
  have hq (i : ι) : 0 ≤ q i := le_max_right _ _
  have hNnonneg : 0 ≤ N := by
    rw [← hqsum]
    exact Finset.sum_nonneg (fun i _ => hq i)
  have hnormalize : ∃ s : ι → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i) = 1 ∧
      (∀ i, N * s i = q i) := by
    by_cases hNz : N = 0
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_, by simp, ?_⟩
      · intro i
        by_cases hi : i = i₀ <;> simp [hi]
      · intro i
        have hqi : q i = 0 := by
          apply le_antisymm ?_ (hq i)
          calc
            q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)
            _ = 0 := hqsum.trans hNz
        simp [hNz, hqi]
    · refine ⟨fun i => q i / N, fun i => div_nonneg (hq i) hNnonneg, ?_, ?_⟩
      · rw [← Finset.sum_div, hqsum, div_self hNz]
      · intro i
        exact mul_div_cancel₀ (q i) hNz
  obtain ⟨s, hs, hssum, hscale⟩ := hnormalize
  let u (i : ι) : ℝ := p i + (1 - E) * s i
  have hu (i : ι) : 0 ≤ u i := add_nonneg (hp i) (mul_nonneg (sub_nonneg.mpr hEone) (hs i))
  have husum : (∑ i, u i) = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hssum, mul_one]
    ring
  have hxparts (i : ι) : p i - q i = x i := by
    change max (x i) 0 - max (-x i) 0 = x i
    rcases le_total 0 (x i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
  have hdiff (i : ι) : u i - γ * s i = x i := by
    calc
      u i - γ * s i = p i - N * s i := by
        dsimp only [u]
        rw [hγ]
        ring
      _ = x i := by rw [hscale, hxparts]
  have hdensity (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hvsum : (∑ i, v i) = 1) :
      (Matrix.diagonal (fun i => (v i : ℂ))).PosSemidef ∧
        Matrix.trace (Matrix.diagonal (fun i => (v i : ℂ))) = 1 := by
    refine ⟨Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hv i)), ?_⟩
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hvsum, Complex.ofReal_one]
  obtain ⟨hρpos, hρtrace⟩ := hdensity u hu husum
  obtain ⟨hσpos, hσtrace⟩ := hdensity s hs hssum
  refine ⟨Matrix.diagonal (fun i => (u i : ℂ)), Matrix.diagonal (fun i => (s i : ℂ)),
    Matrix.isDiag_diagonal _, Matrix.isDiag_diagonal _, hρpos, hσpos, hρtrace, hσtrace, ?_⟩
  rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hdiff]


open D5.S3.Quantum.Dynamics.EntropyProductionCoherenceDeletionIdentity (cfc_diagonal)

/-- Evaluate a spectral trace functional directly from the diagonal coordinates. -/
private theorem trace_cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (a : ι → ℝ) :
    (Matrix.trace (cfc f (Matrix.diagonal fun i => (a i : ℂ)))).re =
      ∑ i, f (a i) := by
  rw [cfc_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  rfl

end D5.S3.Quantum.Divergence.SpectralReadout.GaussianDiagonalStates

namespace D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision

open Matrix

open GaussianReadoutIdentification (erf)
open GaussianDiagonalStates (exists_diagonal_density_pair trace_cfc_diagonal)
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (E posTrace)

private theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := x)
  simp only [neg_sq, neg_zero] at h
  unfold erf
  rw [intervalIntegral.integral_symm (-x) 0, ← h, mul_neg]

/-- The population reading in Liu and Shi's equation (5) at inverse width `a`. -/
def gaussianContrast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (H : Matrix ι ι ℂ) : ℝ :=
  (trace (cfc (fun s : ℝ => s / 2 * (1 + erf (a * s))) H)).re

private def signedSpectrum {n : ℕ} (p : Fin n → ℝ) (γ : ℝ) : Option (Fin n ⊕ Fin n) → ℝ
  | none => -(γ - 1)
  | some (.inl i) => p i
  | some (.inr i) => -p i

private theorem signedSpectrum_pos {n : ℕ} {p : Fin n → ℝ} {γ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hγ : 1 ≤ γ) :
    (∑ i, max (signedSpectrum p γ i) 0) = ∑ i, p i := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, signedSpectrum, hp, hγ, neg_nonpos.mpr, sub_nonneg.mpr hγ]

private theorem signedSpectrum_neg {n : ℕ} {p : Fin n → ℝ} {γ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hγ : 1 ≤ γ) :
    (∑ i, max (-signedSpectrum p γ i) 0) = (∑ i, p i) + γ - 1 := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, signedSpectrum, max_eq_left,
    hp, neg_nonpos.mpr, sub_nonneg.mpr hγ]
  ring

private theorem trace_posPart_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) :
    posTrace (diagonal fun i => (x i : ℂ)) = ∑ i, max (x i) 0 := by
  unfold posTrace
  change (trace (posPart (diagonal fun i => (x i : ℂ)))).re = _
  rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp)]
  exact trace_cfc_diagonal (fun s => max s 0) x

private theorem gaussianContrast_signedSpectrum {n : ℕ}
    (a γ : ℝ) (p : Fin n → ℝ) :
    gaussianContrast a (diagonal fun i => (signedSpectrum p γ i : ℂ)) =
      (-(γ - 1)) / 2 * (1 + erf (a * (-(γ - 1)))) + ∑ i, p i * erf (a * p i) := by
  unfold gaussianContrast
  rw [trace_cfc_diagonal]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, signedSpectrum]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_neg, erf_neg]
  ring

private theorem exists_matching_pairs_of_splits {n k : ℕ}
    (a : Fin k → ℝ) (p q : Fin n → ℝ) (γ ε : ℝ)
    (hγ : 1 ≤ γ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp₀ : 0 < ∑ i, p i) (hpε : (∑ i, p i) < ε) (hq₁ : (∑ i, q i) = 1)
    (hp₁ : (∑ i, p i) ≤ 1)
    (hmatch : ∀ j, (∑ i, p i * erf (a j * p i)) = ∑ i, q i * erf (a j * q i)) :
    ∃ (ρ₁ σ₁ ρ₂ σ₂ : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) ℂ),
      (ρ₁.IsDiag ∧ σ₁.IsDiag ∧ ρ₂.IsDiag ∧ σ₂.IsDiag) ∧
      (ρ₁.PosSemidef ∧ σ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ σ₂.PosSemidef) ∧
      (ρ₁.trace = 1 ∧ σ₁.trace = 1 ∧ ρ₂.trace = 1 ∧ σ₂.trace = 1) ∧
      (∀ j, gaussianContrast (a j) (ρ₁ - γ • σ₁) = gaussianContrast (a j) (ρ₂ - γ • σ₂)) ∧
      (0 < E γ ρ₁ σ₁ ∧ E γ ρ₁ σ₁ < ε ∧ E γ ρ₂ σ₂ = 1) := by
  obtain ⟨ρ₁, σ₁, hρ₁d, hσ₁d, hρ₁p, hσ₁p, hρ₁t, hσ₁t, hcontrast₁⟩ :=
    exists_diagonal_density_pair (signedSpectrum p γ) (signedSpectrum_pos hp hγ)
      (signedSpectrum_neg hp hγ) hp₁ rfl
  obtain ⟨ρ₂, σ₂, hρ₂d, hσ₂d, hρ₂p, hσ₂p, hρ₂t, hσ₂t, hcontrast₂⟩ :=
    exists_diagonal_density_pair (signedSpectrum q γ) (signedSpectrum_pos hq hγ)
      (signedSpectrum_neg hq hγ) hq₁.le rfl
  have h₁ : ρ₁ - γ • σ₁ = diagonal fun i => (signedSpectrum p γ i : ℂ) := by
    ext i j
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] using
      congrArg (fun A : Matrix _ _ ℂ => A i j) hcontrast₁
  have h₂ : ρ₂ - γ • σ₂ = diagonal fun i => (signedSpectrum q γ i : ℂ) := by
    ext i j
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] using
      congrArg (fun A : Matrix _ _ ℂ => A i j) hcontrast₂
  refine ⟨ρ₁, σ₁, ρ₂, σ₂, ⟨hρ₁d, hσ₁d, hρ₂d, hσ₂d⟩,
    ⟨hρ₁p, hσ₁p, hρ₂p, hσ₂p⟩, ⟨hρ₁t, hσ₁t, hρ₂t, hσ₂t⟩, ?_, ?_⟩
  · intro j
    rw [h₁, h₂, gaussianContrast_signedSpectrum, gaussianContrast_signedSpectrum, hmatch j]
  · unfold E
    rw [h₁, h₂, trace_posPart_diagonal, trace_posPart_diagonal,
      signedSpectrum_pos hp hγ, signedSpectrum_pos hq hγ]
    exact ⟨hp₀, hpε, hq₁⟩

private theorem assemble_splits {k n : ℕ} (a x y : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (u : ℝ) (hu : 0 ≤ u)
    (hn : 0 < n) (hs : (∑ i, y i) + u = 1)
    (hmatch : ∀ j, (∑ i, x i * erf (a j * x i)) =
      (∑ i, y i * erf (a j * y i)) + u * erf (a j * (u / n))) :
    ∃ p q : Fin (k + n) → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∑ i, p i) = (∑ i, x i) ∧ (∑ i, q i) = 1 ∧
      ∀ j, (∑ i, p i * erf (a j * p i)) = ∑ i, q i * erf (a j * q i) := by
  let p : Fin (k + n) → ℝ := Fin.append x (fun _ : Fin n => 0)
  let q : Fin (k + n) → ℝ := Fin.append y (fun _ : Fin n => u / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdiffuse : (n : ℝ) * (u / n) = u := by
    field_simp
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [p] using hx j
    · simp [p]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [q] using hy j
    · simpa [q] using div_nonneg hu (Nat.cast_nonneg n)
  · rw [Fin.sum_univ_add]
    simp [p]
  · rw [Fin.sum_univ_add]
    simpa [q, nsmul_eq_mul, hdiffuse] using hs
  · intro j
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simpa [p, q, nsmul_eq_mul, ← mul_assoc, hdiffuse] using hmatch j


open GaussianJacobianAnchors (exists_gaussianJacobian_basis)
open GaussianDiffuseCore (exists_diffuse_split)

/-- For every prescribed finite set of positive inverse widths, there are diagonal
density pairs in a common finite dimension whose readings agree at all those widths,
with positive-part traces arbitrarily close to zero and exactly one. -/
theorem exists_gaussian_readout_collision (X : Finset ℝ) (hX : ∀ a ∈ X, 0 < a)
    (γ ε : ℝ) (hγ : 1 ≤ γ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ρ₁ σ₁ ρ₂ σ₂ : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) ℂ),
      (ρ₁.IsDiag ∧ σ₁.IsDiag ∧ ρ₂.IsDiag ∧ σ₂.IsDiag) ∧
      (ρ₁.PosSemidef ∧ σ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ σ₂.PosSemidef) ∧
      (ρ₁.trace = 1 ∧ σ₁.trace = 1 ∧ ρ₂.trace = 1 ∧ σ₂.trace = 1) ∧
      (∀ a ∈ X, gaussianContrast a (ρ₁ - γ • σ₁) = gaussianContrast a (ρ₂ - γ • σ₂)) ∧
      (0 < E γ ρ₁ σ₁ ∧ E γ ρ₁ σ₁ < ε ∧ E γ ρ₂ σ₂ = 1) := by
  classical
  let S := insert (1 : ℝ) X
  let k := S.card
  have hk : 0 < k := Finset.card_pos.mpr ⟨1, Finset.mem_insert_self _ _⟩
  let a : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  have ha (i : Fin k) : 0 < a i := by
    rcases Finset.mem_insert.mp (S.orderEmbOfFin_mem rfl i) with h | h
    · rw [h]
      exact one_pos
    · exact hX _ h
  let b := min ε 1 / ((k : ℝ) + 1)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < b := div_pos (lt_min hε one_pos) hden
  obtain ⟨x, B, hx, hB⟩ := exists_gaussianJacobian_basis a a.strictMono ha hb
  have hposx (i : Fin k) : 0 < x i := (hx i).1
  have hsum₀ : 0 < ∑ i, x i := by
    let i₀ : Fin k := ⟨0, hk⟩
    exact (hposx i₀).trans_le
      (Finset.single_le_sum (fun i _ => (hposx i).le) (Finset.mem_univ i₀))
  have hsum : (∑ i, x i) < min ε 1 := calc
    _ ≤ ∑ _ : Fin k, b := Finset.sum_le_sum (fun i _ => (hx i).2.le)
    _ = (k : ℝ) * b := by simp [nsmul_eq_mul]
    _ < min ε 1 := by
      change (k : ℝ) * (min ε 1 / ((k : ℝ) + 1)) < min ε 1
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith [lt_min hε one_pos]
  have hsε := hsum.trans_le (min_le_left ε 1)
  have hs₁ := hsum.trans_le (min_le_right ε 1)
  obtain ⟨n, y, u, hn, hy, hu, htotal, hmatch⟩ := exists_diffuse_split a x hposx hs₁ B hB
  obtain ⟨p, q, hp, hq, hp_sum, hq_sum, hm⟩ :=
    assemble_splits a x y (fun i => (hposx i).le) (fun i => (hy i).le) u hu.le hn htotal hmatch
  rw [← hp_sum] at hsum₀ hsε hs₁
  obtain ⟨ρ₁, σ₁, ρ₂, σ₂, hd, hp', ht, ho, hE⟩ :=
    exists_matching_pairs_of_splits a p q γ ε hγ hp hq hsum₀ hsε hq_sum hs₁.le hm
  refine ⟨k + n, ρ₁, σ₁, ρ₂, σ₂, hd, hp', ht, ?_, hE⟩
  intro v hv
  have hmem : v ∈ S := Finset.mem_insert_of_mem hv
  have hra : Set.range a = (S : Set ℝ) := Finset.range_orderEmbOfFin S rfl
  have hvr : v ∈ Set.range a := by rw [hra]; exact hmem
  obtain ⟨i, rfl⟩ := hvr
  exact ho i

end D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision
