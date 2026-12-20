/- GID: D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.ShiftedLegendre]
   utility: none
   digest: Exact scaled Legendre tail Grams and the corresponding spatial kernel factorization. -/

import D5.S3.Analytic.PolynomialL2Derivative
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite Gram of the scaled Legendre tail

The larger polynomial plane is represented in normalized shifted Legendre
coordinates. Its energy on the tail is the quadratic form of the scaled Gram
after a diagonal change of signs. On a positive proper tail, both the tail and
its complement have strictly positive energy for every nonzero coefficient
vector. The spatial integral operator factors through the same columns.
See Books #10399, equations (3)–(4).
-/

noncomputable section

open Polynomial Finset Filter MeasureTheory Set
open scoped Matrix ENNReal InnerProductSpace
open D5.S3.Analytic.PolynomialL2Derivative (legendreC expansion expansion_parseval
  coefficientEnergy weight)

namespace D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre

/-- A degree-indexed column of the normalized polynomial plane in the unit coordinate. -/
def unitColumn (j : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (weight j) * (shiftedLegendre j).aeval r

/-- The unsigned column after the change of variable `x = k²(1-r)`. -/
def scaledColumn (k j : ℕ) (x : ℝ) : ℝ :=
  unitColumn j (x / (k : ℝ) ^ 2) / k

/-- The tail Gram in the original unit coordinate, with lower endpoint `a`. -/
def tailGram (k : ℕ) (a : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ r in a..1, unitColumn i r * unitColumn j r

/-- The Gram on a scaled window of length `h`. -/
def scaledGram (k : ℕ) (h : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ x in 0..h, scaledColumn k i x * scaledColumn k j x

private theorem unitColumn_continuous (j : ℕ) : Continuous (unitColumn j) := by
  unfold unitColumn
  apply continuous_const.mul
  rw [show (fun r : ℝ => (shiftedLegendre j).aeval r) =
      (fun r : ℝ => ((shiftedLegendre j).map (algebraMap ℤ ℝ)).eval r) by
    funext r
    rw [aeval_def, eval₂_eq_eval_map]]
  exact Polynomial.continuous _

private theorem polynomial_energy_pos {p : ℂ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < ∫ x in a..b, ‖p.eval (x : ℂ)‖ ^ 2 := by
  have hc : Continuous (fun x : ℝ => ‖p.eval (x : ℂ)‖ ^ 2) :=
    ((p.continuous.comp Complex.continuous_ofReal).norm).pow 2
  have hn : ∀ x : ℝ, 0 ≤ ‖p.eval (x : ℂ)‖ ^ 2 := fun _ => sq_nonneg _
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hab.le fun x _ => hn x) ?_
  intro hz
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Filter.Eventually.of_forall hn) (hc.intervalIntegrable a b)).mp hz.symm
  have hzero := Measure.eqOn_Ioc_of_ae_eq volume hae hc.continuousOn continuous_zero.continuousOn
  apply hp (p.eq_zero_of_infinite_isRoot ?_)
  refine ((Set.Ioc_infinite hab).image Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero hx))

private theorem unitEnergy_eq {k : ℕ} (v : Fin k → ℝ) (a b : ℝ) :
    let coefficients := fun j : ℕ => if hj : j < k then
      (↑(v ⟨j, hj⟩ * Real.sqrt (weight j)) : ℂ) else 0
    (∫ r in a..b, (∑ j : Fin k, v j * unitColumn j r)^2) =
      ∫ r in a..b, ‖(expansion k coefficients).eval (r : ℂ)‖ ^ 2 := by
  dsimp only
  apply intervalIntegral.integral_congr
  intro r _
  have he (j : ℕ) :
      (legendreC j).eval (r : ℂ) = ↑((shiftedLegendre j).aeval r : ℝ) := by
    rw [legendreC, aeval_def, eval₂_eq_eval_map]
    change _ = Complex.ofRealHom (eval r _)
    rw [← eval₂_at_apply, eval₂_eq_eval_map, Polynomial.map_map]
    have hm : (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) = Int.castRingHom ℂ :=
      RingHom.ext fun z => by simp [Int.castRingHom]
    rw [hm]
    rfl
  dsimp only
  rw [expansion, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  simp_rw [eval_mul, eval_C, he]
  simp only [Fin.isLt, ↓reduceDIte, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, unitColumn, mul_assoc]

private theorem tail_energy {k : ℕ} (v : Fin k → ℝ) (a : ℝ) :
    v ⬝ᵥ (tailGram k a *ᵥ v) = ∫ r in a..1, (∑ j : Fin k, v j * unitColumn j r)^2 := by
  have hi (i j : Fin k) : IntervalIntegrable
      (fun r => (v i * unitColumn i r) * (v j * unitColumn j r)) volume a 1 :=
    ((continuous_const.mul (unitColumn_continuous i)).mul
      (continuous_const.mul (unitColumn_continuous j))).intervalIntegrable _ _
  simp only [dotProduct, Matrix.mulVec, tailGram, pow_two, sum_mul, mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => hi j i)]
    apply sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  · intro i _
    have hc (j : Fin k) : Continuous (fun r => v j * unitColumn j r * (v i * unitColumn i r)) :=
      (continuous_const.mul (unitColumn_continuous j)).mul
        (continuous_const.mul (unitColumn_continuous i))
    exact (continuous_finsetSum univ fun j _ => hc j).intervalIntegrable a 1

private theorem tail_entry_scaled {k : ℕ} (hk : 0 < k) (a : ℝ) (i j : Fin k) :
    tailGram k a i j = (-1 : ℝ) ^ (i.val + j.val) *
      scaledGram k ((k : ℝ) ^ 2 * (1 - a)) i j := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let f : ℝ → ℝ := fun r => unitColumn i r * unitColumn j r
  have reflect := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - a) f 1
  rw [sub_zero, sub_sub_cancel] at reflect
  have parity (n : ℕ) (r : ℝ) :
      unitColumn n (1 - r) = (-1 : ℝ) ^ n * unitColumn n r := by
    have hs := shiftedLegendre_eval_symm n (1 - r)
    rw [sub_sub_cancel] at hs
    unfold unitColumn
    rw [hs]
    ring
  have hs (x : ℝ) : f (1 - x) = (-1 : ℝ) ^ (i.val + j.val) * f x := by
    simp only [f, parity, pow_add]
    ring
  have scale := intervalIntegral.inv_smul_integral_comp_div
    (a := 0) (b := (k : ℝ)^2 * (1 - a)) f ((k : ℝ)^2)
  rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hk')] at scale
  change (∫ r in a..1, f r) = _
  rw [← reflect]
  simp_rw [hs]
  rw [intervalIntegral.integral_const_mul, ← scale]
  congr 1
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [scaledColumn]
  ring

/-- The signed scaled Gram gives the exact tail matrix. At coincident cuts its
matrix is zero. On a positive proper tail, the quadratic form lies strictly
between zero and the squared coefficient norm for every nonzero vector. -/
theorem tail_gram_readout {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (∀ i j : Fin k, tailGram k a i j = (-1 : ℝ) ^ (i.val + j.val) *
      scaledGram k ((k : ℝ)^2 * (1 - a)) i j) ∧
    (a = 1 → scaledGram k ((k : ℝ)^2 * (1 - a)) = 0) ∧
    (a < 1 → (scaledGram k ((k : ℝ)^2 * (1 - a))).PosDef ∧
      ∀ v : Fin k → ℝ, v ≠ 0 → 0 < a →
        v ⬝ᵥ (scaledGram k ((k : ℝ)^2 * (1 - a)) *ᵥ v) < ∑ j : Fin k, (v j)^2) := by
  refine ⟨tail_entry_scaled hk a, ?_, ?_⟩
  · rintro rfl
    ext i j
    simp [scaledGram]
  · intro hait
    let G := scaledGram k ((k : ℝ)^2 * (1 - a))
    have hform (v : Fin k → ℝ) (hv : v ≠ 0) :
        0 < v ⬝ᵥ (G *ᵥ v) ∧
          (0 < a → v ⬝ᵥ (G *ᵥ v) < ∑ j : Fin k, (v j)^2) := by
      let w (j : Fin k) := (-1 : ℝ) ^ j.val * v j
      have hsign (j : Fin k) : ((-1 : ℝ) ^ j.val)^2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      have hw : w ≠ 0 := by
        intro h
        apply hv
        funext j
        exact (mul_eq_zero.mp (congrFun h j)).resolve_left (pow_ne_zero _ (by norm_num))
      have hquad : w ⬝ᵥ (tailGram k a *ᵥ w) = v ⬝ᵥ (G *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [tail_entry_scaled hk a i j, pow_add]
        change ((-1 : ℝ) ^ i.val * v i) *
          (((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val * G i j) *
            ((-1 : ℝ) ^ j.val * v j)) = _
        calc
          _ = ((-1 : ℝ)^i.val)^2 * ((-1 : ℝ)^j.val)^2 * (v i * (G i j * v j)) := by ring
          _ = _ := by rw [hsign, hsign, one_mul, one_mul]
      have hsquares : (∑ j : Fin k, (w j)^2) = ∑ j : Fin k, (v j)^2 := by
        apply sum_congr rfl
        intro j _
        rw [show w j = (-1 : ℝ)^j.val * v j from rfl, mul_pow, hsign, one_mul]
      rw [← hquad, ← hsquares]
      clear hquad hsquares hsign
      let c (j : ℕ) : ℂ := if hj : j < k then
        ↑(w ⟨j, hj⟩ * Real.sqrt (weight j)) else 0
      let p := expansion k c
      have hn (j : ℕ) : 0 < weight j := by unfold weight; positivity
      have hpEnergy : (∫ r in (0 : ℝ)..1, ‖p.eval (r : ℂ)‖ ^ 2) =
          ∑ j : Fin k, (w j)^2 := by
        rw [expansion_parseval, coefficientEnergy, ← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j _
        simp only [c, Fin.isLt, ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, Real.sq_sqrt (hn j).le, mul_div_cancel_right₀ _ (hn j).ne']
      have hp : p ≠ 0 := by
        intro h
        have hsum : (∑ j : Fin k, (w j)^2) = 0 := by simpa [h] using hpEnergy.symm
        apply hw
        funext j
        exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp
          hsum j (mem_univ _))
      rw [tail_energy, unitEnergy_eq]
      refine ⟨polynomial_energy_pos hp hait, fun ha0 => ?_⟩
      change (∫ r in a..1, ‖p.eval (r : ℂ)‖ ^ 2) < _
      have hc : Continuous (fun r : ℝ => ‖p.eval (r : ℂ)‖ ^ 2) :=
        ((p.continuous.comp Complex.continuous_ofReal).norm).pow 2
      rw [← hpEnergy, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
      exact lt_add_of_pos_left _ (polynomial_energy_pos hp ha0)
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun _ hv => ?_),
      fun v hv ha => (hform v hv).2 ha⟩
    · ext i j
      change (∫ x in 0.._, scaledColumn k j x * scaledColumn k i x) =
        ∫ x in 0.._, scaledColumn k i x * scaledColumn k j x
      simp_rw [mul_comm (scaledColumn k j _)]
    · simpa only [star_trivial] using (hform _ hv).1


/-- Lebesgue measure on the open scaled window. -/
def windowMeasure (h : ℝ) : Measure ℝ := volume.restrict (Ioo 0 h)

/-- The spatial space of the scaled compression. -/
abbrev WindowL2 (h : ℝ) := Lp ℂ 2 (windowMeasure h)

/-- The real kernel of equation (4), as the finite sum of column products. -/
def scaledKernel (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin k, scaledColumn k j x * scaledColumn k j y

private instance (h : ℝ) : IsFiniteMeasure (windowMeasure h) :=
  ⟨by simp [windowMeasure, Real.volume_Ioo]⟩

private theorem scaledColumn_continuous (k j : ℕ) : Continuous (scaledColumn k j) :=
  ((unitColumn_continuous j).comp (continuous_id.div_const _)).div_const _

private theorem columnMemLp (k j : ℕ) (h : ℝ) :
    MemLp (fun x => (scaledColumn k j x : ℂ)) 2 (windowMeasure h) := by
  have hc := Complex.continuous_ofReal.comp (scaledColumn_continuous k j)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := h)).bddAbove_image hc.norm.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := h))]
    with x hx
  exact hB (mem_image_of_mem _ (Ioo_subset_Icc_self hx))

/-- A scaled Legendre column as a vector of the spatial Hilbert space. -/
def windowColumn (k j : ℕ) (h : ℝ) : WindowL2 h :=
  (columnMemLp k j h).toLp _

private theorem kernelMemLp (k : ℕ) (h : ℝ) :
    MemLp (fun p : ℝ × ℝ => (scaledKernel k p.1 p.2 : ℂ))
      2 ((windowMeasure h).prod (windowMeasure h)) := by
  have hc : Continuous (fun p : ℝ × ℝ => (scaledKernel k p.1 p.2 : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    exact continuous_finsetSum _ fun j _ => ((scaledColumn_continuous k j).comp continuous_fst).mul
      ((scaledColumn_continuous k j).comp continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.norm.continuousOn
    (K := Icc 0 h ×ˢ Icc 0 h)
  apply MemLp.of_bound hc.aestronglyMeasurable B
  have hm : ∀ᵐ x ∂windowMeasure h, x ∈ Icc 0 h :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun _ hx => Ioo_subset_Icc_self hx
  filter_upwards [(Measure.ae_prod_mem_iff_ae_ae_mem
    (measurableSet_Icc.prod measurableSet_Icc)).2
    (hm.mono fun _ hx => hm.mono fun _ hy => ⟨hx, hy⟩)] with p hp
  exact hB (mem_image_of_mem _ hp)

/-- The integral operator of the finite hard-edge kernel on the scaled window. -/
def spatialCompression (k : ℕ) (h : ℝ) : WindowL2 h →L[ℂ] WindowL2 h :=
  NullConeGravity.integralKernelOp (windowMeasure h) _ (kernelMemLp k h)

/-- The spatial compression is the sum of the rank-one Grams of its actual
scaled Legendre columns. This includes the empty window. -/
theorem spatial_compression_factorization (k : ℕ) (h : ℝ) :
    (spatialCompression k h =
      ∑ j : Fin k, InnerProductSpace.rankOne ℂ (windowColumn k j h) (windowColumn k j h)) ∧
    (0 ≤ h → ∀ i j : Fin k, ⟪windowColumn k i h, windowColumn k j h⟫_ℂ =
      (scaledGram k h i j : ℂ)) ∧
    (h = 0 → spatialCompression k h = 0) := by
  have hcol (j : Fin k) :
      (windowColumn k j h : ℝ → ℂ) =ᵐ[windowMeasure h] fun x => (scaledColumn k j x : ℂ) :=
    (columnMemLp k j h).coeFn_toLp
  refine ⟨?_, ?_, ?_⟩
  · ext f : 1
    simp only [_root_.sum_apply, InnerProductSpace.rankOne_apply]
    apply Lp.ext
    have hinn (j : Fin k) :
        (fun y => ⟪windowColumn k j h y, f y⟫_ℂ) =ᵐ[windowMeasure h]
          fun y => (scaledColumn k j y : ℂ) * f y := by
      filter_upwards [hcol j] with y hy
      rw [hy, RCLike.inner_apply']
      simp
    have hint (j : Fin k) :
        Integrable (fun y => (scaledColumn k j y : ℂ) * f y) (windowMeasure h) :=
      (L2.integrable_inner _ _).congr (hinn j)
    have heval (j : Fin k) :
        (↑(⟪windowColumn k j h, f⟫_ℂ • windowColumn k j h) : ℝ → ℂ) =ᵐ[windowMeasure h]
          fun x => (∫ y, (scaledColumn k j y : ℂ) * f y ∂windowMeasure h) *
            (scaledColumn k j x : ℂ) := by
      filter_upwards [Lp.coeFn_smul ⟪windowColumn k j h, f⟫_ℂ (windowColumn k j h), hcol j]
        with x hx hcx
      rw [hx]
      change ⟪windowColumn k j h, f⟫_ℂ * windowColumn k j h x = _
      rw [hcx, L2.inner_def, integral_congr_ae (hinn j)]
    filter_upwards [NullConeGravity.integralKernelOp_ae _ _ (kernelMemLp k h) f,
      Lp.coeFn_finsetSum univ (fun j : Fin k => ⟪windowColumn k j h, f⟫_ℂ • windowColumn k j h),
      ae_all_iff.2 heval] with x hleft hsum hall
    rw [spatialCompression, hleft, hsum]
    simp only [Finset.sum_apply, hall, scaledKernel, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [integral_finsetSum univ (fun j _ => (hint j).const_mul _)]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul, mul_comm]
  · intro hh i j
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((scaledColumn k i x * scaledColumn k j x : ℝ) : ℂ) ∂windowMeasure h := by
        apply integral_congr_ae
        filter_upwards [hcol i, hcol j] with x hi hj
        rw [hi, hj, RCLike.inner_apply']
        simp
      _ = _ := by
        have hm : windowMeasure h = volume.restrict (Ioc 0 h) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc
        let g (x : ℝ) : ℝ := scaledColumn k i x * scaledColumn k j x
        calc
          _ = Complex.ofReal (∫ x, g x ∂(volume.restrict (Ioc 0 h))) := by
            rw [hm]
            exact integral_complex_ofReal
          _ = _ := congrArg Complex.ofReal (intervalIntegral.integral_of_le hh).symm
  · rintro rfl
    ext f : 1
    apply Lp.ext
    simp [windowMeasure, Filter.EventuallyEq]

end D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre
