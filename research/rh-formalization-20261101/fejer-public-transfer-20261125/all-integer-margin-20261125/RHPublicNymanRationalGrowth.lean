import NymanRationalGrowthExponent
import RHPublicNymanTaylorBridge

set_option autoImplicit false
noncomputable section
open Complex Filter
open scoped Topology
open NymanRationalSmoothInterpolant NymanRationalSmoothPhysical NymanSmoothExactErrorUpper

namespace PublicNymanRationalGrowth

/-- The independently checked compact prime-error estimate, through its
actual half-plane nonvanishing intermediate, supplies this explicit rational statistic. -/
theorem finite_error_subpower : ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
    ∀ N : ℕ, 0<N → (finiteError N (N^3):ℝ)≤C*(N:ℝ)^ε := by
  intro ε hε
  let b := (1:ℝ)/2 + min (ε/2) (1/4)
  have hmin : 0 < min (ε/2) (1/4) := lt_min (by linarith) (by norm_num)
  have hb : (1:ℝ)/2<b := by dsimp [b]; linarith
  have hb1 : b<1 := by dsimp [b]; linarith [min_le_right (ε/2) (1/4:ℝ)]
  have hbe : 2*b-1≤ε := by dsimp [b]; linarith [min_le_left (ε/2) (1/4:ℝ)]
  obtain ⟨C,hC,hD⟩ := finite_error_upper_of_zero_free (θ:=1/2) le_rfl hb hb1
    PublicCoreNymanTaylorBridge.supplier_zeta_half_free
  refine ⟨C,hC,fun N hN => (hD N hN).trans ?_⟩
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hbe) hC.le

/-- The literal (N^{-\delta}D_N\) limit needed by the native shrinking-support proof. -/
theorem normalized_finite_error_tendsto (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)⁻¹)^δ * (finiteError (n+1) ((n+1)^3):ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hD⟩ := finite_error_subpower (δ/2) (by linarith)
  have hnat : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n≤n+1) tendsto_id
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnat
  have hR : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(δ/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_rpow_neg_atTop (show 0<δ/2 by linarith)).comp hN
  have hRC : Tendsto (fun n : ℕ => C*((n+1:ℕ):ℝ)^(-(δ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul C
  apply squeeze_zero (fun n => by
    have hD0 : (0:ℝ)≤(finiteError (n+1) ((n+1)^3):ℝ) := by
      unfold finiteError errorTerm
      push_cast
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    exact mul_nonneg (by positivity) hD0) _ hRC
  intro n
  let X : ℝ := ((n+1:ℕ):ℝ)
  have hX : 0<X := by dsimp [X]; positivity
  have h := hD (n+1) (by omega)
  calc
    _ ≤ X⁻¹^δ*(C*X^(δ/2)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C*X^(-(δ/2)) := by
      rw [Real.inv_rpow hX.le,← Real.rpow_neg hX.le]
      rw [show X^(-δ)*(C*X^(δ/2))=C*(X^(-δ)*X^(δ/2)) by ring,
        ← Real.rpow_add hX,show -δ+δ/2=-(δ/2) by ring]

/-- RH via actual explicit rational interpolation and the shrinking-support
Mellin zero obstruction. The compact arithmetic estimate is the upstream supplier. -/
theorem riemannHypothesis_via_finite_rational_growth : RiemannHypothesis := by
  apply rh_of_finite_subpower (fun n : ℕ => n+1) (fun n => by omega)
  · exact tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n≤n+1) tendsto_id
  · exact normalized_finite_error_tendsto

#print axioms finite_error_subpower
#print axioms normalized_finite_error_tendsto
#print axioms riemannHypothesis_via_finite_rational_growth
end PublicNymanRationalGrowth
