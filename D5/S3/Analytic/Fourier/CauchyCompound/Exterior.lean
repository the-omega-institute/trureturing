/- GID: D5/S3/Analytic/Fourier/CauchyCompound/Exterior
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/Exterior
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Ordered-chamber decomposition and signed Cauchy kernel transport. -/

import D5.S3.Analytic.Fourier.CauchyCompoundOperator

/-! # Ordered chambers in the Cauchy compound cube -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.Exterior

open MeasureTheory Set Filter
open CauchyCompoundMoment CauchyCompoundBounds CauchyCompoundOperator
open scoped ENNReal Function

noncomputable section

variable {k : ℕ}

private abbrev TupleSpace (k : ℕ) := Fin k → ℝ

/-- Product of one-dimensional Lebesgue measures restricted to the open interval. -/
def cubeMeasure (k : ℕ) (m : ℝ) : Measure (TupleSpace k) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioo 0 m)

private def cube (k : ℕ) (m : ℝ) : Set (TupleSpace k) :=
  univ.pi fun _ => Ioo 0 m

private theorem cubeMeasure_eq (m : ℝ) : cubeMeasure k m = volume.restrict (cube k m) := by
  rw [cubeMeasure, cube, ← Measure.restrict_pi_pi, ← volume_pi]

private theorem chamber_subset_cube (m : ℝ) : orderedChamber m ⊆ cube k m :=
  fun _ h => mem_univ_pi.mpr h.2

private theorem ae_mem_cube (m : ℝ) : ∀ᵐ x ∂cubeMeasure k m, x ∈ cube k m := by
  rw [cubeMeasure_eq]
  exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- Permutation of real tuple coordinates, acting by precomposition with the inverse. -/
def permute (σ : Equiv.Perm (Fin k)) : TupleSpace k ≃ᵐ TupleSpace k :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ

private theorem permute_apply (σ : Equiv.Perm (Fin k)) (x : TupleSpace k) (i : Fin k) :
    permute σ x i = x (σ.symm i) := by
  rw [← σ.apply_symm_apply i, permute, MeasurableEquiv.piCongrLeft_apply_apply]
  simp

private theorem permute_symm_apply (σ : Equiv.Perm (Fin k)) (x : TupleSpace k) (i : Fin k) :
    (permute σ).symm x i = x (σ i) := rfl

private theorem permute_volume (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (permute σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ

/-- Every coordinate permutation preserves the restricted product measure. -/
theorem permute_cubeMeasure (m : ℝ) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (permute σ) (cubeMeasure k m) (cubeMeasure k m) :=
  measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ).restrict
    (Ioo 0 m)) σ

private def chamber (m : ℝ) (σ : Equiv.Perm (Fin k)) : Set (TupleSpace k) :=
  (permute σ).symm ⁻¹' orderedChamber m

private theorem measurableSet_chamber (m : ℝ) (σ : Equiv.Perm (Fin k)) :
    MeasurableSet (chamber m σ) :=
  (orderedChamber_open m).measurableSet.preimage (permute σ).symm.measurable

private theorem sorting_perm {m : ℝ} {σ : Equiv.Perm (Fin k)} {x : TupleSpace k}
    (hx : x ∈ chamber m σ) : σ = Tuple.sort x := by
  have h : StrictMono (x ∘ σ) := hx.1
  exact Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ hij he => ((h hij).ne he).elim⟩

private theorem disjoint_chambers (m : ℝ) :
    Pairwise (Disjoint on (chamber (k := k) m)) := by
  intro σ τ h
  exact disjoint_left.mpr fun _ hx hy => h ((sorting_perm hx).trans (sorting_perm hy).symm)

private theorem iUnion_chamber (m : ℝ) :
    (⋃ σ, chamber (k := k) m σ) = {x ∈ cube k m | Function.Injective x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨σ, hs⟩ := mem_iUnion.mp hx
    have hmono : StrictMono (x ∘ σ) := hs.1
    refine ⟨mem_univ_pi.mpr fun i => ?_, fun i j hij => ?_⟩
    · simpa [permute_symm_apply] using hs.2 (σ.symm i)
    · have he : (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij
      exact σ.symm.injective (hmono.injective he)
  · rintro ⟨hx, hi⟩
    exact mem_iUnion.mpr ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
      (hi.comp (Tuple.sort x).injective), fun i => mem_univ_pi.mp hx (Tuple.sort x i)⟩

private theorem ae_injective : ∀ᵐ x : TupleSpace k ∂volume, Function.Injective x := by
  classical
  have h (i j : Fin k) (hij : i ≠ j) : ∀ᵐ x : TupleSpace k ∂volume, x i ≠ x j := by
    let L : TupleSpace k →ₗ[ℝ] ℝ := (LinearMap.proj i : TupleSpace k →ₗ[ℝ] ℝ) - LinearMap.proj j
    have hker : LinearMap.ker L ≠ ⊤ := by
      rw [Ne, LinearMap.ker_eq_top]
      intro h
      have hval := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
      have hz : L (Pi.single i (1 : ℝ)) = 0 := hval
      simp [L, LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hz
    rw [ae_iff]
    have hset : (LinearMap.ker L : Set (TupleSpace k)) = {x | x i = x j} := by
      ext x
      simp [L, LinearMap.mem_ker, LinearMap.proj_apply, sub_eq_zero]
    simpa only [not_not, hset] using Measure.addHaar_submodule volume (LinearMap.ker L) hker
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun hij : i ≠ j => h i j hij] with x hx
  exact fun i j he => by_contra fun hij => hx i j hij he

private theorem permute_chamber (m : ℝ) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (permute σ) (compoundMeasure k m) (volume.restrict (chamber m σ)) := by
  have hp := (permute_volume σ).restrict_preimage (measurableSet_chamber m σ)
  have hpre : (permute σ) ⁻¹' chamber m σ = orderedChamber m := by
    ext x
    change (permute σ).symm (permute σ x) ∈ orderedChamber m ↔ x ∈ orderedChamber m
    rw [MeasurableEquiv.symm_apply_apply]
  simpa only [hpre, compoundMeasure] using hp

/-- The product measure is the sum of the pushforwards of the existing chamber measure.
The chambers are disjoint and their complement in the cube lies in the null equality hyperplanes. -/
theorem cubeMeasure_eq_sum (m : ℝ) :
    cubeMeasure k m = ∑ σ : Equiv.Perm (Fin k),
      Measure.map (permute σ) (compoundMeasure k m) := by
  simp only [(permute_chamber m _).map_eq]
  rw [cubeMeasure_eq, ← Measure.sum_fintype,
    ← Measure.restrict_iUnion (disjoint_chambers m) (measurableSet_chamber m)]
  apply Measure.restrict_congr_set
  filter_upwards [ae_injective (k := k)] with x hx
  simp [iUnion_chamber, hx]


private theorem compoundMeasure_le_cubeMeasure (m : ℝ) : compoundMeasure k m ≤ cubeMeasure k m := by
  rw [cubeMeasure_eq]
  exact Measure.restrict_mono (chamber_subset_cube m) le_rfl

instance (m : ℝ) : SigmaFinite (cubeMeasure k m) := by
  unfold cubeMeasure
  infer_instance

/-- The complex scalar representing the sign of a finite permutation. -/
def permSign (σ : Equiv.Perm (Fin k)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- The coordinatewise product of the actual signed scalar kernels. -/
def productKernel (N b : ℝ) (U X : TupleSpace k) : ℂ :=
  ∏ i, (continuedCauchy N b (U i) (X i) : ℂ)

private theorem productKernel_measurable (N b : ℝ) :
    Measurable (fun p : TupleSpace k × TupleSpace k => productKernel N b p.1 p.2) := by
  apply Finset.measurable_prod
  intro i _
  have heval : Measurable (fun p : TupleSpace k × TupleSpace k => (p.1 i, p.2 i)) := by
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp ((measurable_scalar N b).comp heval)

/-- The product kernel is square-integrable on the closed signed parameter interval. -/
theorem productKernel_memLp {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    MemLp (fun p : TupleSpace k × TupleSpace k => productKernel N b p.1 p.2) 2
      ((cubeMeasure k m).prod (cubeMeasure k m)) := by
  let A : TupleSpace k → ℝ := fun X => ∏ i, continuedCauchyMajorant N (X i) ^ 2
  have hA : Integrable A (cubeMeasure k m) :=
    Integrable.fintype_prod (ι := Fin k) (fun _ => majorant_sq_integrable (N := N) hm)
  have hmeas := productKernel_measurable (k := k) N b
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  refine (hA.mul_prod hA).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
  have hs : MeasurableSet (cube k m) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he := ae_mem_cube (k := k) m
  have hpair := (Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod hs)).mpr
    (he.mono fun _ hU => he.mono fun _ hX => ⟨hU, hX⟩)
  filter_upwards [hpair] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖productKernel N b p.1 p.2‖ ^ 2 ≤ A p.1 * A p.2
  simp only [A, productKernel, norm_prod, Complex.norm_real]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_continuedCauchy_le_majorant hN hb
    (mem_univ_pi.mp hp.1 i).1 (mem_univ_pi.mp hp.2 i).1) 2

/-- The product-kernel operator on the actual complex product-cube L². -/
def continuedCauchyProductOp (k : ℕ) {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) : Lp ℂ 2 (cubeMeasure k m) →L[ℂ] Lp ℂ 2 (cubeMeasure k m) :=
  NullConeGravity.integralKernelOp _ (fun p => productKernel N b p.1 p.2)
    (productKernel_memLp hN hm hb)

private theorem productKernel_perm_input (N b : ℝ) (U X : TupleSpace k)
    (σ : Equiv.Perm (Fin k)) :
    productKernel N b U (permute σ X) =
      ∏ i, (continuedCauchy N b (U (σ i)) (X i) : ℂ) := by
  unfold productKernel
  calc
    _ = ∏ i, (continuedCauchy N b (U (σ i)) (permute σ X (σ i)) : ℂ) :=
      (Equiv.prod_comp σ (fun i => (continuedCauchy N b (U i) (permute σ X i) : ℂ))).symm
    _ = _ := by simp only [permute_apply, Equiv.symm_apply_apply]

private theorem sum_signed_product (N b : ℝ) (U X : TupleSpace k) :
    (∑ σ, productKernel N b U (permute σ X) * permSign σ) =
      (continuedCauchyCompound N b U X : ℂ) := by
  classical
  simp only [continuedCauchyCompound, Matrix.det_apply', Matrix.of_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_intCast, productKernel_perm_input,
    permSign]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem integral_cube_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℝ) {g : TupleSpace k → G}
    (hg : Integrable g (cubeMeasure k m)) :
    (∫ x, g x ∂cubeMeasure k m) =
      ∑ σ : Equiv.Perm (Fin k), ∫ x, g (permute σ x) ∂compoundMeasure k m := by
  rw [cubeMeasure_eq_sum] at hg ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hg)]
  apply Finset.sum_congr rfl
  intro σ _
  exact (MeasurePreserving.integral_comp ⟨(permute σ).measurable, rfl⟩
    (permute σ).measurableEmbedding g).symm

private theorem continuedCauchyProductOp_integral_compound_ae {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (F : Lp ℂ 2 (cubeMeasure k m)) (f : Lp ℂ 2 (compoundMeasure k m))
    (hF : ∀ σ : Equiv.Perm (Fin k), ∀ᵐ X ∂compoundMeasure k m,
      F (permute σ X) = permSign σ * f X) :
    (continuedCauchyProductOp k hN hm hb F : TupleSpace k → ℂ) =ᵐ[cubeMeasure k m]
      fun U => ∫ X, (continuedCauchyCompound N b U X : ℂ) * f X ∂compoundMeasure k m := by
  have hK := productKernel_memLp (k := k) hN hm hb
  have hrows := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hop := NullConeGravity.integralKernelOp_ae (cubeMeasure k m) _ hK F
  filter_upwards [hop, hK.aestronglyMeasurable.prodMk_left, hrows.prod_right_ae]
    with U hU hme hi
  have hg : Integrable (fun X => productKernel N b U X * F X) (cubeMeasure k m) :=
    ((memLp_two_iff_integrable_sq_norm hme).mpr hi).integrable_mul (Lp.memLp F)
  change continuedCauchyProductOp k hN hm hb F U = _
  rw [show continuedCauchyProductOp k hN hm hb F U = _ from hU, integral_cube_eq_sum m hg]
  have hσ (σ : Equiv.Perm (Fin k)) :
      Integrable (fun X => productKernel N b U (permute σ X) * (permSign σ * f X))
        (compoundMeasure k m) := by
    have hmap : Measure.map (permute σ) (compoundMeasure k m) ≤ cubeMeasure k m := by
      rw [(permute_chamber m σ).map_eq, cubeMeasure_eq]
      apply Measure.restrict_mono _ le_rfl
      intro X hX
      exact mem_univ_pi.mpr fun i => by simpa [permute_symm_apply] using hX.2 (σ.symm i)
    exact ((hg.mono_measure hmap).comp_measurable (permute σ).measurable).congr
      ((hF σ).mono fun X hX => congrArg (productKernel N b U (permute σ X) * ·) hX)
  calc
    _ = ∑ σ : Equiv.Perm (Fin k),
        ∫ X, productKernel N b U (permute σ X) * (permSign σ * f X) ∂compoundMeasure k m :=
      Finset.sum_congr rfl fun σ _ =>
        integral_congr_ae ((hF σ).mono fun X hX =>
          congrArg (productKernel N b U (permute σ X) * ·) hX)
    _ = ∫ X, (continuedCauchyCompound N b U X : ℂ) * f X ∂compoundMeasure k m := by
      rw [← integral_finsetSum Finset.univ fun σ _ => hσ σ]
      apply integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [← mul_assoc, ← Finset.sum_mul, sum_signed_product]


private theorem on_chamber {m : ℝ} {X : TupleSpace k} (hX : X ∈ orderedChamber m)
    (σ : Equiv.Perm (Fin k)) : permute σ X ∈ chamber m σ := by
  change (permute σ).symm (permute σ X) ∈ orderedChamber m
  rwa [MeasurableEquiv.symm_apply_apply]

private theorem ae_cube_iff {m : ℝ} {p : TupleSpace k → Prop} :
    (∀ᵐ X ∂cubeMeasure k m, p X) ↔
      ∀ σ : Equiv.Perm (Fin k), ∀ᵐ X ∂compoundMeasure k m, p (permute σ X) := by
  rw [cubeMeasure_eq_sum, ← Measure.sum_fintype, Measure.ae_sum_iff]
  exact forall_congr' fun σ => (permute σ).measurableEmbedding.ae_map_iff

private def signedCopy (m : ℝ) (f : TupleSpace k → ℂ) (Y : TupleSpace k) : ℂ :=
  ∑ σ, (chamber m σ).indicator (fun Y => permSign σ * f ((permute σ).symm Y)) Y

private theorem signedCopy_permute {m : ℝ} (f : TupleSpace k → ℂ)
    (σ : Equiv.Perm (Fin k)) {X : TupleSpace k} (hX : X ∈ orderedChamber m) :
    signedCopy m f (permute σ X) = permSign σ * f X := by
  classical
  have hσ := on_chamber hX σ
  unfold signedCopy
  rw [Finset.sum_eq_single σ]
  · simp [hσ]
  · intro τ _ hτσ
    exact indicator_of_notMem (fun hτ => (disjoint_left.mp (disjoint_chambers m hτσ)) hτ hσ) _
  · simp

private theorem norm_permSign (σ : Equiv.Perm (Fin k)) : ‖permSign σ‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]

private theorem signedCopy_memLp {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m)) :
    MemLp (signedCopy m f) 2 (cubeMeasure k m) := by
  have hmeas : StronglyMeasurable (signedCopy m f) := by
    let term (σ : Equiv.Perm (Fin k)) : TupleSpace k → ℂ :=
      (chamber m σ).indicator (fun Y => permSign σ * f ((permute σ).symm Y))
    have hsum : StronglyMeasurable (∑ σ, term σ) := by
      apply Finset.stronglyMeasurable_sum
      intro σ _
      exact (((Lp.stronglyMeasurable f).comp_measurable (permute σ).symm.measurable).const_mul
        _).indicator (measurableSet_chamber m σ)
    have heq : signedCopy m f = ∑ σ, term σ := by
      funext Y
      rw [Finset.sum_apply]
      rfl
    exact heq.symm ▸ hsum
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  rw [cubeMeasure_eq_sum]
  apply integrable_finsetSum_measure.mpr
  intro σ _
  apply (permute σ).measurableEmbedding.integrable_map_iff.mpr
  refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).congr ?_
  filter_upwards [ae_restrict_mem (orderedChamber_open (k := k) m).measurableSet] with X hX
  change ‖f X‖ ^ 2 = ‖signedCopy m f (permute σ X)‖ ^ 2
  rw [signedCopy_permute f σ hX, norm_mul, norm_permSign, one_mul]

private def signedCopyLp {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m)) :
    Lp ℂ 2 (cubeMeasure k m) :=
  (signedCopy_memLp f).toLp _

private theorem signedCopyLp_ae {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m))
    (σ : Equiv.Perm (Fin k)) :
    ∀ᵐ X ∂compoundMeasure k m, signedCopyLp f (permute σ X) = permSign σ * f X := by
  filter_upwards [ae_cube_iff.mp (signedCopy_memLp f).coeFn_toLp σ,
    ae_restrict_mem (orderedChamber_open (k := k) m).measurableSet] with X h hX
  exact h.trans (signedCopy_permute f σ hX)

private theorem integral_sq_norm_lp {μ : Measure (TupleSpace k)} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

private theorem norm_signedCopyLp {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m)) :
    ‖signedCopyLp f‖ = Real.sqrt (k.factorial : ℝ) * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), integral_sq_norm_lp, integral_sq_norm_lp]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (signedCopyLp f))).mp
    (Lp.memLp (signedCopyLp f))
  rw [integral_cube_eq_sum m hi]
  calc
    _ = ∑ _ : Equiv.Perm (Fin k), ∫ X, ‖f X‖ ^ 2 ∂compoundMeasure k m := by
      apply Finset.sum_congr rfl
      intro σ _
      apply integral_congr_ae
      filter_upwards [signedCopyLp_ae f σ] with X hX
      rw [hX, norm_mul, norm_permSign, one_mul]
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private def chamberNormalization (k : ℕ) : ℂ := (Real.sqrt (k.factorial : ℝ) : ℂ)⁻¹

private theorem norm_chamberNormalization (k : ℕ) :
    ‖chamberNormalization k‖ = (Real.sqrt (k.factorial : ℝ))⁻¹ := by
  simp [chamberNormalization, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Signed extension from the ordered chamber, with normalization by the square root of
the number of chambers. -/
def signedExtension (k : ℕ) (m : ℝ) :
    Lp ℂ 2 (compoundMeasure k m) →ₗᵢ[ℂ] Lp ℂ 2 (cubeMeasure k m) where
  toFun f := chamberNormalization k • signedCopyLp f
  map_add' f g := by
    rw [← smul_add]
    congr 1
    apply Lp.ext
    apply ae_cube_iff.mpr
    intro σ
    filter_upwards [signedCopyLp_ae (f + g) σ, signedCopyLp_ae f σ, signedCopyLp_ae g σ,
      ae_cube_iff.mp (Lp.coeFn_add (signedCopyLp f) (signedCopyLp g)) σ,
      Lp.coeFn_add f g] with X hfg hf hg hsum hs
    rw [hfg, hsum, Pi.add_apply, hs, Pi.add_apply, hf, hg, mul_add]
  map_smul' a f := by
    change chamberNormalization k • signedCopyLp (a • f) =
      a • (chamberNormalization k • signedCopyLp f)
    rw [smul_comm a]
    congr 1
    apply Lp.ext
    apply ae_cube_iff.mpr
    intro σ
    filter_upwards [signedCopyLp_ae (a • f) σ, signedCopyLp_ae f σ,
      ae_cube_iff.mp (Lp.coeFn_smul a (signedCopyLp f)) σ, Lp.coeFn_smul a f] with X haf hf hsmul hs
    rw [haf, hsmul, Pi.smul_apply, hs, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖chamberNormalization k • signedCopyLp f‖ = ‖f‖
    rw [norm_smul, norm_chamberNormalization, norm_signedCopyLp, ← mul_assoc,
      inv_mul_cancel₀, one_mul]
    exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k))

/-- On the permuted copy of the ordered chamber, extension inserts the permutation
sign and the inverse square root of the number of chambers. -/
theorem signedExtension_ae {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m))
    (σ : Equiv.Perm (Fin k)) :
    ∀ᵐ X ∂compoundMeasure k m,
      signedExtension k m f (permute σ X) =
        permSign σ * ((Real.sqrt (k.factorial : ℝ) : ℂ)⁻¹ * f X) := by
  filter_upwards [signedCopyLp_ae f σ,
    ae_cube_iff.mp (Lp.coeFn_smul (chamberNormalization k) (signedCopyLp f)) σ] with X hX hsmul
  change (chamberNormalization k • signedCopyLp f) (permute σ X) = _
  rw [hsmul, Pi.smul_apply, hX, smul_eq_mul, mul_left_comm]
  rfl


private theorem permute_mul (τ σ : Equiv.Perm (Fin k)) (X : TupleSpace k) :
    permute τ (permute σ X) = permute (τ * σ) X := by
  ext i
  simp only [permute_apply]
  change X ((σ⁻¹ * τ⁻¹) i) = X ((τ * σ)⁻¹ i)
  rw [mul_inv_rev]

private theorem permSign_mul (τ σ : Equiv.Perm (Fin k)) :
    permSign (τ * σ) = permSign τ * permSign σ := by
  simp [permSign, Equiv.Perm.sign_mul]

/-- The subspace of cube functions that transform by the permutation sign, almost everywhere. -/
def antisymmetricCube (k : ℕ) (m : ℝ) : Submodule ℂ (Lp ℂ 2 (cubeMeasure k m)) where
  carrier := {F | ∀ σ : Equiv.Perm (Fin k), ∀ᵐ X ∂cubeMeasure k m,
    F (permute σ X) = permSign σ * F X}
  zero_mem' σ := by
    have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := cubeMeasure k m)
    have hperm := (permute_cubeMeasure m σ).quasiMeasurePreserving
    filter_upwards [hz, hperm.ae hz] with X hX hσ
    change (0 : Lp ℂ 2 (cubeMeasure k m)) (permute σ X) =
      permSign σ * (0 : Lp ℂ 2 (cubeMeasure k m)) X
    rw [hX, hσ]
    simp
  add_mem' {F G} hF hG σ := by
    have hperm := (permute_cubeMeasure m σ).quasiMeasurePreserving
    filter_upwards [hF σ, hG σ, Lp.coeFn_add F G,
      hperm.ae (Lp.coeFn_add F G)] with X hF hG hX hσ
    change (F + G) (permute σ X) = permSign σ * (F + G) X
    rw [hX, hσ, Pi.add_apply, Pi.add_apply, hF, hG, mul_add]
  smul_mem' c F hF σ := by
    have hperm := (permute_cubeMeasure m σ).quasiMeasurePreserving
    filter_upwards [hF σ, Lp.coeFn_smul c F, hperm.ae (Lp.coeFn_smul c F)] with X hF hX hσ
    change (c • F) (permute σ X) = permSign σ * (c • F) X
    rw [hX, hσ, Pi.smul_apply, Pi.smul_apply, hF, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem signedExtension_mem_antisymmetric {m : ℝ} (f : Lp ℂ 2 (compoundMeasure k m)) :
    signedExtension k m f ∈ antisymmetricCube k m := by
  intro τ
  apply ae_cube_iff.mpr
  intro σ
  filter_upwards [signedExtension_ae f (τ * σ), signedExtension_ae f σ] with X hτσ hσ
  change signedExtension k m f (permute τ (permute σ X)) =
    permSign τ * signedExtension k m f (permute σ X)
  rw [permute_mul, hτσ, hσ, permSign_mul, mul_assoc]

private theorem antisymmetric_lift {m : ℝ} (F : antisymmetricCube k m) :
    ∃ f, signedExtension k m f = F.val := by
  let h := (Lp.memLp F.val).mono_measure (compoundMeasure_le_cubeMeasure m)
  let r := h.toLp _
  let s : ℂ := (Real.sqrt (k.factorial : ℝ) : ℂ)
  have hs : s ≠ 0 := by
    have hpos : 0 < Real.sqrt (k.factorial : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨s • r, Lp.ext (ae_cube_iff.mpr fun σ => ?_)⟩
  have hF := ae_mono (compoundMeasure_le_cubeMeasure m) (F.property σ)
  filter_upwards [signedExtension_ae (s • r) σ, Lp.coeFn_smul s r, h.coeFn_toLp, hF]
    with X hE hr hX hF
  rw [hE, hr, Pi.smul_apply, smul_eq_mul, hX, hF]
  change permSign σ * (s⁻¹ * (s * F.val X)) = _
  rw [← mul_assoc s⁻¹ s, inv_mul_cancel₀ hs, one_mul]

/-- Normalized signed extension is a complex-linear isometric equivalence onto
the antisymmetric cube subspace. -/
def chamberAntisymmetricEquiv (k : ℕ) (m : ℝ) :
    Lp ℂ 2 (compoundMeasure k m) ≃ₗᵢ[ℂ] antisymmetricCube k m :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (signedExtension k m).toLinearMap.codRestrict _
        signedExtension_mem_antisymmetric
      norm_map' := (signedExtension k m).norm_map }
    (fun F => (antisymmetric_lift F).imp fun _ hf => Subtype.ext hf)


private theorem compound_perm_output (N b : ℝ) (U X : TupleSpace k)
    (σ : Equiv.Perm (Fin k)) :
    (continuedCauchyCompound N b (permute σ U) X : ℂ) =
      permSign σ * (continuedCauchyCompound N b U X : ℂ) := by
  classical
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => continuedCauchy N b (U i) (X j)
  have heq : (Matrix.of fun i j => continuedCauchy N b (permute σ U i) (X j)) =
      M.submatrix σ.symm id := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.submatrix_apply, id_eq, permute_apply]
  have hdet := Matrix.det_permute σ⁻¹ M
  rw [Equiv.Perm.sign_inv] at hdet
  unfold continuedCauchyCompound
  rw [heq]
  change ((M.submatrix (⇑(σ⁻¹ : Equiv.Perm (Fin k))) id).det : ℂ) = permSign σ * (M.det : ℂ)
  simpa only [permSign, Complex.ofReal_mul, Complex.ofReal_intCast] using
    congrArg (fun t : ℝ => (t : ℂ)) hdet

private theorem productOp_signedCopyLp {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (compoundMeasure k m)) :
    continuedCauchyProductOp k hN hm hb (signedCopyLp f) =
      signedCopyLp (continuedCauchyCompoundOp k hN hm hb f) := by
  apply Lp.ext
  apply ae_cube_iff.mpr
  intro σ
  have hprod := ae_cube_iff.mp (continuedCauchyProductOp_integral_compound_ae
    hN hm hb (signedCopyLp f) f (signedCopyLp_ae f)) σ
  filter_upwards [hprod, signedCopyLp_ae (continuedCauchyCompoundOp k hN hm hb f) σ,
    continuedCauchyCompoundOp_ae hN hm hb f] with U hprod hcopy hdet
  rw [hprod, hcopy, hdet, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun X => ?_)
  rw [compound_perm_output, mul_assoc]

/-- The chamber unitary intertwines the exact determinant operator with the
product-kernel operator, including at both endpoints of the signed interval. -/
theorem continuedCauchyProductOp_intertwines {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (compoundMeasure k m)) :
    continuedCauchyProductOp k hN hm hb (chamberAntisymmetricEquiv k m f).val =
      (chamberAntisymmetricEquiv k m (continuedCauchyCompoundOp k hN hm hb f)).val := by
  change continuedCauchyProductOp k hN hm hb (chamberNormalization k • signedCopyLp f) =
    chamberNormalization k • signedCopyLp (continuedCauchyCompoundOp k hN hm hb f)
  rw [map_smul, productOp_signedCopyLp]

end
end D5.S3.Analytic.Fourier.CauchyCompound.Exterior
