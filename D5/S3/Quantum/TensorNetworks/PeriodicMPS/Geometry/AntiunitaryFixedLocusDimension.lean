/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AntiunitaryFixedLocusDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AntiunitaryFixedLocusDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: []
   utility: none
   digest: An involution germ has a local bi-Lipschitz fixed-locus chart with a dimension bound. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of fixed points of parametrized involutions

Averaging an involution against its linearization gives local fixed-set coordinates.
For a parameter-preserving family with complex-antilinear vertical derivative, the
dimension of the fixed incidence is the sum of the real parameter dimension and
the complex fiber dimension, locally at a fixed point.
-/

set_option autoImplicit false

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Topology

namespace InvolutionFixedLocus

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real subspace fixed by a continuous real-linear endomorphism. -/
def fixedSpace (D : E →L[ℝ] E) : Submodule ℝ E :=
  LinearMap.ker (D.toLinearMap - LinearMap.id)

@[simp]
theorem mem_fixedSpace {D : E →L[ℝ] E} {x : E} : x ∈ fixedSpace D ↔ D x = x := by
  change D x - x = 0 ↔ _
  exact sub_eq_zero

private theorem derivative_involutive {J : E → E} {x : E} {D : E →L[ℝ] E}
    (hx : J x = x) (hJ : HasStrictFDerivAt J D x) (hinv : ∀ᶠ y in 𝓝 x, J (J y) = y) :
    Function.Involutive D := by
  have hJ' : HasStrictFDerivAt J D (J x) := by rwa [hx]
  have heq : id =ᶠ[𝓝 x] J ∘ J := hinv.mono fun _ hy => hy.symm
  have hDD := ((hJ'.comp x hJ).hasFDerivAt.congr_of_eventuallyEq heq).unique (hasFDerivAt_id x)
  exact fun w => DFunLike.congr_fun hDD w

/-- Linearize a germ of an involution at a fixed point. The chart and its inverse are Lipschitz
on their source and target, respectively. -/
theorem exists_fixed_chart [CompleteSpace E] {J : E → E} {x : E} {D : E →L[ℝ] E}
    (hx : J x = x) (hJ : HasStrictFDerivAt J D x) (hinv : ∀ᶠ y in 𝓝 x, J (J y) = y) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      (∀ y ∈ e.source, J y = y ↔ e y ∈ fixedSpace D) ∧
      ∃ K L : ℝ≥0, LipschitzOnWith K e e.source ∧ LipschitzOnWith L e.symm e.target := by
  have hD := derivative_involutive hx hJ hinv
  have hDD : D.comp D = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hD
  let F (y : E) := (1 / 2 : ℝ) • (y + D (J y))
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have hder := ((hasStrictFDerivAt_id x).add (D.hasStrictFDerivAt.comp x hJ)).const_smul
      (1 / 2 : ℝ)
    rw [hDD, ← two_smul ℝ (ContinuousLinearMap.id ℝ E), smul_smul] at hder
    norm_num at hder
    change HasStrictFDerivAt (fun y => (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • D (J y))
      (ContinuousLinearMap.id ℝ E) x at hder
    have hid : (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by ext; rfl
    simpa only [hid, ← smul_add, F] using hder
  obtain ⟨s, hxs, hs, happrox⟩ := hF.approximates_deriv_on_open_nhds
  let I := ContinuousLinearEquiv.refl ℝ E
  have hc : Subsingleton E ∨ ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ / 2 <
      ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ :=
    I.subsingleton_or_nnnorm_symm_pos.imp id fun h => NNReal.half_lt_self (inv_ne_zero h.ne')
  have hJs : ∀ᶠ y in 𝓝 x, J y ∈ s :=
    hJ.continuousAt (show s ∈ 𝓝 (J x) by rw [hx]; exact hs.mem_nhds hxs)
  have hnear : {y | (y ∈ s ∧ J y ∈ s) ∧ J (J y) = y} ∈ 𝓝 x :=
    ((show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hxs).and hJs).and hinv
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hnear
  have hsmall := happrox.mono_set (fun y hy => (hus hy).1.1)
  let e := hsmall.toOpenPartialHomeomorph F u hc hu
  refine ⟨e, ?_, ?_, ?_⟩
  · exact hxu
  · intro y hy
    rw [mem_fixedSpace]
    have heq : F (J y) = D (F y) := by
      simp only [F, (hus hy).2, map_smul, map_add]
      rw [hD (J y), add_comm (J y)]
    change J y = y ↔ D (F y) = F y
    rw [← heq]
    exact ⟨congrArg F, fun h => happrox.injOn hc (hus hy).1.2 (hus hy).1.1 h⟩
  · have hLip := (hsmall.antilipschitzWith hc).to_rightInvOn' e.mapsTo_symm e.rightInvOn
    exact ⟨_, _, lipschitzOnWith_iff_restrict.mpr hsmall.lipschitzWith,
      lipschitzOnWith_iff_restrict.mpr hLip⟩

private theorem dimH_fixedSpace [FiniteDimensional ℝ E] (D : E →L[ℝ] E) :
    dimH (fixedSpace D : Set E) = (finrank ℝ (fixedSpace D) : ℝ≥0∞) := by
  have h : dimH (Subtype.val '' (univ : Set (fixedSpace D))) =
      dimH (univ : Set (fixedSpace D)) := isometry_subtype_coe.dimH_image _
  rw [image_univ, Real.dimH_univ_eq_finrank] at h
  have hr : range (Subtype.val : fixedSpace D → E) = (fixedSpace D : Set E) :=
    Subtype.range_coe
  rwa [hr] at h

/-- Bound any subset of the fixed locus by a uniform bound on the dimensions of the
fixed subspaces of the derivatives. The involution law is needed only near each point. -/
theorem dimH_le_of_fixed_derivatives [FiniteDimensional ℝ E] {J : E → E}
    {s : Set E} {d : ℕ}
    (h : ∀ x ∈ s, ∃ D : E →L[ℝ] E, J x = x ∧ HasStrictFDerivAt J D x ∧
      (∀ᶠ y in 𝓝 x, J (J y) = y) ∧ finrank ℝ (fixedSpace D) ≤ d) :
    dimH s ≤ (d : ℝ≥0∞) := by
  by_contra! hd
  obtain ⟨x, hx, hlarge⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hd
  obtain ⟨D, hfix, hJ, hinv, hrank⟩ := h x hx
  obtain ⟨e, hxe, hefix, _, _, _, hLip⟩ := exists_fixed_chart hfix hJ hinv
  let t := e.source ∩ s
  have ht : t ∈ 𝓝[s] x := by
    simpa only [t, inter_comm] using inter_mem_nhdsWithin s (e.open_source.mem_nhds hxe)
  have hmaps : e '' t ⊆ e.target := image_subset_iff.mpr fun _ hy => e.map_source hy.1
  have hrew : e.symm '' (e '' t) = t := by
    rw [image_image]
    exact image_congr (fun y hy => e.left_inv hy.1) |>.trans (image_id t)
  have hsub : e '' t ⊆ fixedSpace D := by
    rintro _ ⟨y, ⟨hys, hy⟩, rfl⟩
    obtain ⟨_, hJy, _, _, _⟩ := h y hy
    exact (hefix y hys).mp hJy
  have hle : dimH t ≤ (d : ℝ≥0∞) := calc
    dimH t = dimH (e.symm '' (e '' t)) := congrArg dimH hrew.symm
    _ ≤ dimH (e '' t) := (hLip.mono hmaps).dimH_image_le
    _ ≤ dimH (fixedSpace D : Set E) := dimH_mono hsub
    _ ≤ (d : ℝ≥0∞) := by simpa [dimH_fixedSpace] using hrank
  exact (hlarge t ht).not_ge hle

private theorem finrank_fixed_add_finrank_fixed_neg [FiniteDimensional ℝ E]
    (D : E →L[ℝ] E) (hD : Function.Involutive D) :
    finrank ℝ (fixedSpace D) + finrank ℝ (fixedSpace (-D)) = finrank ℝ E := by
  let T := D.toLinearMap - LinearMap.id
  have hT (v : E) : T v = D v - v := rfl
  have hr : LinearMap.range T = fixedSpace (-D) := by
    ext w
    rw [LinearMap.mem_range, mem_fixedSpace]
    change (∃ v, T v = w) ↔ -(D w) = w
    constructor
    · rintro ⟨v, rfl⟩
      rw [hT, map_sub, hD, neg_sub]
    · intro hw
      have hw' : D w = -w := neg_eq_iff_eq_neg.mp hw
      refine ⟨(-1 / 2 : ℝ) • w, ?_⟩
      rw [hT, map_smul, hw', ← smul_sub, ← neg_add', ← two_smul ℝ w, smul_neg, smul_smul]
      norm_num
  change finrank ℝ (LinearMap.ker T) + finrank ℝ (fixedSpace (-D)) = _
  rw [add_comm, ← hr]
  exact T.finrank_range_add_finrank_ker

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative in the state directions, obtained by setting the parameter increment to zero. -/
def verticalDerivative (D : P × E →L[ℝ] P × E) : E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ P E).comp (D.comp (ContinuousLinearMap.inr ℝ P E))

@[simp]
theorem verticalDerivative_apply (D : P × E →L[ℝ] P × E) (w : E) :
    verticalDerivative D w = (D (0, w)).2 := rfl

variable [FiniteDimensional ℝ P] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- A parameter-preserving real-linear involution whose vertical part anticommutes with
multiplication by `I` has fixed real dimension equal to the parameter dimension plus the complex
fiber dimension. -/
theorem finrank_fixedSpace_family (D : P × E →L[ℝ] P × E)
    (hD : Function.Involutive D) (hbase : ∀ w, (D w).1 = w.1)
    (hanti : ∀ w, verticalDerivative D (Complex.I • w) = -(Complex.I • verticalDerivative D w)) :
    finrank ℝ (fixedSpace D) = finrank ℝ P + finrank ℂ E := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let A := verticalDerivative D
  have hvert (w : E) : D (0, w) = (0, A w) := Prod.ext (hbase (0, w)) rfl
  have hA : Function.Involutive A := by
    intro w
    have hw := hD (0, w)
    rw [hvert, hvert] at hw
    exact congrArg Prod.snd hw
  have him (w : E) : A (Complex.I • w) = -(Complex.I • A w) := hanti w
  have hnegim (w : E) : A ((-Complex.I) • w) = -((-Complex.I) • A w) := by
    simp only [neg_smul, map_neg, him, neg_neg]
  have hparam_zero (p : P) (z : E) (h : -(D (p, z)) = (p, z)) : p = 0 := by
    have hp := congrArg Prod.fst h
    change -((D (p, z)).1) = p at hp
    rw [hbase] at hp
    have ht : p - (-p) = 0 := sub_eq_zero.mpr hp.symm
    simpa [sub_neg_eq_add, ← two_smul ℝ p, smul_eq_zero] using ht
  have hI_left (w : E) : (-Complex.I) • (Complex.I • w) = w := by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hI_right (w : E) : Complex.I • ((-Complex.I) • w) = w := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  let f : fixedSpace A →ₗ[ℝ] fixedSpace (-D) :=
    { toFun := fun w => ⟨(0, Complex.I • (w : E)), by
        have hw : A (w : E) = w := mem_fixedSpace.mp w.property
        apply mem_fixedSpace.mpr
        change -(D (0, Complex.I • (w : E))) = _
        rw [hvert, him, hw]
        simp⟩
      map_add' := by intro u v; apply Subtype.ext; simp [smul_add]
      map_smul' := by intro c w; apply Subtype.ext; simp [smul_comm Complex.I] }
  have hf_inj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have hw := congrArg (fun z : fixedSpace (-D) => (-Complex.I) • (z : P × E).2) huv
    change (-Complex.I) • (Complex.I • (u : E)) = (-Complex.I) • (Complex.I • (v : E)) at hw
    simpa only [hI_left] using hw
  have hf_surj : Function.Surjective f := by
    intro w
    have hw : -(D (w : P × E)) = w := mem_fixedSpace.mp w.property
    rcases w with ⟨⟨p, z⟩, hwmem⟩
    have hp0 := hparam_zero p z hw
    subst p
    have hz : A z = -z := by
      rw [hvert] at hw
      exact neg_eq_iff_eq_neg.mp (congrArg Prod.snd hw)
    refine ⟨⟨(-Complex.I) • z, mem_fixedSpace.mpr ?_⟩, ?_⟩
    · rw [hnegim, hz, smul_neg, neg_neg]
    · apply Subtype.ext
      change (0, Complex.I • ((-Complex.I) • z)) = (0, z)
      rw [hI_right]
  have htotal : finrank ℝ (fixedSpace A) = finrank ℝ (fixedSpace (-D)) :=
    (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq
  have hfiber : finrank ℝ (fixedSpace A) = finrank ℝ (fixedSpace (-A)) := by
    let g : fixedSpace (-A) →ₗ[ℝ] fixedSpace (-D) :=
      { toFun := fun w => ⟨(0, (w : E)), by
          have hw := mem_fixedSpace.mp w.property
          apply mem_fixedSpace.mpr
          change -(D (0, (w : E))) = _
          rw [hvert]
          exact Prod.ext neg_zero hw⟩
        map_add' := by intro u v; apply Subtype.ext; simp
        map_smul' := by intro c w; apply Subtype.ext; simp }
    have hg_inj : Function.Injective g := by
      intro u v huv
      exact Subtype.ext (congrArg (fun w : fixedSpace (-D) => (w : P × E).2) huv)
    have hg_surj : Function.Surjective g := by
      rintro ⟨⟨p, z⟩, hw⟩
      have h := mem_fixedSpace.mp hw
      change -(D (p, z)) = (p, z) at h
      have hp0 := hparam_zero p z h
      subst p
      rw [hvert] at h
      exact ⟨⟨z, mem_fixedSpace.mpr (congrArg Prod.snd h)⟩, rfl⟩
    exact htotal.trans ((LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩).finrank_eq.symm)
  have hdim := finrank_fixed_add_finrank_fixed_neg A hA
  have hreal : finrank ℝ E = 2 * finrank ℂ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  have hd := finrank_fixed_add_finrank_fixed_neg D hD
  rw [Module.finrank_prod, ← htotal, hreal] at hd
  omega

/-- The local hypotheses at a fixed point of a family, in real parameter coordinates and
complex state coordinates. The involution and parameter laws are required as germs. -/
def IsFixedPointOfAntilinearFamily (J : P × E → P × E) (x : P × E) : Prop :=
  ∃ D : P × E →L[ℝ] P × E, J x = x ∧ HasStrictFDerivAt J D x ∧
    (∀ᶠ y in 𝓝 x, J (J y) = y) ∧ (∀ᶠ y in 𝓝 x, (J y).1 = y.1) ∧
    ∀ w, verticalDerivative D (Complex.I • w) = -(Complex.I • verticalDerivative D w)

/-- The fixed incidence of a parameter-preserving involution germ with conjugate-linear vertical
derivative has Hausdorff dimension at most `dimℝ P + dimℂ E`. -/
theorem dimH_fixed_incidence_le {J : P × E → P × E} {s : Set (P × E)}
    (h : ∀ x ∈ s, IsFixedPointOfAntilinearFamily J x) :
    dimH s ≤ ((finrank ℝ P + finrank ℂ E : ℕ) : ℝ≥0∞) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  apply dimH_le_of_fixed_derivatives
  intro x hx
  obtain ⟨D, hfix, hJ, hinv, hparam, hanti⟩ := h x hx
  refine ⟨D, hfix, hJ, hinv,
    le_of_eq (finrank_fixedSpace_family D (derivative_involutive hfix hJ hinv) ?_ hanti)⟩
  let π := ContinuousLinearMap.fst ℝ P E
  have heq : π =ᶠ[𝓝 x] π ∘ J := hparam.mono fun _ hy => hy.symm
  have hπ := ((π.hasStrictFDerivAt.comp x hJ).hasFDerivAt.congr_of_eventuallyEq heq).unique
    π.hasFDerivAt
  exact fun w => DFunLike.congr_fun hπ w

/-- Forgetting the parameter cannot increase the Hausdorff dimension of the fixed incidence. -/
theorem dimH_moving_fixed_le {J : P × E → P × E} {s : Set (P × E)}
    (h : ∀ x ∈ s, IsFixedPointOfAntilinearFamily J x) :
    dimH (Prod.snd '' s) ≤ ((finrank ℝ P + finrank ℂ E : ℕ) : ℝ≥0∞) :=
  ((ContinuousLinearMap.snd ℝ P E).lipschitzWith.dimH_image_le s).trans (dimH_fixed_incidence_le h)

/-- Apply the incidence bound across countably many charts with locally Lipschitz maps to
a common metric target. The maps can first forget the parameter and then embed the state. -/
theorem dimH_le_of_fixed_incidence_cover {ι Y : Type*} [Countable ι] [EMetricSpace Y]
    {t : Set Y} {s : ι → Set (P × E)} {J : ι → P × E → P × E} {g : ι → P × E → Y}
    (hcover : t ⊆ ⋃ i, g i '' s i)
    (hfixed : ∀ i, ∀ x ∈ s i, IsFixedPointOfAntilinearFamily (J i) x)
    (hLip : ∀ i, LocallyLipschitzOn (s i) (g i)) :
    dimH t ≤ ((finrank ℝ P + finrank ℂ E : ℕ) : ℝ≥0∞) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  refine (dimH_mono hcover).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun i =>
    (dimH_image_le_of_locally_lipschitzOn fun _ hx => hLip i hx).trans (dimH_fixed_incidence_le (hfixed i))

end Family

end

end InvolutionFixedLocus
