/- GID: D5/S3/Analytic/Fourier/CauchyCompound/LeadingSpectrum
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/LeadingSpectrum
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Leading scalar eigenvalue products and strict shifted logarithmic chords. -/

import D5.S3.Analytic.Fourier.CauchyCompound.ResidualStep

/-! # Leading eigenvalue products of the continued Cauchy operator -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks

open MeasureTheory Finset ContinuousLinearMap
open CauchyCompoundBounds CauchyCompoundOperator CauchyCompoundSharpness
open CauchyCompound.CoordinateAction CauchyCompound.ProductAction
open scoped ENNReal

noncomputable section

@[reducible] private def Labels : ℕ → Type
  | 0 => Fin 0
  | n + 1 => Option (Labels n)

private instance labelFintype : (n : ℕ) → Fintype (Labels n)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | n + 1 => @instFintypeOption (Labels n) (labelFintype n)

private instance labelDecidableEq : (n : ℕ) → DecidableEq (Labels n)
  | 0 => inferInstanceAs (DecidableEq (Fin 0))
  | n + 1 => @Option.instDecidableEq (Labels n) (labelDecidableEq n)

private theorem labelCard (n : ℕ) : Fintype.card (Labels n) = n := by
  induction n with
  | zero => exact Fintype.card_fin 0
  | succ n ih =>
    change Fintype.card (Option (Labels n)) = n + 1
    rw [Fintype.card_option, ih]

variable {m : ℝ}
local notation "E" => Scalar (intervalMeasure m)

private structure ScalarFamily (T : End E) (ι : Type) [DecidableEq ι] where
  vector : ι → E
  functional : ι → E →L[ℂ] ℂ
  value : ι → ℝ
  biorthogonal : ∀ i j, functional i (vector j) = if i = j then 1 else 0
  rightEigen : ∀ i, T (vector i) = (value i : ℂ) • vector i
  leftEigen : ∀ i x, functional i (T x) = (value i : ℂ) * functional i x

private def ScalarFamily.split {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : End E} (F : ScalarFamily T ι) : ScalarSplit ι (intervalMeasure m) :=
  ScalarSplit.ofBiorthogonal F.vector F.functional F.biorthogonal

private def ScalarFamily.residual {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : End E} (F : ScalarFamily T ι) : End (F.split.projection none).range :=
  restrictRange (ScalarSplit.ofBiorthogonal_commute F.vector F.functional F.biorthogonal
    T (fun i => (F.value i : ℂ)) F.rightEigen F.leftEigen none)

private def ScalarFamily.radius {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : End E} (F : ScalarFamily T ι) : ℝ :=
  (spectralRadius ℂ F.residual).toReal

private def ScalarFamily.empty (T : End E) : ScalarFamily T (Labels 0) where
  vector i := Fin.elim0 i
  functional i := Fin.elim0 i
  value i := Fin.elim0 i
  biorthogonal i := Fin.elim0 i
  rightEigen i := Fin.elim0 i
  leftEigen i := Fin.elim0 i

variable {N b : ℝ} (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Set.Icc (-N) N)

local notation "T" => continuedCauchyScalarOp hN hm hb

private def ScalarFamily.extend {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ScalarFamily T ι) (hgap : ∀ i, F.radius < F.value i) :
    {G : ScalarFamily T (Option ι) //
      (∀ i, G.value (some i) = F.value i) ∧ G.value none = F.radius ∧
        ∀ i, G.radius < G.value i} :=
  Classical.indefiniteDescription _ (by
    obtain ⟨_, u, φ, hBio, hRight, hLeft, hNext⟩ :=
      continuedCauchyScalarOp_extendBiorthogonal hN hm hb F.vector F.functional F.biorthogonal
        F.value F.rightEigen F.leftEigen hgap
    let G : ScalarFamily T (Option ι) :=
      ⟨fun i => i.elim u F.vector, fun i => i.elim φ F.functional,
        fun i => i.elim F.radius F.value, hBio, hRight, hLeft⟩
    refine ⟨G, fun _ => rfl, rfl, ?_⟩
    intro i
    cases i with
    | none => exact hNext
    | some i => exact hNext.trans (hgap i))

private def leadingFamily : (n : ℕ) → {F : ScalarFamily T (Labels n) //
    ∀ i, F.radius < F.value i}
  | 0 => ⟨ScalarFamily.empty T, fun i => Fin.elim0 i⟩
  | n + 1 =>
    let F := leadingFamily n
    let G := F.val.extend hN hm hb F.property
    ⟨G.val, G.property.2.2⟩

local notation "family(" n ")" => (Subtype.val (leadingFamily hN hm hb n))
local notation "ρ(" n ")" => (ScalarFamily.radius (family(n)))

private theorem leadingFamily_value_some (n : ℕ) (i : Labels n) :
    family((n + 1)).value (some i) = family(n).value i :=
  (family(n).extend hN hm hb (leadingFamily hN hm hb n).property).property.1 i

private theorem leadingFamily_value_none (n : ℕ) : family((n + 1)).value none = ρ(n) :=
  (family(n).extend hN hm hb (leadingFamily hN hm hb n).property).property.2.1

private theorem leadingFamily_value_mem (n : ℕ) (i : Labels n) :
    ∃ j < n, family(n).value i = ρ(j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change Option (Labels n) at i
    cases i with
    | none => exact ⟨n, Nat.lt_succ_self _, leadingFamily_value_none hN hm hb n⟩
    | some i =>
      obtain ⟨j, hj, hval⟩ := ih i
      exact ⟨j, hj.trans (Nat.lt_succ_self _),
        (leadingFamily_value_some hN hm hb n i).trans hval⟩

private theorem leadingFamily_prod (n : ℕ) :
    (∏ i, family(n).value i) = ∏ j ∈ range n, ρ(j) := by
  induction n with
  | zero =>
    let : IsEmpty (Labels 0) := inferInstanceAs (IsEmpty (Fin 0))
    simp
  | succ n ih =>
    change (∏ i : Option (Labels n), family((n + 1)).value i) = _
    rw [Fintype.prod_option, leadingFamily_value_none, Finset.prod_range_succ, ← ih, mul_comm]
    exact congrArg ((· * ρ(n)) : ℝ → ℝ) (Finset.prod_congr rfl fun i _ =>
      leadingFamily_value_some hN hm hb n i)

private theorem leadingFamily_pos (n : ℕ) : 0 < ρ(n) :=
  continuedCauchyScalarOp_residualRadius_pos hN hm hb family(n).vector family(n).functional
    family(n).biorthogonal (fun i => (family(n).value i : ℂ)) family(n).rightEigen family(n).leftEigen

private theorem leadingFamily_eigenvalue (n : ℕ) :
    Module.End.HasEigenvalue (T).toLinearMap (ρ(n) : ℂ) := by
  let G := family(n + 1)
  rw [← leadingFamily_value_none hN hm hb n]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := G.vector none)
  refine ⟨Module.End.mem_eigenspace_iff.mpr (G.rightEigen none), ?_⟩
  intro hz
  have h := G.biorthogonal none none
  simp [hz] at h

private theorem leadingFamily_bound (n : ℕ) {z : ℂ} (hz : z ∈ spectrum ℂ T)
    (hnew : ∀ j < n, z ≠ (ρ(j) : ℂ)) : ‖z‖ ≤ ρ(n) := by
  by_cases hz₀ : z = 0
  · simpa [hz₀] using (leadingFamily_pos hN hm hb n).le
  let G := family(n)
  have hcompact : IsCompactOperator T :=
    HilbertSchmidt.isCompactOperator_of_isHilbertSchmidt
      (NullConeGravity.integralKernelOp_hilbertSchmidt _ _ _)
  obtain ⟨x, hx⟩ := ((hcompact.hasEigenvalue_iff_mem_spectrum hz₀).mpr hz).exists_hasEigenvector
  have he : T x = z • x := hx.apply_eq_smul
  have hℓzero (i : Labels n) : G.functional i x = 0 := by
    obtain ⟨j, hj, hval⟩ := leadingFamily_value_mem hN hm hb n i
    have hdiff : (G.value i : ℂ) ≠ z := by
      rw [show G.value i = ρ(j) from hval]
      exact (hnew j hj).symm
    have h := G.leftEigen i x
    rw [he, map_smul, smul_eq_mul] at h
    exact (mul_left_cancel₀ (sub_ne_zero.mpr hdiff) (by rw [sub_mul, ← h, sub_self, mul_zero]))
  let y : (G.split.projection none).range :=
    ⟨x, (ScalarSplit.mem_residual_iff G.vector G.functional G.biorthogonal x).mpr hℓzero⟩
  have hy : G.residual y = z • y := Subtype.ext he
  have hy₀ : y ≠ 0 := fun h => hx.2 (congrArg Subtype.val h)
  let : CompleteSpace (G.split.projection none).range :=
    (show IsIdempotentElem (G.split.projection none) by
      simpa [IsIdempotentElem] using G.split.mul_projection none none).isClosed_range.completeSpace_coe
  have hmem : z ∈ spectrum ℂ G.residual := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector G.residual.toLinearMap z y from
        ⟨Module.End.mem_eigenspace_iff.mpr hy, hy₀⟩)).mem_spectrum
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ G.residual := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hmem le_rfl
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm G.residual)) hle

private theorem leadingFamily_radius_succ (n : ℕ) :
    (spectralRadius ℂ (continuedCauchyCompoundOp (n + 1) hN hm hb)).toReal =
      ∏ j ∈ range (n + 1), ρ(j) := by
  let G := family(n)
  have h := (continuedCauchyCompoundOp_perron_fullLabel hN hm hb G.vector G.functional
    G.biorthogonal G.value G.rightEigen G.leftEigen (leadingFamily hN hm hb n).property).1
  rw [labelCard n] at h
  change _ = (∏ i, family(n).value i) * ρ(n) at h
  rw [h, leadingFamily_prod, Finset.prod_range_succ]

private theorem compoundRadius_zero :
    (spectralRadius ℂ (continuedCauchyCompoundOp 0 hN hm hb)).toReal = 1 := by
  let x₀ : Fin 0 → ℝ := Fin.elim0
  have hμ : compoundMeasure 0 m = Measure.dirac x₀ := by
    have hchamber : CauchyCompoundMoment.orderedChamber (k := 0) m = Set.univ := by
      ext x
      simp [CauchyCompoundMoment.orderedChamber, StrictMono]
    rw [compoundMeasure, hchamber, Measure.restrict_univ, Measure.volume_pi_eq_dirac x₀]
  have hA : continuedCauchyCompoundOp 0 hN hm hb = 1 := by
    ext1 f
    apply Lp.ext
    filter_upwards [continuedCauchyCompoundOp_ae hN hm hb f] with U hU
    rw [hU]
    change (∫ X, _ ∂compoundMeasure 0 m) = f U
    simp only [CauchyCompoundMoment.continuedCauchyCompound, Matrix.det_isEmpty,
      Complex.ofReal_one, one_mul, hμ, integral_dirac]
    exact congrArg f (Subsingleton.elim _ _)
  let : IsFiniteMeasure (compoundMeasure 0 m) := by rw [hμ]; infer_instance
  have hf : MemLp (fun _ : Fin 0 → ℝ => (1 : ℂ)) 2 (compoundMeasure 0 m) := memLp_const 1
  let f := hf.toLp _
  let : Nontrivial (Lp ℂ 2 (compoundMeasure 0 m)) := nontrivial_of_ne f (0 : Lp ℂ 2 _)
    (fun he => by
      have h := hf.coeFn_toLp.symm.trans (show (f : (Fin 0 → ℝ) → ℂ) =ᵐ[_] 0 by
        rw [he]
        exact Lp.coeFn_zero _ _ _)
      rw [hμ] at h
      have h1 : (1 : ℂ) = 0 :=
        (ae_dirac_iff (p := fun _ : Fin 0 → ℝ => (1 : ℂ) = 0)
          (by simp)).mp h
      exact one_ne_zero h1)
  rw [hA, spectrum.spectralRadius_one, ENNReal.toReal_one]

/-- On the closed signed interval the actual scalar Cauchy operator has a strictly
decreasing sequence of positive eigenvalues. Each selected value bounds the moduli
of all spectral points still unselected. The actual compound radius is the product
of the first `k` values, and the curvature shift gives strict log chords for every
positive order. -/
theorem continuedCauchyCompoundOp_leadingEigenvalueProducts :
    ∃ eigenvalues : ℝ → ℕ → ℝ,
      (∀ b (hb : b ∈ Set.Icc (-N) N),
        StrictAnti (eigenvalues b) ∧
        (∀ n, 0 < eigenvalues b n ∧
          Module.End.HasEigenvalue (continuedCauchyScalarOp hN hm hb).toLinearMap (eigenvalues b n : ℂ)) ∧
        (∀ n z, z ∈ spectrum ℂ (continuedCauchyScalarOp hN hm hb) →
          (∀ j < n, z ≠ (eigenvalues b j : ℂ)) → ‖z‖ ≤ eigenvalues b n) ∧
        (∀ k, (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb)).toReal =
          ∏ j ∈ range k, eigenvalues b j)) ∧
      (∀ k, 0 < k → StrictConvexOn ℝ (Set.Icc (-N) N) (fun b =>
        Real.log (∏ j ∈ range k, eigenvalues b j) - curvatureFloor k N m / 2 * b ^ 2)) := by
  classical
  let eigenvalues (b : ℝ) (n : ℕ) :=
    if h : b ∈ Set.Icc (-N) N then (leadingFamily hN hm h n).val.radius else 0
  have hvalue (b : ℝ) (hb : b ∈ Set.Icc (-N) N) (n : ℕ) :
      eigenvalues b n = (leadingFamily hN hm hb n).val.radius := dif_pos hb
  have hprod (b : ℝ) (hb : b ∈ Set.Icc (-N) N) (k : ℕ) :
      (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb)).toReal =
        ∏ j ∈ range k, eigenvalues b j := by
    cases k with
    | zero => simpa using compoundRadius_zero hN hm hb
    | succ n => simpa only [hvalue b hb] using leadingFamily_radius_succ hN hm hb n
  refine ⟨eigenvalues, ?_, ?_⟩
  · intro b hb
    refine ⟨strictAnti_nat_of_succ_lt ?_,
      fun n => ?_, fun n z hz hnew => ?_, hprod b hb⟩
    · intro n
      rw [hvalue b hb, hvalue b hb, ← leadingFamily_value_none hN hm hb n]
      exact (leadingFamily hN hm hb (n + 1)).property none
    · rw [hvalue b hb]
      exact ⟨leadingFamily_pos hN hm hb n, leadingFamily_eigenvalue hN hm hb n⟩
    · simp only [hvalue b hb] at hnew ⊢
      exact leadingFamily_bound hN hm hb n hz hnew
  · intro k hk
    apply (continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius hk hN hm).congr
    intro b hb
    simp only [adjustedCompoundLogRadius, dif_pos hb, hprod b hb k]


end

end D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
