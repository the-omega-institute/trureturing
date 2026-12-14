/- GID: D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/ResidualStep
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: The next scalar eigenline and residual gap from the continued Cauchy compound. -/

import D5.S3.Analytic.Fourier.CauchyCompound.BlockRadius
import D5.S3.Analytic.Fourier.CauchyCompound.PerronSimplicity

/-! # A scalar induction step from the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks

open MeasureTheory Finset ContinuousLinearMap
open CauchyCompoundBounds CauchyCompoundOperator
open CauchyCompound.CoordinateAction CauchyCompound.Exterior
open CauchyCompound.ProductAction CauchyCompound.PerronSimplicity
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem mem_spectrum_of_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {L : End E} {z : ℂ} {x : E} (hx : x ≠ 0) (he : L x = z • x) :
    z ∈ spectrum ℂ L := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector L.toLinearMap z x from
      ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩)).mem_spectrum

private theorem norm_le_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {L : End E} {z : ℂ} (hz : z ∈ spectrum ℂ L) :
    ‖z‖ ≤ (spectralRadius ℂ L).toReal := by
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ L := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm L)) hle

private theorem compact_attains_positive_radius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {L : End E} (hL : IsCompactOperator L)
    (hr : 0 < (spectralRadius ℂ L).toReal) :
    ∃ z : ℂ, ∃ x : E, x ≠ 0 ∧ ‖z‖ = (spectralRadius ℂ L).toReal ∧ L x = z • x := by
  rcases subsingleton_or_nontrivial E with hs | hn
  · have hzero : L = 0 := Subsingleton.elim _ _
    simp [hzero] at hr
  obtain ⟨z, hz, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius L
  have hzrad : ‖z‖ = (spectralRadius ℂ L).toReal := by
    simpa using congrArg ENNReal.toReal hnorm
  have hz₀ : z ≠ 0 := fun h => hr.ne' (by simpa [h] using hzrad.symm)
  obtain ⟨x, hx⟩ := ((hL.hasEigenvalue_iff_mem_spectrum hz₀).mpr hz).exists_hasEigenvector
  exact ⟨z, x, hx.2, hzrad, hx.apply_eq_smul⟩

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {N m b : ℝ} (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Set.Icc (-N) N)
variable (v : κ → Scalar (intervalMeasure m)) (ℓ : κ → Scalar (intervalMeasure m) →L[ℂ] ℂ)
  (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0)
  (d : κ → ℝ)
  (hv : ∀ i, continuedCauchyScalarOp hN hm hb (v i) = (d i : ℂ) • v i)
  (hℓ : ∀ i x, ℓ i (continuedCauchyScalarOp hN hm hb x) = (d i : ℂ) * ℓ i x)

local notation "dc" => (fun i : κ => (d i : ℂ))
local notation "E" => Scalar (intervalMeasure m)
local notation "P" => ScalarSplit.ofBiorthogonal v ℓ h
local notation "Q" => (ScalarSplit.projection P none)
local notation "T" => continuedCauchyScalarOp hN hm hb
local notation "hP" => ScalarSplit.ofBiorthogonal_commute v ℓ h T dc hv hℓ
local notation "R" => restrictRange (hP none)
local notation "ρ" => (ENNReal.toReal (spectralRadius ℂ R))
local notation "degree" => (Fintype.card κ + 1)
local notation "A" => continuedCauchyCompoundOp degree hN hm hb
local notation "r" => (ENNReal.toReal (spectralRadius ℂ A))
local notation "B" => chamberBlock (k := degree) P (univ, 1)
local notation "H" => Lp ℂ 2 (compoundMeasure degree m)
local notation "D" => (∏ i, d i)

private theorem fullLabel_intertwines :
    ∃ e : (Q).range ≃L[ℂ] (B).range,
      ∀ x : (Q).range, A (e x).val = (D : ℂ) • (e (R x)).val := by
  obtain ⟨e, S, hS, he⟩ := continuedCauchyCompoundOp_fullLabelBlock hN hm hb v ℓ h dc hv hℓ
  have hSR : S = R := by
    ext1 x
    exact Subtype.ext (hS x)
  subst S
  exact ⟨e, fun x => by simpa only [Complex.ofReal_prod] using he x⟩

set_option maxHeartbeats 1600000 in
-- The projected eigenvectors and resolvents use a separate range subtype for each signature.
/-- The compound radius equals the full-label radius. All right and left Perron data
are supported by the full-label projection. -/
theorem continuedCauchyCompoundOp_perron_fullLabel (hgap : ∀ i, ρ < d i) :
    r = D * ρ ∧
    (∀ f : H, A f = (r : ℂ) • f → B f = f) ∧
    (∀ φ : H →L[ℂ] ℂ, (∀ f, φ (A f) = (r : ℂ) * φ f) → ∀ f, φ (B f) = φ f) := by
  classical
  let blocks := continuedCauchyCompoundOp_blocks (k := degree) hN hm hb P hP
  let L (s : Finset κ × ℕ) := restrictRange (blocks.2.2.1 s)
  have hQ : IsIdempotentElem Q := by
    simpa [IsIdempotentElem] using (P).mul_projection none none
  let : CompleteSpace (Q).range := hQ.isClosed_range.completeSpace_coe
  have hρ := continuedCauchyScalarOp_residualRadius_pos hN hm hb v ℓ h dc hv hℓ
  have hRc := continuedCauchyScalarOp_residual_isCompact hN hm hb v ℓ h dc hv hℓ
  have hd (i : κ) : 0 < d i := hρ.trans (hgap i)
  have hD : 0 < D := Finset.prod_pos fun i _ => hd i
  have hnorm (i : κ) : ‖dc i‖ = d i := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hd i).le]
  obtain ⟨e, he⟩ := fullLabel_intertwines hN hm hb v ℓ h d hv hℓ
  obtain ⟨z, x, hx, hz, hRx⟩ := compact_attains_positive_radius hRc hρ
  have he₀ : (e x).val ≠ 0 := fun hez => hx (e.injective (Subtype.ext (by simpa using hez)))
  have heig : A (e x).val = ((D : ℂ) * z) • (e x).val := by
    rw [he, hRx, map_smul, Submodule.coe_smul, smul_smul]
  have hlower : D * ρ ≤ r := by
    have hbound := norm_le_radius (mem_spectrum_of_eigen he₀ heig)
    rwa [norm_mul, norm_prod, hz, show (∏ i, ‖dc i‖) = D from by simp only [hnorm]] at hbound
  have hfull : (spectralRadius ℂ (L (univ, 1))).toReal = D * ρ := by
    simpa only [hnorm] using continuedCauchyCompoundOp_fullLabelRadius hN hm hb v ℓ h dc hv hℓ
  have hproper (s : Finset κ × ℕ) (hsize : s.1.card + s.2 = degree)
      (hs : s ≠ (univ, 1)) : (spectralRadius ℂ (L s)).toReal < r := by
    have hcard : s.1.card ≤ Fintype.card κ := Finset.card_le_univ _
    have hcount : degree - s.1.card = s.2 := by omega
    have hS : s.1 ≠ univ := by
      intro heq
      have hc : s.1.card = Fintype.card κ := by rw [heq, card_univ]
      exact hs (Prod.ext heq (by omega))
    have hlt := continuedCauchyCompoundOp_properBlockRadius_lt hN hm hb v ℓ h dc hv hℓ
      s.1 hS (fun i => (hnorm i).symm ▸ hgap i)
    change (spectralRadius ℂ (L (s.1, degree - s.1.card))).toReal < _ at hlt
    rw [hcount, Prod.eta] at hlt
    exact hlt.trans_le (hfull.trans_le hlower)
  have hbad (s : Finset κ × ℕ) (hsize : s.1.card + s.2 ≠ degree) (f : H) :
      chamberBlock P s f = 0 := by
    let C := chamberAntisymmetricEquiv degree m
    apply C.injective
    apply Subtype.ext
    rw [chamberBlock_apply, map_zero, Submodule.coe_zero]
    apply blockProjection_eq_zero_of_size P s hsize
    rw [antisymmetric_eq_antisymmetricCube]
    exact (C f).property
  have hsum (f : H) : (∑ s ∈ signatures degree κ, chamberBlock P s f) = f := by
    have hf := congrArg (fun J : End H => J f) blocks.1
    simpa only [_root_.sum_apply, one_apply_eq_self] using hf
  have hrpos := mul_pos hD hρ |>.trans_le hlower
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  have hmem : (univ, 1) ∈ signatures degree κ := by
    let a : Fin degree ≃ Option κ := Fintype.equivOfCardEq (by simp)
    refine mem_image.mpr ⟨a, mem_univ _, Prod.ext ?_ ?_⟩
    · ext l
      simp [signature, a.surjective (some l)]
    · change ((univ : Finset (Fin degree)).filter (fun i => a i = none)).card = 1
      rw [Finset.card_eq_one]
      refine ⟨a.symm none, ?_⟩
      ext i
      simp [a.eq_symm_apply]
  have hright (f : H) (hf : A f = (r : ℂ) • f) : B f = f := by
    have hzero (s : Finset κ × ℕ) (hs : s ≠ (univ, 1)) : chamberBlock P s f = 0 := by
      by_cases hsize : s.1.card + s.2 = degree
      · let : CompleteSpace (chamberBlock (k := degree) P s).range :=
          (blocks.2.2.2 s).completeSpace_coe
        by_contra hne
        let y := (chamberBlock (k := degree) P s).rangeRestrict f
        have hcomm := congrArg (fun J : End H => J f) (blocks.2.2.1 s).eq
        have hy : L s y = (r : ℂ) • y := by
          apply Subtype.ext
          change A (chamberBlock P s f) = (r : ℂ) • chamberBlock P s f
          change A (chamberBlock P s f) = chamberBlock P s (A f) at hcomm
          rw [hcomm, hf, map_smul]
        have hbound := norm_le_radius (mem_spectrum_of_eigen
          (fun hy₀ => hne (congrArg Subtype.val hy₀)) hy)
        rw [hrnorm] at hbound
        exact (hproper s hsize hs).not_ge hbound
      · exact hbad s hsize f
    calc
      B f = ∑ s ∈ signatures degree κ, chamberBlock P s f :=
        (Finset.sum_eq_single_of_mem _ hmem fun s _ hs => hzero s hs).symm
      _ = f := hsum f
  refine ⟨le_antisymm ?_ hlower, hright, ?_⟩
  · let : CompleteSpace (B).range := (blocks.2.2.2 (univ, 1)).completeSpace_coe
    obtain ⟨_, u, _, hu, _, huA, _, _, _⟩ :=
      continuedCauchyCompoundOp_positivePerronPair (k := degree) (by omega) hN hm hb
    have hu₀ : u ≠ 0 := fun hz => by simp [hz] at hu
    let y : (B).range := ⟨u, u, hright u huA⟩
    have hy : L (univ, 1) y = (r : ℂ) • y := Subtype.ext huA
    have hbound := norm_le_radius (mem_spectrum_of_eigen
      (fun hz => hu₀ (congrArg Subtype.val hz)) hy)
    rwa [hrnorm, hfull] at hbound
  · intro φ hφ f
    have hzero (s : Finset κ × ℕ) (hs : s ≠ (univ, 1)) : φ (chamberBlock P s f) = 0 := by
      by_cases hsize : s.1.card + s.2 = degree
      · let : CompleteSpace (chamberBlock (k := degree) P s).range :=
          (blocks.2.2.2 s).completeSpace_coe
        have hn : (r : ℂ) ∉ spectrum ℂ (L s) := by
          intro hzmem
          have hbound := norm_le_radius hzmem
          rw [hrnorm] at hbound
          exact (hproper s hsize hs).not_ge hbound
        obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hn
        let y := (chamberBlock (k := degree) P s).rangeRestrict f
        let w := (↑U⁻¹ : End _) y
        have hsol : (algebraMap ℂ _ (r : ℂ) - L s) w = y := by
          rw [← hU]
          change ((↑U : End _) * ↑U⁻¹) y = y
          rw [U.mul_inv, one_apply_eq_self]
        have hy := congrArg (fun z : (chamberBlock (k := degree) P s).range => φ z.val) hsol
        change φ ((r : ℂ) • w.val - A w.val) = φ (chamberBlock P s f) at hy
        rwa [map_sub, map_smul, smul_eq_mul, hφ, sub_self, eq_comm] at hy
      · rw [hbad s hsize, map_zero]
    have hf := congrArg φ (hsum f)
    rw [map_sum] at hf
    rwa [Finset.sum_eq_single_of_mem _ hmem fun s _ hs => hzero s hs] at hf

set_option maxHeartbeats 4600000 in
-- Comparing the two residual restrictions requires elaboration through nested range and kernel subtypes.
/-- Adjoining the positive residual radius as a new eigenvalue gives a biorthogonal
family on the actual scalar operator whose complementary restriction has a strict gap.
The new label is `none` and every old label becomes `some i`. -/
theorem continuedCauchyScalarOp_extendBiorthogonal (hgap : ∀ i, ρ < d i) :
    0 < ρ ∧ ∃ (u : E) (φ : E →L[ℂ] ℂ),
      let v' : Option κ → E := fun i => i.elim u v
      let ℓ' : Option κ → E →L[ℂ] ℂ := fun i => i.elim φ ℓ
      let d' : Option κ → ℝ := fun i => i.elim ρ d
      ∃ (h' : ∀ i j, ℓ' i (v' j) = if i = j then 1 else 0)
        (hv' : ∀ i, T (v' i) = (d' i : ℂ) • v' i)
        (hℓ' : ∀ i x, ℓ' i (T x) = (d' i : ℂ) * ℓ' i x),
        let S := restrictRange (ScalarSplit.ofBiorthogonal_commute v' ℓ' h' T
          (fun i => (d' i : ℂ)) hv' hℓ' none)
        (spectralRadius ℂ S).toReal < ρ := by
  classical
  have hQ : IsIdempotentElem Q := by
    simpa [IsIdempotentElem] using (P).mul_projection none none
  let : CompleteSpace (Q).range := hQ.isClosed_range.completeSpace_coe
  have hρ := continuedCauchyScalarOp_residualRadius_pos hN hm hb v ℓ h dc hv hℓ
  have hRc := continuedCauchyScalarOp_residual_isCompact hN hm hb v ℓ h dc hv hℓ
  have hd (i : κ) : 0 < d i := hρ.trans (hgap i)
  have hD : (D : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun i _ => Complex.ofReal_ne_zero.mpr (hd i).ne'
  obtain ⟨hrad, hright, _⟩ := continuedCauchyCompoundOp_perron_fullLabel hN hm hb v ℓ h d hv hℓ hgap
  have hscale : (r : ℂ) = (D : ℂ) * (ρ : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_prod] using congrArg Complex.ofReal hrad
  obtain ⟨e, he⟩ := fullLabel_intertwines hN hm hb v ℓ h d hv hℓ
  obtain ⟨_, hper, f, g, hf, hg, _, _, hgf, hker⟩ :=
    continuedCauchyCompoundOp_perronSimple (k := degree) (by omega) hN hm hb
  have hfix := hright f hf
  let p : (B).range := ⟨f, f, hfix⟩
  let x : (Q).range := e.symm p
  have hex : (e x).val = f := congrArg Subtype.val (e.apply_symm_apply p)
  have hRx : R x = (ρ : ℂ) • x := by
    apply e.injective
    apply Subtype.ext
    apply smul_right_injective H hD
    change (D : ℂ) • (e (R x)).val = (D : ℂ) • (e ((ρ : ℂ) • x)).val
    rw [map_smul, Submodule.coe_smul, smul_smul, ← hscale, ← he, hex, hf]
  let η : H →L[ℂ] ℂ := (⟪g, f⟫_ℂ)⁻¹ • innerSL ℂ g
  have hη (y : H) : η (A y) = (r : ℂ) * η y := by
    have hinner : ⟪g, A y⟫_ℂ = (r : ℂ) * ⟪g, y⟫_ℂ := by
      rw [← adjoint_inner_left, hg, inner_smul_left, Complex.conj_ofReal]
    change (⟪g, f⟫_ℂ)⁻¹ * ⟪g, A y⟫_ℂ = (r : ℂ) * ((⟪g, f⟫_ℂ)⁻¹ * ⟪g, y⟫_ℂ)
    rw [hinner, mul_left_comm]
  let ψ := η.comp ((B).range.subtypeL.comp e.toContinuousLinearMap)
  have hψ (y : (Q).range) : ψ (R y) = (ρ : ℂ) * ψ y := by
    apply mul_left_cancel₀ hD
    change (D : ℂ) * η (e (R y)).val = (D : ℂ) * ((ρ : ℂ) * η (e y).val)
    rw [← smul_eq_mul, ← map_smul, ← he, hη, hscale, mul_assoc]
  have hψx : ψ x = 1 := by
    change η (e x).val = 1
    rw [hex]
    exact inv_mul_cancel₀ hgf
  have hRper (z : ℂ) (hz : z ∈ spectrum ℂ R) (hnorm : ‖z‖ = ρ) : z = (ρ : ℂ) := by
    have hz₀ : z ≠ 0 := fun heq => hρ.ne' (by simpa [heq] using hnorm.symm)
    obtain ⟨y, hy⟩ := ((hRc.hasEigenvalue_iff_mem_spectrum hz₀).mpr hz).exists_hasEigenvector
    have hne : (e y).val ≠ 0 := fun hy₀ =>
      hy.2 (e.injective (Subtype.ext (by simpa using hy₀)))
    have heig : A (e y).val = ((D : ℂ) * z) • (e y).val := by
      have hyR : R y = z • y := hy.apply_eq_smul
      rw [he, hyR, map_smul, Submodule.coe_smul, smul_smul]
    have hnorm' : ‖(D : ℂ) * z‖ = r := by
      have hnormD : ‖(D : ℂ)‖ = D := by
        rw [norm_prod]
        exact Finset.prod_congr rfl fun i _ => by simpa using (hd i).le
      rw [norm_mul, hnormD, hnorm, hrad]
    exact mul_left_cancel₀ hD ((hper _).mp ⟨mem_spectrum_of_eigen hne heig, hnorm'⟩ |>.trans hscale)
  have hline (y : (Q).range) (hy : R y = (ρ : ℂ) • y) : ∃ c : ℂ, y = c • x := by
    have hAy : A (e y).val = (r : ℂ) • (e y).val := by
      rw [he, hy, map_smul, Submodule.coe_smul, smul_smul, ← hscale]
    obtain ⟨c, hc⟩ := (hker 0 (e y).val).mp (by
      rw [Nat.zero_add, pow_one]
      exact sub_eq_zero.mpr hAy)
    refine ⟨c, e.injective (Subtype.ext ?_)⟩
    rw [map_smul, Submodule.coe_smul, hex]
    exact hc
  obtain ⟨hF, _, _, hstrict, _⟩ :=
    compact_split_of_simple_peripheral hRc hρ hψx hRx hψ hRper hline
  let φ : E →L[ℂ] ℂ := ψ.comp (Q).rangeRestrict
  have hQfix (y : (Q).range) : (Q).rangeRestrict y.val = y := by
    apply Subtype.ext
    obtain ⟨z, hz⟩ := y.property
    change Q y.val = y.val
    rw [← hz]
    exact congrArg (fun M : End E => M z) hQ.eq
  have hφv (i : κ) : φ (v i) = 0 := by
    have hQv : Q (v i) = 0 := by
      change ((1 : End E) - ∑ j, (ℓ j).smulRight (v j)) (v i) = 0
      simp [h]
    change ψ ((Q).rangeRestrict (v i)) = 0
    rw [show (Q).rangeRestrict (v i) = 0 from Subtype.ext hQv, map_zero]
  have hφ (y : E) : φ (T y) = (ρ : ℂ) * φ y := by
    have hc : (Q).rangeRestrict (T y) = R ((Q).rangeRestrict y) :=
      Subtype.ext (congrArg (fun M : End E => M y) (hP none).eq.symm)
    change ψ ((Q).rangeRestrict (T y)) = _
    rw [hc, hψ]
    rfl
  let v' : Option κ → E := fun i => i.elim x.val v
  let ℓ' : Option κ → E →L[ℂ] ℂ := fun i => i.elim φ ℓ
  let d' : Option κ → ℝ := fun i => i.elim ρ d
  have h' (i j : Option κ) : ℓ' i (v' j) = if i = j then 1 else 0 := by
    have hℓx := (ScalarSplit.mem_residual_iff v ℓ h x.val).mp x.property
    have hφx : φ x.val = 1 := by
      change ψ ((Q).rangeRestrict x.val) = 1
      rw [hQfix, hψx]
    cases i <;> cases j <;> simp [v', ℓ', h, hφx, hφv, hℓx]
  have hv' (i : Option κ) : T (v' i) = (d' i : ℂ) • v' i := by
    cases i with
    | none => exact congrArg Subtype.val hRx
    | some i => exact hv i
  have hℓ' (i : Option κ) (y : E) : ℓ' i (T y) = (d' i : ℂ) * ℓ' i y := by
    cases i with
    | none => exact hφ y
    | some i => exact hℓ i y
  refine ⟨hρ, x.val, φ, h', hv', hℓ', ?_⟩
  let W := ((ScalarSplit.ofBiorthogonal v' ℓ' h').projection none).range
  let S : End W := restrictRange (ScalarSplit.ofBiorthogonal_commute v' ℓ' h' T
    (fun i => (d' i : ℂ)) hv' hℓ' none)
  let K := (R).restrict hF
  have hW (y : E) : y ∈ W ↔ y ∈ (Q).range ∧ φ y = 0 := by
    rw [ScalarSplit.mem_residual_iff, ScalarSplit.mem_residual_iff]
    constructor
    · exact fun hy => ⟨fun i => hy (some i), hy none⟩
    · rintro ⟨hy, hyφ⟩ (i | i)
      · exact hyφ
      · exact hy i
  let J (y : W) : (Q).range := ⟨y.val, (hW y.val).mp y.property |>.1⟩
  let j : W →ₗᵢ[ℂ] ψ.ker := {
    toFun := fun y => ⟨J y, by
      change ψ (J y) = 0
      rw [← hQfix (J y)]
      exact ((hW y.val).mp y.property).2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }
  have hj : Function.Surjective j := by
    intro y
    have hy : φ y.val.val = 0 := by
      change ψ ((Q).rangeRestrict y.val.val) = 0
      rw [hQfix]
      exact y.property
    exact ⟨⟨y.val.val, (hW _).mpr ⟨y.val.property, hy⟩⟩, rfl⟩
  let eW := (LinearIsometryEquiv.ofSurjective j hj).toContinuousLinearEquiv
  have hconj : K = eW.conjContinuousAlgEquiv S := by
    ext1 y
    obtain ⟨w, rfl⟩ := eW.surjective y
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, eW.symm_apply_apply]
    rfl
  have hradius : spectralRadius ℂ K = spectralRadius ℂ S := by
    rw [hconj, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq]
  change (spectralRadius ℂ S).toReal < ρ
  rw [← hradius]
  exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm K))
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm R))).mpr hstrict

end

end D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
