/- GID: D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/BlockRadius
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Quantitative spectral bounds for the continued Cauchy compound blocks. -/

import D5.S3.Analytic.Fourier.CauchyCompound.FullLabelBlock

/-! # Spectral radii of the continued Cauchy compound blocks -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks

open MeasureTheory Finset ContinuousLinearMap Filter
open CauchyCompound.CoordinateAction CauchyCompound.Exterior
open CauchyCompound.ProductAction CauchyCompoundOperator
open scoped Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A commuting endomorphism acts on the range of the projection. -/
def restrictRange {T Q : End E} (h : Commute T Q) : End Q.range :=
  T.restrict fun _ ⟨x, hx⟩ => ⟨T x, by
    rw [← hx]
    exact (congrArg (fun B : End E => B x) h.eq).symm⟩

private theorem restrictRange_pow_apply {T Q : End E} (h : Commute T Q) (n : ℕ)
    (x : Q.range) : ((restrictRange h ^ n) x : E) = (T ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change T (((restrictRange h ^ n) x : Q.range) : E) = _
    rw [ih]

private theorem norm_restrictRange_pow_le {T Q : End E} (h : Commute T Q)
    (hQ : IsIdempotentElem Q) (n : ℕ) :
    ‖restrictRange h ^ n‖ ≤ ‖T ^ n * Q‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx : Q x = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun B : End E => B y) hQ.eq
  rw [← Submodule.norm_coe, restrictRange_pow_apply]
  simpa only [mul_apply_eq_comp, hx, Submodule.norm_coe] using (T ^ n * Q).le_opNorm (x : E)

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [DecidableEq κ]
variable {μ : Measure α} [IsFiniteMeasure μ] {k : ℕ}

private theorem norm_actOn_le (s : Finset (Fin k)) (B : Fin k → End (Scalar μ)) :
    ‖actOn s B‖ ≤ ∏ i ∈ s, ‖B i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [actOn, noncommProd_empty, prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | @insert j s hj ih =>
    rw [actOn, noncommProd_insert_of_notMem _ _ _ _ hj, prod_insert hj]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_act_le j (B j)) ih (norm_nonneg _) (norm_nonneg _))

private theorem actOn_pow_mul (T : End (Scalar μ)) (B : Fin k → End (Scalar μ)) (n : ℕ) :
    (actOn univ (fun _ : Fin k => T)) ^ n * actOn univ B =
      actOn univ (fun i => T ^ n * B i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih]
    apply eq_of_pure
    intro f
    simp only [mul_apply_eq_comp, actOn_pure, mem_univ, ite_true, pow_succ']

private theorem label_product (a : Fin k → Option κ)
    (hu : ∀ i j l, a i = some l → a j = some l → i = j)
    (b : Option κ → ℝ) :
    (∏ i, b (a i)) = (∏ l ∈ (signature a).1, b (some l)) * b none ^ (signature a).2 := by
  rw [← Finset.prod_fiberwise' univ a b, Fintype.prod_option, mul_comm]
  rw [Finset.prod_const, show (univ.filter (fun i => a i = none)).card = (signature a).2 from rfl]
  congr 1
  calc
    _ = ∏ l ∈ (signature a).1, ∏ i ∈ univ.filter (fun i => a i = some l), b (some l) := by
      symm
      apply Finset.prod_subset (subset_univ _)
      intro l _ hl
      suffices univ.filter (fun i => a i = some l) = ∅ by rw [this, prod_empty]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hl (by simpa [signature] using ⟨i, (mem_filter.mp hi).2⟩)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro l hl
      obtain ⟨i, hi⟩ : ∃ i, a i = some l := by simpa [signature] using hl
      have he : univ.filter (fun j => a j = some l) = {i} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hj => hu j i l hj hi, fun hj => hj.symm ▸ hi⟩
      rw [he, prod_singleton]

section Powers

variable (v : κ → Scalar μ) (ℓ : κ → Scalar μ →L[ℂ] ℂ)
  (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0)
  (T : End (Scalar μ)) (d : κ → ℂ)
  (hv : ∀ i, T (v i) = d i • v i) (hℓ : ∀ i x, ℓ i (T x) = d i * ℓ i x)

local notation "P" => ScalarSplit.ofBiorthogonal v ℓ h
local notation "Q" => ScalarSplit.projection (ScalarSplit.ofBiorthogonal v ℓ h) none
local notation "F" =>
  LinearMap.range (ContinuousLinearMap.toLinearMap
    (ScalarSplit.projection (ScalarSplit.ofBiorthogonal v ℓ h) none))
local notation "R" => restrictRange (ScalarSplit.ofBiorthogonal_commute v ℓ h T d hv hℓ none)

private def assignmentConstant (a : Fin k → Option κ) : ℝ :=
  ∏ i, (a i).elim (‖(F).subtypeL‖ * ‖(Q).rangeRestrict‖)
    (fun l => ‖(P).projection (some l)‖)

private theorem norm_assignment_pow_le (a : Fin k → Option κ)
    (hu : ∀ i j l, a i = some l → a j = some l → i = j) (n : ℕ) :
    ‖(actOn univ (fun _ : Fin k => T)) ^ n * assignmentProjection P a‖ ≤
      assignmentConstant v ℓ h a * (∏ l ∈ (signature a).1, ‖d l‖) ^ n *
        ‖R ^ n‖ ^ (signature a).2 := by
  have hline (l : κ) : T ^ n * (P).projection (some l) = d l ^ n • (P).projection (some l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm]
      have he : T * (P).projection (some l) = d l • (P).projection (some l) := by
        ext1 x
        change T (ℓ l x • v l) = d l • (ℓ l x • v l)
        simp only [map_smul, hv, smul_smul, mul_comm (ℓ l x)]
      rw [he, smul_smul, pow_succ]
  have hres : T ^ n * Q = (F).subtypeL.comp ((R ^ n).comp (Q).rangeRestrict) := by
    ext1 x
    exact (restrictRange_pow_apply (ScalarSplit.ofBiorthogonal_commute v ℓ h T d hv hℓ none)
        n ((Q).rangeRestrict x)).symm
  let c (b : Option κ) := b.elim (‖(F).subtypeL‖ * ‖(Q).rangeRestrict‖)
    (fun l => ‖(P).projection (some l)‖)
  let w (b : Option κ) := b.elim 1 (fun l => ‖d l‖)
  let r (b : Option κ) := b.elim ‖R ^ n‖ (fun _ => (1 : ℝ))
  have hslot (b : Option κ) : ‖T ^ n * (P).projection b‖ ≤ c b * w b ^ n * r b := by
    cases b with
    | none =>
      rw [hres]
      simp only [c, w, r, Option.elim_none, one_pow, mul_one]
      exact ((F).subtypeL.opNorm_comp_le _).trans
        ((mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
          (by ring))
    | some l =>
      rw [hline, norm_smul, norm_pow (d l)]
      simp only [c, w, r, Option.elim_some, mul_one]
      rw [mul_comm]
  rw [assignmentProjection, actOn_pow_mul]
  refine (norm_actOn_le _ _).trans ((Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) (fun i _ => hslot (a i))).trans_eq ?_)
  simp only [Finset.prod_mul_distrib, assignmentConstant]
  simp only [Finset.prod_pow]
  change (∏ i, c (a i)) * (∏ i, w (a i)) ^ n * (∏ i, r (a i)) = _
  rw [label_product a hu w, label_product a hu r]
  simp only [w, r, c, Option.elim_some, Option.elim_none, prod_const_one, one_pow,
    mul_one, one_mul]

end Powers

private theorem tendsto_power_roots [CompleteSpace E] (B : End E) :
    Tendsto (fun n : ℕ => ‖B ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ B).toReal) := by
  have hfin : spectralRadius ℂ B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm B)
  have hnonneg (n : ℕ) : 0 ≤ ‖B ^ n‖ ^ (1 / (n : ℝ)) := by positivity
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (hnonneg _)] using
    (ENNReal.continuousAt_toReal hfin).tendsto.comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B)

private theorem radius_smul [CompleteSpace E] (c : ℂ) (L : End E) :
    (spectralRadius ℂ (c • L)).toReal = ‖c‖ * (spectralRadius ℂ L).toReal := by
  apply tendsto_nhds_unique (tendsto_power_roots (c • L))
  apply (tendsto_const_nhds.mul (tendsto_power_roots L)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  rw [smul_pow, norm_smul, norm_pow c, Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_natCast_mul (norm_nonneg c), ht, Real.rpow_one]

set_option maxHeartbeats 500000 in
-- Elaborating the two Gelfand limits uses distinct Banach endomorphism algebras.
private theorem radius_le_of_power_bound {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace E] [CompleteSpace G]
    (A : End E) (R : End G) (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D) (r : ℕ)
    (h : ∀ n : ℕ, ‖A ^ n‖ ≤ C * D ^ n * ‖R ^ n‖ ^ r) :
    (spectralRadius ℂ A).toReal ≤ D * (spectralRadius ℂ R).toReal ^ r := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hroot : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  have hlim : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ)) * D *
      (‖R ^ n‖ ^ (1 / (n : ℝ))) ^ r) atTop
      (𝓝 (D * (spectralRadius ℂ R).toReal ^ r)) := by
    simpa only [one_mul] using (hroot.mul tendsto_const_nhds).mul ((tendsto_power_roots R).pow r)
  apply le_of_tendsto_of_tendsto (tendsto_power_roots A) hlim
  -- The root estimate only needs positive exponents of the operator powers.
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  calc
    _ ≤ (C * D ^ n * ‖R ^ n‖ ^ r) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) (h n) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC.le (by positivity),
        ← Real.rpow_natCast_mul hD, ht, Real.rpow_one,
        ← Real.rpow_natCast_mul (norm_nonneg _), mul_comm (r : ℝ),
        Real.rpow_mul_natCast (norm_nonneg _)]

section Chamber

variable {N m b : ℝ} (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Set.Icc (-N) N)
variable (v : κ → Scalar (intervalMeasure m)) (ℓ : κ → Scalar (intervalMeasure m) →L[ℂ] ℂ)
  (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) (d : κ → ℂ)
  (hv : ∀ i, continuedCauchyScalarOp hN hm hb (v i) = d i • v i)
  (hℓ : ∀ i x, ℓ i (continuedCauchyScalarOp hN hm hb x) = d i * ℓ i x)

local notation "P" => ScalarSplit.ofBiorthogonal v ℓ h
local notation "T" => continuedCauchyScalarOp hN hm hb
local notation "A" => continuedCauchyCompoundOp k hN hm hb
local notation "hP" => ScalarSplit.ofBiorthogonal_commute v ℓ h T d hv hℓ
local notation "R" => restrictRange (ScalarSplit.ofBiorthogonal_commute v ℓ h T d hv hℓ none)
local notation "hB" => (continuedCauchyCompoundOp_blocks (k := k) hN hm hb P hP)

/-- A chamber block has a uniform power bound and the corresponding Gelfand radius bound. The
second component of the signature counts the residual slots. -/
theorem continuedCauchyCompoundOp_blockRadius (s : Finset κ × ℕ) :
    let B := chamberBlock (k := k) P s
    let D := ∏ l ∈ s.1, ‖d l‖
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖A ^ n * B‖ ≤ C * D ^ n * ‖R ^ n‖ ^ s.2) ∧
    (spectralRadius ℂ (restrictRange (hB.2.2.1 s))).toReal ≤
      D * (spectralRadius ℂ R).toReal ^ s.2 := by
  classical
  let B := chamberBlock (k := k) P s
  let D := ∏ l ∈ s.1, ‖d l‖
  let asgn := (univ : Finset (Fin k → Option κ)).filter fun a => signature a = s
  let C := 1 + ∑ a ∈ asgn, assignmentConstant v ℓ h a
  have hc (a : Fin k → Option κ) : 0 ≤ assignmentConstant v ℓ h a := by
    unfold assignmentConstant
    apply prod_nonneg
    intro i _
    cases a i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun a _ => hc a)
  have hD : 0 ≤ D := prod_nonneg fun _ _ => norm_nonneg _
  have hpow (n : ℕ) : ‖A ^ n * B‖ ≤ C * D ^ n * ‖R ^ n‖ ^ s.2 := by
    apply opNorm_le_bound _ (by positivity)
    intro f
    let e := chamberAntisymmetricEquiv k m
    let U : End (Cube k (intervalMeasure m)) := actOn univ fun _ : Fin k => T
    let cube (x : Lp ℂ 2 (CauchyCompoundBounds.compoundMeasure k m)) :
        Cube k (intervalMeasure m) := (e x).val
    let g := cube f
    have he (x) : cube (A x) = U (cube x) := by
      change (e (A x)).val = U (cube x)
      rw [← continuedCauchyProductOp_intertwines hN hm hb,
        continuedCauchyProductOp_eq_actOn]
      rfl
    have hepow (x) : cube ((A ^ n) x) = (U ^ n) (cube x) := by
      induction n with
      | zero => simp only [pow_zero, one_apply_eq_self]
      | succ n ih => simp only [pow_succ', mul_apply_eq_comp, he, ih]
    have hg : g ∈ antisymmetric k (intervalMeasure m) := by
      rw [antisymmetric_eq_antisymmetricCube]
      exact (e f).property
    have hnorm : ‖g‖ = ‖f‖ := e.norm_map f
    have hterm (a) (ha : a ∈ asgn) :
        ‖(U ^ n * assignmentProjection P a) g‖ ≤
          assignmentConstant v ℓ h a * D ^ n * ‖R ^ n‖ ^ s.2 * ‖g‖ := by
      have hs : signature a = s := (mem_filter.mp ha).2
      by_cases hu : ∀ i j l, a i = some l → a j = some l → i = j
      · have hbound := norm_assignment_pow_le v ℓ h T d hv hℓ a hu n
        rw [hs] at hbound
        exact ((U ^ n * assignmentProjection P a).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
      · push Not at hu
        obtain ⟨i, j, l, hi, hj, hij⟩ := hu
        rw [mul_apply_eq_comp, assignmentProjection_eq_zero_of_repeat P a hij hi hj hg,
          map_zero, norm_zero]
        apply mul_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (hc a) (pow_nonneg hD _)
          · positivity
        · positivity
    rw [← e.norm_map ((A ^ n * B) f)]
    change ‖cube ((A ^ n) (B f))‖ ≤ _
    have hbapply : cube (B f) = blockProjection P s g := chamberBlock_apply P s f
    rw [hepow, hbapply, blockProjection, _root_.sum_apply, map_sum, ← hnorm]
    calc
      _ ≤ ∑ a ∈ asgn, ‖(U ^ n * assignmentProjection P a) g‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ asgn, assignmentConstant v ℓ h a * D ^ n * ‖R ^ n‖ ^ s.2 * ‖g‖ :=
        sum_le_sum hterm
      _ ≤ _ := by
        simp only [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
              (pow_nonneg hD _)) (by positivity)) (norm_nonneg _)
  refine ⟨⟨C, hC, hpow⟩, ?_⟩
  have hQ : IsIdempotentElem ((P).projection none) := by
    simpa [IsIdempotentElem] using (P).mul_projection none none
  have := hQ.isClosed_range.completeSpace_coe
  have := (hB.2.2.2 s).completeSpace_coe
  have hBi : IsIdempotentElem B := by
    simpa [IsIdempotentElem, B] using hB.2.1 s s
  exact radius_le_of_power_bound _ _ C D hC hD s.2 fun n =>
    (norm_restrictRange_pow_le (hB.2.2.1 s) hBi n).trans (hpow n)

private theorem eigen_norm_le_radius [CompleteSpace E] {L : End E} {z : ℂ} {x : E}
    (hx : x ≠ 0) (he : L x = z • x) :
    ‖z‖ ≤ (spectralRadius ℂ L).toReal := by
  have hz : z ∈ spectrum ℂ L := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector L.toLinearMap z x from
        ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩)).mem_spectrum
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ L := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm L)) hle

local notation "degree" => (Fintype.card κ + 1)

private theorem chamberBlock_eq_zero_of_size (s : Finset κ × ℕ)
    (hs : s.1.card + s.2 ≠ k) : chamberBlock (k := k) (m := m) P s = 0 := by
  ext1 f
  let e := chamberAntisymmetricEquiv k m
  apply e.injective
  apply Subtype.ext
  rw [chamberBlock_apply, zero_apply, map_zero, Submodule.coe_zero]
  apply blockProjection_eq_zero_of_size P s hs
  rw [antisymmetric_eq_antisymmetricCube]
  exact (e f).property

/-- Positivity of the actual compound at degree one beyond the chosen lines forces
positive radius of the scalar residual. -/
theorem continuedCauchyScalarOp_residualRadius_pos :
    0 < (spectralRadius ℂ R).toReal := by
  classical
  by_contra! hzero
  have hr : (spectralRadius ℂ R).toReal = 0 := le_antisymm hzero ENNReal.toReal_nonneg
  let Adeg := continuedCauchyCompoundOp degree hN hm hb
  let blocks := continuedCauchyCompoundOp_blocks (k := degree) hN hm hb P hP
  obtain ⟨z, f, hf, hz, hzf⟩ :=
    continuedCauchyCompoundOp_peripheralEigenvector (k := degree) (by omega) hN hm hb
  have hzpos : 0 < ‖z‖ := by
    change 0 < (↑‖z‖₊ : ℝ)
    rw [← ENNReal.coe_toReal, hz]
    exact ENNReal.toReal_pos (continuedCauchyCompoundOp_spectralRadius_pos (by omega) hN hm hb).ne'
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm Adeg))
  have hzblocks (s : Finset κ × ℕ) : chamberBlock (k := degree) P s f = 0 := by
    by_cases hs : s.1.card + s.2 = degree
    · let B := chamberBlock (k := degree) P s
      by_contra hne
      let x : B.range := B.rangeRestrict f
      let L := restrictRange (blocks.2.2.1 s)
      have hcomm := congrArg (fun C : End _ => C f) (blocks.2.2.1 s).eq
      have he : L x = z • x := by
        apply Subtype.ext
        change Adeg (B f) = z • B f
        change Adeg (B f) = B (Adeg f) at hcomm
        rw [hcomm, hzf, map_smul]
      have := (blocks.2.2.2 s).completeSpace_coe
      have hrad := eigen_norm_le_radius (x := x)
        (fun hx => hne (congrArg Subtype.val hx)) he
      have hbound := (continuedCauchyCompoundOp_blockRadius (k := degree)
        hN hm hb v ℓ h d hv hℓ s).2
      have hk : s.1.card ≤ Fintype.card κ := Finset.card_le_univ _
      have hres : s.2 ≠ 0 := by omega
      rw [hr, zero_pow hres, mul_zero] at hbound
      exact hzpos.not_ge (hrad.trans hbound)
    · rw [chamberBlock_eq_zero_of_size v ℓ h s hs, zero_apply]
  have hsum := congrArg (fun C : End _ => C f) blocks.1
  change (∑ s ∈ signatures degree κ, chamberBlock P s) f = _ at hsum
  rw [_root_.sum_apply, Finset.sum_eq_zero (fun s _ => hzblocks s), one_apply_eq_self] at hsum
  exact hf hsum.symm

/-- The complementary scalar restriction remains compact. -/
theorem continuedCauchyScalarOp_residual_isCompact : IsCompactOperator R := by
  have hT : IsCompactOperator T := by
    unfold continuedCauchyScalarOp
    exact HilbertSchmidt.isCompactOperator_of_isHilbertSchmidt
      (NullConeGravity.integralKernelOp_hilbertSchmidt _ _ _)
  have hQ : IsIdempotentElem ((P).projection none) := by
    simpa [IsIdempotentElem] using (P).mul_projection none none
  exact hT.restrict (fun x hx => (R ⟨x, hx⟩).property) hQ.isClosed_range

set_option maxHeartbeats 1000000 in
-- The conjugacy and both restrictions use dependent range subtypes.
/-- At degree one beyond the selected lines, the full-label radius is the
product of the selected moduli times the scalar residual radius. -/
theorem continuedCauchyCompoundOp_fullLabelRadius :
    let blocks := continuedCauchyCompoundOp_blocks (k := degree) hN hm hb P hP
    (spectralRadius ℂ (restrictRange (blocks.2.2.1 (univ, 1)))).toReal =
      (∏ l, ‖d l‖) * (spectralRadius ℂ R).toReal := by
  classical
  let blocks := continuedCauchyCompoundOp_blocks (k := degree) hN hm hb P hP
  let L := restrictRange (blocks.2.2.1 (univ, 1))
  obtain ⟨e, R', hR', he⟩ := continuedCauchyCompoundOp_fullLabelBlock hN hm hb v ℓ h d hv hℓ
  have hR : R' = R := by
    ext1 x
    exact Subtype.ext (hR' x)
  subst R'
  let c := ∏ l, d l
  have hconj : L = e.conjContinuousAlgEquiv (c • R) := by
    ext1 y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Subtype.ext
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply,
      smul_apply, map_smul]
    exact he x
  have hQ : IsIdempotentElem ((P).projection none) := by
    simpa [IsIdempotentElem] using (P).mul_projection none none
  have := hQ.isClosed_range.completeSpace_coe
  change (spectralRadius ℂ L).toReal = _
  have hr : spectralRadius ℂ L = spectralRadius ℂ (c • R) := by
    rw [hconj, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      AlgEquiv.spectrum_eq]
  rw [hr, radius_smul, show ‖c‖ = ∏ l, ‖d l‖ from norm_prod _ _]

/-- At degree one beyond the selected lines, every proper subset of the labels has radius
strictly below the product of the selected moduli times the residual radius, provided
the residual radius is strictly below each selected modulus. -/
theorem continuedCauchyCompoundOp_properBlockRadius_lt (S : Finset κ) (hS : S ≠ univ)
    (hgap : ∀ l, (spectralRadius ℂ R).toReal < ‖d l‖) :
    let s := (S, degree - S.card)
    let blocks := continuedCauchyCompoundOp_blocks (k := degree) hN hm hb P hP
    (spectralRadius ℂ (restrictRange (blocks.2.2.1 s))).toReal <
      (spectralRadius ℂ (restrictRange (blocks.2.2.1 (univ, 1)))).toReal := by
  refine lt_of_lt_of_eq ?_ (continuedCauchyCompoundOp_fullLabelRadius hN hm hb v ℓ h d hv hℓ).symm
  classical
  let ρ := (spectralRadius ℂ R).toReal
  have hρ : 0 < ρ := continuedCauchyScalarOp_residualRadius_pos hN hm hb v ℓ h d hv hℓ
  let M := (univ : Finset κ) \ S
  have hM : M.Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hsub => hS (Subset.antisymm (subset_univ _) hsub))
  have hcount : degree - S.card = M.card + 1 := by
    have hcard := Finset.card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at hcard
    change M.card + S.card = Fintype.card κ at hcard
    omega
  have hprod : ρ ^ M.card < ∏ l ∈ M, ‖d l‖ := by
    rw [← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hρ) (fun l _ => hgap l) hM
  have hSprod : 0 < ∏ l ∈ S, ‖d l‖ :=
    Finset.prod_pos fun l _ => hρ.trans (hgap l)
  refine ((continuedCauchyCompoundOp_blockRadius (k := degree)
    hN hm hb v ℓ h d hv hℓ (S, degree - S.card)).2).trans_lt ?_
  change (∏ l ∈ S, ‖d l‖) * ρ ^ (degree - S.card) < (∏ l, ‖d l‖) * ρ
  rw [hcount, pow_succ, ← Finset.prod_sdiff (subset_univ S), mul_comm (∏ l ∈ M, ‖d l‖),
    mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hprod hρ) hSprod

end Chamber

end

end D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
