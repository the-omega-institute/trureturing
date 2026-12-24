/- GID: D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The real lower bound in Prochno–Strzelecki Conjecture 1.5. -/

import D5.S3.Quantum.Schatten.ReverseEntropy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture

open MeasureTheory Set D5.S3.Quantum.Schatten.ReverseEntropy D5.S3.HilbertOperators.Approximation.FiniteSpectralTruncation
open scoped BigOperators Matrix.Norms.L2Operator Pointwise

noncomputable section

/-- A finite cover of a compact set by translates of a scaled copy bounds its volume. -/
private theorem volume_le_of_scaled_translate_cover {r : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (Fin r → ℝ)} (hK : IsCompact K) {c : ℝ} (hc : 0 ≤ c)
    (centers : ι → Fin r → ℝ)
    (hCover : K ⊆ ⋃ i, (fun x => centers i + c • x) '' K) :
    volume.real K ≤ (Fintype.card ι : ℝ) * c ^ r * volume.real K := by
  let pieces : ι → Set (Fin r → ℝ) := fun i => (fun x => centers i + c • x) '' K
  have hUnion : IsCompact (⋃ i, pieces i) := by
    apply isCompact_iUnion
    intro i
    exact hK.image (continuous_const.add (continuous_id.const_smul c))
  have hPiece (i : ι) : volume.real (pieces i) = c ^ r * volume.real K := by
    change volume.real ((fun x => centers i + c • x) '' K) = _
    have hImage :
        (fun x => centers i + c • x) '' K = (fun x => centers i + x) '' (c • K) := by
      rw [← Set.image_smul, Set.image_image]
    simp only [Measure.real, hImage, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hc, Module.finrank_fin_fun, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc r)]
  calc
    volume.real K ≤ volume.real (⋃ i, pieces i) :=
      measureReal_mono hCover hUnion.measure_ne_top
    _ ≤ ∑ i, volume.real (pieces i) := measureReal_iUnion_fintype_le pieces
    _ = (Fintype.card ι : ℝ) * c ^ r * volume.real K := by
      simp only [hPiece, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

section QuotientCover

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Transport the inverse cover to the quotient, then scale it by the width bound. -/
private theorem quotient_scaled_translate_cover {r : ℕ} {ι : Type*}
    (T : X ≃ₗ[ℝ] Y) (Q : Y →ₗ[ℝ] (Fin r → ℝ)) {BX : Set X} {BY : Set Y}
    {a ε : ℝ} (centers : ι → X)
    (hWidth : Q '' (T '' BX) ⊆ a • (Q '' BY))
    (hCover : T.symm '' BY ⊆ ⋃ i, (fun x => centers i + ε • x) '' BX) :
    Q '' (T '' BX) ⊆
      ⋃ i, (fun z => a • Q (T (centers i)) + (a * ε) • z) '' (Q '' (T '' BX)) := by
  have hQuotientCover :
      Q '' BY ⊆ ⋃ i, (fun z => Q (T (centers i)) + ε • z) '' (Q '' (T '' BX)) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover (Set.mem_image_of_mem T.symm hy))
    obtain ⟨x, hx, hxEq⟩ := hi
    change centers i + ε • x = T.symm y at hxEq
    refine Set.mem_iUnion.mpr ⟨i, Q (T x), ⟨T x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    calc
      Q (T (centers i)) + ε • Q (T x) = Q (T (centers i + ε • x)) := by
        simp only [map_add, map_smul]
      _ = Q y := by rw [hxEq, T.apply_symm_apply]
  intro z hz
  obtain ⟨w, hw, hwEq⟩ := Set.mem_smul_set.mp (hWidth hz)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hQuotientCover hw)
  obtain ⟨v, hv, hvEq⟩ := hi
  change Q (T (centers i)) + ε • v = w at hvEq
  refine Set.mem_iUnion.mpr ⟨i, v, hv, ?_⟩
  calc
    a • Q (T (centers i)) + (a * ε) • v = a • (Q (T (centers i)) + ε • v) := by
      rw [smul_add, mul_smul]
    _ = z := by rw [hvEq, hwEq]

end QuotientCover

/-- A finite real exponent or the operator-norm endpoint. -/
inductive Exponent
  | finite (p : ℝ)
  | infty

/-- In particular, the reciprocal at infinity is zero. -/
def Exponent.reciprocal : Exponent → ℝ
  | .finite p => 1 / p
  | .infty => 0

def Exponent.Positive : Exponent → Prop
  | .finite p => 0 < p
  | .infty => True

/-- Unnormalized Schatten gauge on all real square matrices. -/
def gauge {N : ℕ} : Exponent → Square N → ℝ
  | .finite p => finiteGauge p
  | .infty => fun A => ‖A‖

def unitBall (N : ℕ) (p : Exponent) : Set (Square N) :=
  {A | gauge p A ≤ 1}

private theorem singularValue_continuous {N : ℕ} (j : ℕ) :
    Continuous (fun A : Square N => singularValue A j) := by
  have hle (A B : Square N) : singularValue A j ≤ singularValue B j + ‖A - B‖ := by
    let e := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
    have h := singularValue_sub_le (e B) (e (B - A)) j 0
    rw [← map_sub, sub_sub_cancel] at h
    change singularValue A (j + 0) ≤ singularValue B j + singularValue (B - A) 0 at h
    rwa [Nat.add_zero, singularValue_zero_index, norm_sub_rev] at h
  refine (show LipschitzWith 1 (fun A : Square N => singularValue A j) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := hle B A
    rw [norm_sub_rev] at h
    linarith
  · linarith [hle A B]

private theorem gauge_continuous {N : ℕ} {p : Exponent} (hp : p.Positive) :
    Continuous (gauge p : Square N → ℝ) := by
  cases p with
  | infty => exact continuous_norm
  | finite p =>
    change 0 < p at hp
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp
      (continuous_finsetSum _ fun j _ =>
        (Real.continuous_rpow_const hp.le).comp (singularValue_continuous j))

private theorem gauge_nonneg {N : ℕ} (p : Exponent) (A : Square N) : 0 ≤ gauge p A := by
  cases p with
  | infty => exact norm_nonneg _
  | finite p => exact Real.rpow_nonneg (powerSum_nonneg p A) _

private theorem gauge_zero {N : ℕ} {p : Exponent} (hp : p.Positive) : gauge p (0 : Square N) = 0 := by
  cases p with
  | infty => exact norm_zero
  | finite p =>
    change 0 < p at hp
    simp [gauge, finiteGauge, powerSum, singularValue, LinearMap.singularValues_zero,
      Real.zero_rpow hp.ne', hp.ne']

private theorem singularValue_smul_nonneg {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : Square N)
    (j : ℕ) : singularValue (c • A) j = c * singularValue A j := by
  let e := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
  have hle (d : ℝ) (hd : 0 ≤ d) (B : Square N) :
      singularValue (d • B) j ≤ d * singularValue B j := by
    let R := truncate (e B) j
    have hRank : Module.finrank ℝ (d • R).range ≤ j := by
      exact (Submodule.finrank_mono (LinearMap.range_smul_le_range R.toLinearMap d)).trans
        (finrank_truncate_le (e B) j)
    have h := singularValue_le_rankError (e (d • B)) (d • R) hRank
    change singularValue (d • B) j ≤ ‖e (d • B) - d • R‖ at h
    calc
      _ ≤ ‖e (d • B) - d • R‖ := h
      _ = ‖d • (e B - R)‖ := by rw [map_smul, smul_sub]
      _ = _ := by
        rw [norm_smul, Real.norm_of_nonneg hd]
        exact congrArg (d * ·) (norm_sub_truncate (e B) j)
  obtain rfl | hc' := hc.eq_or_lt
  · simp [singularValue, LinearMap.singularValues_zero]
  apply le_antisymm (hle c hc A)
  have h := hle c⁻¹ (inv_nonneg.mpr hc) (c • A)
  rw [smul_smul, inv_mul_cancel₀ hc'.ne', one_smul] at h
  exact (le_inv_mul_iff₀ hc').mp h

private theorem gauge_smul_nonneg {N : ℕ} {p : Exponent} (hp : p.Positive) {c : ℝ} (hc : 0 ≤ c)
    (A : Square N) : gauge p (c • A) = c * gauge p A := by
  cases p with
  | infty =>
    change ‖c • A‖ = c * ‖A‖
    rw [norm_smul, Real.norm_of_nonneg hc]
  | finite p =>
    change 0 < p at hp
    change powerSum p (c • A) ^ (1 / p) = c * powerSum p A ^ (1 / p)
    have h : powerSum p (c • A) = c ^ p * powerSum p A := by
      simp only [powerSum, singularValue_smul_nonneg hc, Real.mul_rpow hc (singularValue_nonneg A _),
        Finset.mul_sum]
    rw [h, Real.mul_rpow (Real.rpow_nonneg hc _) (powerSum_nonneg _ _), one_div,
      Real.rpow_rpow_inv hc hp.ne']

private theorem norm_le_gauge {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive)
    (A : Square N) : ‖A‖ ≤ gauge p A := by
  cases p with
  | infty => exact le_rfl
  | finite p =>
    change 0 < p at hp
    have h : ‖A‖ ^ p ≤ powerSum p A := by
      rw [← singularValue_zero_index]
      exact Finset.single_le_sum (f := fun j => singularValue A j ^ p)
        (fun j _ => Real.rpow_nonneg (singularValue_nonneg A j) _) (Finset.mem_range.mpr hN)
    change ‖A‖ ≤ powerSum p A ^ (1 / p)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg A) _) h
      (one_div_nonneg.mpr hp.le)
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg A) hp.ne'] at h'
    simpa only [one_div] using h'

private theorem unitBall_compact {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive) :
    IsCompact (unitBall N p) := by
  apply (isCompact_closedBall (0 : Square N) 1).of_isClosed_subset
  · exact isClosed_le (gauge_continuous hp) continuous_const
  · intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_gauge hN hp A).trans hA

private theorem unitBall_interior_nonempty {N : ℕ} {p : Exponent} (hp : p.Positive) :
    (interior (unitBall N p)).Nonempty := by
  have hSubset : {A : Square N | gauge p A < 1} ⊆ unitBall N p :=
    fun {A} (hA : gauge p A < 1) => (show gauge p A ≤ 1 from le_of_lt hA)
  refine ⟨0, interior_maximal hSubset
    (isOpen_lt (gauge_continuous hp) continuous_const) ?_⟩
  change gauge p (0 : Square N) < 1
  rw [gauge_zero hp]
  exact zero_lt_one

/-- A point is in a positively dilated unit ball exactly when its gauge is at most
the dilation. -/
private theorem mem_smul_unitBall {N : ℕ} {p : Exponent} (hp : p.Positive) {c : ℝ}
    (hc : 0 < c) {A : Square N} : A ∈ c • unitBall N p ↔ gauge p A ≤ c := by
  constructor
  · rintro h
    obtain ⟨B, hB, rfl⟩ := Set.mem_smul_set.mp h
    rw [gauge_smul_nonneg hp hc.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hc.le
  · intro h
    refine Set.mem_smul_set.mpr ⟨c⁻¹ • A, ?_, ?_⟩
    · change gauge p (c⁻¹ • A) ≤ 1
      rw [gauge_smul_nonneg hp (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
      exact h
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Coordinates on the algebraic quotient by an arbitrary real subspace. -/
def quotientMap {N : ℕ} (F : Submodule ℝ (Square N)) :
    Square N →ₗ[ℝ] (Fin (Module.finrank ℝ ((Square N) ⧸ F)) → ℝ) :=
  (Module.finBasis ℝ ((Square N) ⧸ F)).equivFun.toLinearMap.comp F.mkQ

private theorem quotientMap_surjective {N : ℕ} (F : Submodule ℝ (Square N)) :
    Function.Surjective (quotientMap F) :=
  (Module.finBasis ℝ ((Square N) ⧸ F)).equivFun.surjective.comp F.mkQ_surjective

@[simp] theorem quotientMap_ker {N : ℕ} (F : Submodule ℝ (Square N)) :
    (quotientMap F).ker = F := by
  ext A
  simp [quotientMap]

private theorem quotient_dimension {N : ℕ} (F : Submodule ℝ (Square N)) :
    Module.finrank ℝ ((Square N) ⧸ F) + Module.finrank ℝ F = N ^ 2 := by
  simpa [Square, Module.finrank_matrix, pow_two] using F.finrank_quotient_add_finrank

/-- Both Schatten balls have compact quotient images with strictly positive finite
Lebesgue measure, in the coordinates induced by the chosen quotient basis. -/
private theorem quotientBall_volume {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive)
    (F : Submodule ℝ (Square N)) :
    let K := quotientMap F '' unitBall N p
    IsCompact K ∧ 0 < volume K ∧ volume K < ⊤ := by
  let Q := quotientMap F
  let K := Q '' unitBall N p
  have hK : IsCompact K := (unitBall_compact hN hp).image Q.continuous_of_finiteDimensional
  have hOpen : IsOpen (Q '' interior (unitBall N p)) :=
    Q.isOpenMap_of_finiteDimensional (quotientMap_surjective F) _ isOpen_interior
  have hInt : (interior K).Nonempty :=
    ((unitBall_interior_nonempty hp).image Q).mono
      (interior_maximal (Set.image_mono interior_subset) hOpen)
  exact ⟨hK, Measure.measure_pos_of_nonempty_interior volume hInt, hK.measure_lt_top⟩

/-- Distance to the linear subspace, measured in the target Schatten gauge. -/
def distanceToSubspace {N : ℕ} (q : ℝ) (F : Submodule ℝ (Square N)) (A : Square N) : ℝ :=
  ⨅ f : F, gauge (.finite q) (A - (f : Square N))

/-- The width of the source unit ball relative to one subspace. -/
def subspaceWidth {N : ℕ} (p : Exponent) (q : ℝ) (F : Submodule ℝ (Square N)) : ℝ :=
  ⨆ A : unitBall N p, distanceToSubspace q F A

/-- The real Kolmogorov number of the identity from `S_p^N` to `S_q^N`. -/
def kolmogorovNumber (N n : ℕ) (p : Exponent) (q : ℝ) : ℝ :=
  ⨅ F : {F : Submodule ℝ (Square N) // Module.finrank ℝ F < n}, subspaceWidth p q F.1

private theorem subspaceWidth_bddAbove {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive)
    {q : ℝ} (hq : 0 < q) (F : Submodule ℝ (Square N)) :
    BddAbove (Set.range fun A : unitBall N p => distanceToSubspace q F A) := by
  obtain ⟨M, hM⟩ := (unitBall_compact hN hp).bddAbove_image
    ((gauge_continuous (p := .finite q) hq).continuousOn)
  refine ⟨M, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hBdd : BddBelow (Set.range fun f : F => gauge (.finite q) (A.1 - (f : Square N))) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact gauge_nonneg _ _⟩
  exact (ciInf_le hBdd (0 : F)).trans (by simpa using hM (Set.mem_image_of_mem _ A.2))

private theorem subspaceWidth_nonneg {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive)
    {q : ℝ} (hq : 0 < q) (F : Submodule ℝ (Square N)) :
    0 ≤ subspaceWidth p q F := by
  let A : unitBall N p := ⟨0, show gauge p (0 : Square N) ≤ 1 by rw [gauge_zero hp]; norm_num⟩
  have hDist : 0 ≤ distanceToSubspace q F A := le_ciInf fun f => gauge_nonneg _ _
  exact hDist.trans (le_ciSup (subspaceWidth_bddAbove hN hp hq F) A)

/-- Taking a strict upper bound on the subspace width allows choosing a representative
of target gauge at most that bound in each projected source coset. -/
private theorem quotientBall_subset_smul {N : ℕ} (hN : 0 < N) {p : Exponent} (hp : p.Positive)
    {q a : ℝ} (hq : 0 < q) (F : Submodule ℝ (Square N)) (ha : subspaceWidth p q F < a) :
    quotientMap F '' unitBall N p ⊆ a • (quotientMap F '' unitBall N (.finite q)) := by
  have haPos := (subspaceWidth_nonneg hN hp hq F).trans_lt ha
  rintro _ ⟨A, hA, rfl⟩
  have hDist : distanceToSubspace q F A < a :=
    (le_ciSup (subspaceWidth_bddAbove hN hp hq F) ⟨A, hA⟩).trans_lt ha
  obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt hDist
  have hMem : A - (f : Square N) ∈ a • unitBall N (.finite q) :=
    (mem_smul_unitBall (p := .finite q) hq haPos).2 hf.le
  obtain ⟨B, hB, hEq⟩ := Set.mem_smul_set.mp hMem
  have hfQ : quotientMap F (f : Square N) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [quotientMap_ker]
    exact f.property
  refine Set.mem_smul_set.mpr ⟨quotientMap F B, Set.mem_image_of_mem _ hB, ?_⟩
  rw [← map_smul, hEq, map_sub, hfQ, sub_zero]

/-- The dyadic loss from at most `2^(m-1)` centers in dimension `r`. -/
def dyadicFactor (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / (r : ℝ))

private theorem dyadicFactor_le_mul {m r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x)
    (h : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) * x ^ r) : dyadicFactor m r ≤ x := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  apply le_of_pow_le_pow_left₀ hr.ne' hx
  rw [dyadicFactor, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    div_mul_cancel₀ _ hr', Real.rpow_neg (by norm_num), Real.rpow_natCast]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by simpa only [mul_comm] using h)

private theorem dyadicFactor_mono {m r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    dyadicFactor m r ≤ dyadicFactor m s := by
  unfold dyadicFactor
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hrs)

private theorem half_le_dyadicFactor (m : ℕ) (hm : 0 < m) : (1 / 2 : ℝ) ≤ dyadicFactor m m := by
  unfold dyadicFactor
  rw [one_div, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [neg_div, neg_le_neg_iff, div_le_one (by exact_mod_cast hm)]
  exact_mod_cast (Nat.sub_le m 1)

/-- A reverse cover at radius `E` gives the sharp dyadic quotient-volume lower bound
for every fixed subspace. The cover may have fewer than the full number of centers. -/
private theorem dyadicFactor_div_le_subspaceWidth_of_cover {N m : ℕ} (hN : 0 < N)
    {p : Exponent} (hp : p.Positive) {q E : ℝ} (hq : 0 < q) (hE : 0 < E)
    (F : Submodule ℝ (Square N)) (hr : 0 < Module.finrank ℝ ((Square N) ⧸ F))
    (hCover : HasCover q (gauge p : Square N → ℝ) (2 ^ (m - 1)) E) :
    dyadicFactor m (Module.finrank ℝ ((Square N) ⧸ F)) / E ≤ subspaceWidth p q F := by
  obtain ⟨C, hCard, _, hC⟩ := hCover
  let Q := quotientMap F
  let K := Q '' unitBall N p
  have hCoverSet : unitBall N (.finite q) ⊆
      ⋃ i : {i // i ∈ C}, (fun x => i.1 + E • x) '' unitBall N p := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hC A ((finiteGauge_le_one_iff hq A).1 hA)
    have hMem := (mem_smul_unitBall hp hE).2 hAB
    obtain ⟨X, hX, hEq⟩ := Set.mem_smul_set.mp hMem
    refine Set.mem_iUnion.mpr ⟨⟨B, hB⟩, X, hX, ?_⟩
    change B + E • X = A
    rw [hEq, add_sub_cancel]
  obtain ⟨hK, hKpos, hKfin⟩ := quotientBall_volume hN hp F
  have hPos : 0 < volume.real K := ENNReal.toReal_pos hKpos.ne' hKfin.ne
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have haPos := (subspaceWidth_nonneg hN hp hq F).trans_lt ha
  let T := LinearEquiv.refl ℝ (Square N)
  have hT : (T : Square N → Square N) = id := rfl
  have hTs : (T.symm : Square N → Square N) = id := rfl
  have hWidth : Q '' (T '' unitBall N p) ⊆ a • (Q '' unitBall N (.finite q)) := by
    simpa only [hT, Set.image_id] using quotientBall_subset_smul hN hp hq F ha
  have hScaled : K ⊆ ⋃ i : {i // i ∈ C}, (fun x => a • Q i.1 + (a * E) • x) '' K := by
    simpa only [K, hT, Set.image_id, Set.image_id', id_eq] using
      quotient_scaled_translate_cover T Q
        (fun i : {i // i ∈ C} => i.1) hWidth (by simpa only [hTs, Set.image_id] using hCoverSet)
  have hVolume := volume_le_of_scaled_translate_cover
    hK (mul_nonneg haPos.le hE.le) (fun i : {i // i ∈ C} => a • Q i.1) hScaled
  have hCount : (1 : ℝ) ≤ (Fintype.card {i // i ∈ C} : ℝ) *
      (a * E) ^ Module.finrank ℝ ((Square N) ⧸ F) := by
    apply le_of_mul_le_mul_right _ hPos
    simpa only [one_mul] using hVolume
  have hCard' : (Fintype.card {i // i ∈ C} : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    rw [Fintype.card_coe]
    exact_mod_cast hCard
  have hPower := hCount.trans
    (mul_le_mul_of_nonneg_right hCard' (pow_nonneg (mul_nonneg haPos.le hE.le) _))
  exact (div_le_iff₀ hE).2 (dyadicFactor_le_mul hr (mul_nonneg haPos.le hE.le) hPower)

/-- Pass the quotient-volume bound to the infimum over all real subspaces of
dimension strictly less than `n`. -/
private theorem dyadicFactor_div_le_kolmogorovNumber_of_cover {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (hnD : n ≤ N ^ 2)
    {p : Exponent} (hp : p.Positive) {q E : ℝ} (hq : 0 < q) (hE : 0 < E)
    (hCover : HasCover q (gauge p : Square N → ℝ) (2 ^ (N ^ 2 - n + 1 - 1)) E) :
    dyadicFactor (N ^ 2 - n + 1) (N ^ 2 - n + 1) / E ≤ kolmogorovNumber N n p q := by
  let m := N ^ 2 - n + 1
  let : Nonempty {F : Submodule ℝ (Square N) // Module.finrank ℝ F < n} :=
    ⟨⟨⊥, by simpa using hn⟩⟩
  apply le_ciInf
  intro F
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : m ≤ Module.finrank ℝ ((Square N) ⧸ F.1) := by
    have hDim := quotient_dimension F.1
    have hlt := F.2
    dsimp [m]
    omega
  exact (div_le_div_of_nonneg_right (dyadicFactor_mono hm hmr) hE.le).trans
    (dyadicFactor_div_le_subspaceWidth_of_cover hN hp hq hE F.1 (hm.trans_le hmr) hCover)

/-- The finite branch means `q ≤ p`. The infinite exponent is always at least `q`. -/
def Exponent.AtLeast (q : ℝ) : Exponent → Prop
  | .finite p => q ≤ p
  | .infty => True

/-- Reverse cover constant independent of both the matrix size and the entropy index. -/
def coverConstant (q : ℝ) : Exponent → ℝ
  | .finite p =>
    if p = q then 1 else
      (4 : ℝ) ^ (1 / p) * (6 : ℝ) ^ (1 - q / p) *
        ((4 : ℝ) * countConstant q) ^ (1 / q - 1 / p)
  | .infty => 6 * ((4 : ℝ) * countConstant q) ^ (1 / q)

private theorem coverConstant_pos (q : ℝ) (p : Exponent) : 0 < coverConstant q p := by
  have hCount : 0 < (countConstant q : ℝ) := by
    exact_mod_cast (show 0 < countConstant q by unfold countConstant; omega)
  cases p with
  | infty => unfold coverConstant; positivity
  | finite p =>
    by_cases h : p = q
    · simp [coverConstant, h]
    · simp only [coverConstant, ite_eq_right h]
      positivity

private theorem entropyScale_pos {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    0 < entropyScale N m := by
  unfold entropyScale
  positivity

private theorem inv_entropyScale {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    (entropyScale N m)⁻¹ = max 1 ((m : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_total (N : ℝ) m with h | h
  · rw [entropyScale, min_eq_right ((div_le_one hm').2 h), inv_div,
      max_eq_right ((one_le_div hN').2 h)]
  · rw [entropyScale, min_eq_left ((one_le_div hm').2 h), inv_one,
      max_eq_left ((div_le_one hN').2 h)]

private theorem reverse_cover {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (hmD : m ≤ N ^ 2)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {p : Exponent} (hqp : Exponent.AtLeast q p) :
    HasCover q (gauge p : Square N → ℝ) (2 ^ (m - 1))
      (coverConstant q p * entropyScale N m ^ (1 / q - p.reciprocal)) := by
  cases p with
  | infty =>
    simpa [gauge, coverConstant, Exponent.reciprocal] using
      (exists_reverse_entropy_cover_infty hN hm hmD hq)
  | finite p =>
    change q ≤ p at hqp
    rcases hqp.eq_or_lt with rfl | hlt
    · simpa [gauge, coverConstant, Exponent.reciprocal] using
        (exists_reverse_entropy_cover_equal (N := N) m hq)
    · simpa [gauge, coverConstant, Exponent.reciprocal, hlt.ne'] using
        (exists_reverse_entropy_cover_finite hN hm hmD hq hq₁ hlt)

/-- Lower bound in Prochno–Strzelecki Conjecture 1.5, retaining the dyadic factor
`2^(-(m-1)/m)` for `m = N² - n + 1`. -/
theorem prochno_strzelecki_lower_dyadic {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hnD : n ≤ N ^ 2) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {p : Exponent} (hqp : Exponent.AtLeast q p) :
    let m : ℕ := N ^ 2 - n + 1
    dyadicFactor m m / coverConstant q p * (max 1 ((m : ℝ) / N)) ^ (1 / q - p.reciprocal) ≤
      kolmogorovNumber N n p q := by
  let m := N ^ 2 - n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmD : m ≤ N ^ 2 := by dsimp [m]; omega
  let α := 1 / q - p.reciprocal
  have hp : p.Positive := by
    cases p with
    | infty => trivial
    | finite p => exact hq.trans_le hqp
  have hScale := entropyScale_pos hN hm
  have hE : 0 < coverConstant q p * entropyScale N m ^ α :=
    mul_pos (coverConstant_pos q p) (Real.rpow_pos_of_pos hScale _)
  have hWidth := dyadicFactor_div_le_kolmogorovNumber_of_cover hN hn hnD hp hq hE
    (reverse_cover hN hm hmD hq hq₁ hqp)
  have hInverse : (entropyScale N m ^ α)⁻¹ = (max 1 ((m : ℝ) / N)) ^ α := by
    rw [← Real.inv_rpow hScale.le, inv_entropyScale hN hm]
  change dyadicFactor m m / coverConstant q p * (max 1 ((m : ℝ) / N)) ^ α ≤ _
  calc
    _ = dyadicFactor m m / (coverConstant q p * entropyScale N m ^ α) := by
      simp only [div_eq_mul_inv, mul_inv_rev, hInverse]
      ring
    _ ≤ _ := hWidth

/-- The real lower-bound endpoint of Prochno–Strzelecki Conjecture 1.5 with
constant `1 / (2 * coverConstant q p)`, uniform in `N` and `n`. -/
private theorem prochno_strzelecki_lower {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hnD : n ≤ N ^ 2) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {p : Exponent} (hqp : Exponent.AtLeast q p) :
    let m : ℕ := N ^ 2 - n + 1
    (1 / (2 * coverConstant q p)) * (max 1 ((m : ℝ) / N)) ^ (1 / q - p.reciprocal) ≤
      kolmogorovNumber N n p q := by
  let m := N ^ 2 - n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hFactor := div_le_div_of_nonneg_right (half_le_dyadicFactor m hm)
    (coverConstant_pos q p).le
  rw [div_div] at hFactor
  exact (mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg (zero_le_one.trans
    (le_max_left _ _)) _)).trans (prochno_strzelecki_lower_dyadic hN hn hnD hq hq₁ hqp)

/-- Prochno–Strzelecki Conjecture 1.5. The positive constant may depend on the
two exponents and works for every matrix size and every admissible index. -/
theorem conjecture_one_five {p : Exponent} {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hqp : p.AtLeast q) :
    ∃ c : ℝ, 0 < c ∧ ∀ N n : ℕ, 1 ≤ n → n ≤ N ^ 2 →
      c * (max 1 ((N ^ 2 - n + 1 : ℕ) / (N : ℝ))) ^ (1 / q - p.reciprocal) ≤
        kolmogorovNumber N n p q := by
  refine ⟨1 / (2 * coverConstant q p), div_pos zero_lt_one
    (mul_pos (by norm_num) (coverConstant_pos q p)), ?_⟩
  intro N n hn hnD
  have hN : 0 < N := by
    by_contra! h
    have hZero : N = 0 := by omega
    simp [hZero] at hnD
    omega
  exact prochno_strzelecki_lower hN hn hnD hq hq₁ hqp

end
end D5.S3.Quantum.Schatten.ProchnoStrzeleckiConjecture
