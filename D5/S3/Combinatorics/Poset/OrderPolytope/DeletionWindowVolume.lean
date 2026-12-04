/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowVolume
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowVolume
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The logarithmic mass is the survival volume of the deletion window. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.DeletionWindow
import D5.S3.Combinatorics.Poset.OrderPolytope.MatchedBeta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace AiresKahn

variable {P Q I : Type*}

/-- Change from logarithmic coordinates to the original deletion coordinates at threshold `s`. -/
noncomputable def fromLog (s : ℝ) (z : Coordinates P Q I) : Coordinates P Q I
  | .inl p => Real.exp (preCoord z p - s)
  | .inr (.inl q) => 1 - Real.exp (-postCoord z q - s)
  | .inr (.inr i) => incCoord z i

private theorem fromLog_injective (s : ℝ) : Function.Injective (fromLog (P := P) (Q := Q) (I := I) s) := by
  intro z w h
  funext i
  have hi := congrFun h i
  rcases i with p | (q | i)
  · change Real.exp (preCoord z p - s) = Real.exp (preCoord w p - s) at hi
    exact sub_left_inj.mp (Real.exp_injective hi)
  · change 1 - Real.exp (-postCoord z q - s) = 1 - Real.exp (-postCoord w q - s) at hi
    exact neg_injective (sub_left_inj.mp (Real.exp_injective (sub_right_inj.mp hi)))
  · exact hi

variable [Fintype P] [Fintype Q] [Fintype I]

private noncomputable def diagonalWeight (s : ℝ) (z : Coordinates P Q I) : P ⊕ Q ⊕ I → ℝ
  | .inl p => Real.exp (preCoord z p - s)
  | .inr (.inl q) => Real.exp (-postCoord z q - s)
  | .inr (.inr _) => 1

private noncomputable def fromLogDeriv (s : ℝ) (z : Coordinates P Q I) :
    Coordinates P Q I →L[ℝ] Coordinates P Q I :=
  ContinuousLinearMap.pi fun i => diagonalWeight s z i • ContinuousLinearMap.proj i

private theorem hasFDerivAt_fromLog (s : ℝ) (z : Coordinates P Q I) :
    HasFDerivAt (fromLog s) (fromLogDeriv s z) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hi := hasFDerivAt_apply (𝕜 := ℝ) i z
  rcases i with p | (q | i)
  · exact (hi.sub_const s).exp
  · have h := ((hi.neg.sub_const s).exp.const_sub 1)
    simpa [neg_smul, fromLog, diagonalWeight] using h
  · simpa [fromLog, diagonalWeight] using hi

private theorem det_fromLogDeriv (s : ℝ) (z : Coordinates P Q I) :
    (fromLogDeriv s z).det = Real.exp (logWeight (s, z)) := by
  classical
  let e := Pi.basisFun ℝ (P ⊕ Q ⊕ I)
  have hmat : LinearMap.toMatrix e e (fromLogDeriv s z).toLinearMap =
      Matrix.diagonal (diagonalWeight s z) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [e, Pi.basisFun_repr, ContinuousLinearMap.coe_coe, fromLogDeriv,
      ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.basisFun_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]
  change LinearMap.det (fromLogDeriv s z).toLinearMap = _
  rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [diagonalWeight, Finset.prod_const_one]
  rw [mul_one, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  rfl

/-- At a fixed threshold, the transformed fiber mass is the volume of its image
in the original coordinates. -/
theorem transformedMass_eq_volume_image (C : Comparisons P Q I) (s : ℝ) :
    transformedMass C s = volume (fromLog s '' {z | (s, z) ∈ transformedDomain C}) := by
  let A : Set (Coordinates P Q I) := {z | (s, z) ∈ transformedDomain C}
  have hA : MeasurableSet A :=
    measurable_prodMk_left (measurableSet_transformedDomain C)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun z _ => (hasFDerivAt_fromLog s z).hasFDerivWithinAt) (fromLog_injective s).injOn
    (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one, det_fromLogDeriv,
    abs_of_pos (Real.exp_pos _)] at h
  unfold transformedMass transformedDensity
  rw [h, ← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  by_cases hz : (s, z) ∈ transformedDomain C
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ A from hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ A from hz)]

/-- The deletion-window event in the open cube. The separate predecessor and successor
bounds express the constraints against the sentinels 1 and 0. -/
def deletionEvent (C : Comparisons P Q I) (s : ℝ) : Set (Coordinates P Q I) :=
  {z | 0 ≤ s ∧ (∀ i, z i ∈ Ioo 0 1) ∧
    (∀ p p', C.pre p p' → preCoord z p ≤ preCoord z p') ∧
    (∀ q q', C.post q q' → postCoord z q ≤ postCoord z q') ∧
    (∀ i i', C.inc i i' → incCoord z i ≤ incCoord z i') ∧
    (∀ p q, threshold s ≤ postCoord z q - preCoord z p) ∧
    (∀ p i, C.preInc p i → preCoord z p ≤ incCoord z i) ∧
    (∀ i q, C.incPost i q → incCoord z i ≤ postCoord z q) ∧
    (∀ p, preCoord z p ≤ Real.exp (-s)) ∧
    (∀ q, threshold s ≤ postCoord z q)}

private theorem exp_fromLog_factor (s a : ℝ) : Real.exp (a - s) = Real.exp a * Real.exp (-s) := by
  rw [sub_eq_add_neg, Real.exp_add]

private theorem gap_fromLog_iff (s a b : ℝ) :
    threshold s ≤ (1 - Real.exp (-b - s)) - Real.exp (a - s) ↔
      Real.exp a + Real.exp (-b) ≤ 1 := by
  rw [threshold, exp_fromLog_factor, exp_fromLog_factor]
  have he := Real.exp_pos (-s)
  constructor
  · intro h
    apply (mul_le_mul_iff_left₀ he).mp
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_right h he.le]

omit [Fintype P] [Fintype Q] [Fintype I] in
private theorem fromLog_ne_boundary (s : ℝ) {z : Coordinates P Q I}
    {C : Comparisons P Q I} (hz : (s, z) ∈ transformedDomain C) :
    (∀ p, preCoord (fromLog s z) p < Real.exp (-s)) ∧
      (∀ q, threshold s < postCoord (fromLog s z) q) := by
  refine ⟨fun p => ?_, fun q => ?_⟩
  · change Real.exp (preCoord z p - s) < Real.exp (-s)
    exact Real.exp_lt_exp.mpr (by linarith [hz.2.1 p])
  · change 1 - Real.exp (-s) < 1 - Real.exp (-postCoord z q - s)
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [hz.2.2.1 q])) _

omit [Fintype P] [Fintype Q] [Fintype I] in
private theorem fromLog_mem_deletionEvent (C : Comparisons P Q I) (s : ℝ)
    {z : Coordinates P Q I} (hz : (s, z) ∈ transformedDomain C) :
    fromLog s z ∈ deletionEvent C s := by
  have hstrict := fromLog_ne_boundary s hz
  rcases hz with ⟨hs, hp, hq, hi, hpp, hqq, hii, hgap, hpi, hiq⟩
  have h₀ : 0 ≤ threshold s := by
    rw [threshold, sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hs)
  have h₁ : Real.exp (-s) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hs)
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p => (hstrict.1 p).le, fun q => (hstrict.2 q).le⟩
  · intro j
    rcases j with p | (q | i)
    · exact ⟨Real.exp_pos _, (hstrict.1 p).trans_le h₁⟩
    · exact ⟨h₀.trans_lt (hstrict.2 q), sub_lt_self _ (Real.exp_pos _)⟩
    · exact hi i
  · intro p p' h
    exact Real.exp_le_exp.mpr (sub_le_sub_right (hpp p p' h) s)
  · intro q q' h
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hqq q q' h])) 1
  · exact hii
  · intro p q
    exact (gap_fromLog_iff s _ _).mpr (hgap p q)
  · exact hpi
  · intro i q h
    change incCoord z i ≤ 1 - Real.exp (-postCoord z q - s)
    linarith [hiq i q h]


private noncomputable def toLog (s : ℝ) (z : Coordinates P Q I) : Coordinates P Q I
  | .inl p => Real.log (preCoord z p) + s
  | .inr (.inl q) => -Real.log (1 - postCoord z q) - s
  | .inr (.inr i) => incCoord z i

omit [Fintype P] [Fintype Q] [Fintype I] in
private theorem fromLog_toLog (s : ℝ) {z : Coordinates P Q I}
    (hcube : ∀ i, z i ∈ Ioo 0 1) :
    fromLog s (toLog s z) = z := by
  funext j
  rcases j with p | (q | i)
  · change Real.exp (Real.log (preCoord z p) + s - s) = preCoord z p
    rw [add_sub_cancel_right, Real.exp_log (hcube (.inl p)).1]
  · change 1 - Real.exp (-(-Real.log (1 - postCoord z q) - s) - s) = postCoord z q
    rw [show -(-Real.log (1 - postCoord z q) - s) - s = Real.log (1 - postCoord z q) by ring,
      Real.exp_log (sub_pos.mpr (hcube (.inr (.inl q))).2), sub_sub_cancel]
  · rfl

omit [Fintype P] [Fintype Q] [Fintype I] in
private theorem toLog_mem_transformedDomain (C : Comparisons P Q I) (s : ℝ)
    {z : Coordinates P Q I} (hz : z ∈ deletionEvent C s)
    (hpn : ∀ p, preCoord z p ≠ Real.exp (-s)) (hqn : ∀ q, postCoord z q ≠ threshold s) :
    (s, toLog s z) ∈ transformedDomain C := by
  rcases hz with ⟨hs, hcube, hpp, hqq, hii, hgap, hpi, hiq, hpre, hpost⟩
  have inv := fromLog_toLog s hcube
  have ep (p : P) : Real.exp (preCoord (toLog s z) p - s) = preCoord z p :=
    congrFun inv (.inl p)
  have eq (q : Q) : 1 - Real.exp (-postCoord (toLog s z) q - s) = postCoord z q :=
    congrFun inv (.inr (.inl q))
  refine ⟨hs, ?_, ?_, fun i => hcube (.inr (.inr i)), ?_, ?_, hii, ?_, ?_, ?_⟩
  · intro p
    have h := lt_of_le_of_ne (hpre p) (hpn p)
    rw [← ep] at h
    have := Real.exp_lt_exp.mp h
    linarith
  · intro q
    have h := lt_of_le_of_ne (hpost q) (hqn q).symm
    rw [← eq, threshold] at h
    have he : Real.exp (-postCoord (toLog s z) q - s) < Real.exp (-s) := by linarith
    have := Real.exp_lt_exp.mp he
    linarith
  · intro p p' h
    have hh := hpp p p' h
    rw [← ep p, ← ep p'] at hh
    have := Real.exp_le_exp.mp hh
    linarith
  · intro q q' h
    have hh := hqq q q' h
    rw [← eq q, ← eq q'] at hh
    have he : Real.exp (-postCoord (toLog s z) q' - s) ≤
        Real.exp (-postCoord (toLog s z) q - s) := by linarith
    have := Real.exp_le_exp.mp he
    linarith
  · intro p q
    apply (gap_fromLog_iff s _ _).mp
    rw [ep, eq]
    exact hgap p q
  · intro p i h
    rw [ep]
    exact hpi p i h
  · intro i q h
    have hh := hiq i q h
    change Real.exp (-postCoord (toLog s z) q - s) ≤ 1 - incCoord z i
    linarith [eq q]

private theorem ae_coord_ne {J : Type*} [Fintype J] (j : J) (r : ℝ) :
    ∀ᵐ z : J → ℝ ∂volume, z j ≠ r := by
  classical
  rw [ae_iff]
  let A : J → Set ℝ := fun i => if i = j then {r} else univ
  have hsub : {z : J → ℝ | ¬ z j ≠ r} ⊆ Set.pi univ A := by
    intro z hz k _
    by_cases hk : k = j
    · subst k
      simpa [A] using (not_ne_iff.mp hz)
    · simp [A, hk]
  apply measure_mono_null hsub
  rw [volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A])

/-- The transformed fiber mass equals the Lebesgue volume of the deletion event.
The omitted sentinel boundaries are finite unions of null coordinate hyperplanes. -/
theorem transformedMass_eq_volume_deletionEvent (C : Comparisons P Q I) (s : ℝ) :
    transformedMass C s = volume (deletionEvent C s) := by
  rw [transformedMass_eq_volume_image]
  apply measure_congr
  have hp : ∀ᵐ z : Coordinates P Q I ∂volume, ∀ p, preCoord z p ≠ Real.exp (-s) :=
    eventually_all.mpr fun p => ae_coord_ne (J := P ⊕ Q ⊕ I) (.inl p) _
  have hq : ∀ᵐ z : Coordinates P Q I ∂volume, ∀ q, postCoord z q ≠ threshold s :=
    eventually_all.mpr fun q => ae_coord_ne (J := P ⊕ Q ⊕ I) (.inr (.inl q)) _
  filter_upwards [hp, hq] with z hpn hqn
  apply propext
  change z ∈ fromLog s '' {z | (s, z) ∈ transformedDomain C} ↔ z ∈ deletionEvent C s
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact fromLog_mem_deletionEvent C s hw
  · intro hz
    exact ⟨toLog s z, toLog_mem_transformedDomain C s hz hpn hqn, fromLog_toLog s hz.2.1⟩

theorem transformedMass_le_one (C : Comparisons P Q I) (s : ℝ) :
    transformedMass C s ≤ 1 := by
  rw [transformedMass_eq_volume_deletionEvent]
  have hsub : deletionEvent C s ⊆ Set.pi univ (fun _ => Ioo (0 : ℝ) 1) :=
    fun _ hz _ _ => hz.2.1 _
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  simp [Real.volume_Ioo]


/-- The transformed deletion volume in the original threshold coordinate, divided
by a positive normalizing constant. -/
noncomputable def deletionDensity (C : Comparisons P Q I) (Z y : ℝ) : ℝ :=
  (transformedMass C (-Real.log (1 - y))).toReal / Z

private theorem deletionDensity_integrable (C : Comparisons P Q I) {Z : ℝ} (hZ : 0 < Z) :
    IntegrableOn (deletionDensity C Z) (Ioo 0 1) := by
  have hm : Measurable (deletionDensity C Z) := by
    unfold deletionDensity
    exact ((measurable_transformedMass C).comp (by fun_prop)).ennreal_toReal.div_const _
  refine (integrable_const (1 / Z : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (transformedMass_le_one C (-Real.log (1 - y)))
  rw [ENNReal.toReal_one] at h
  rw [deletionDensity, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hZ.le)]
  exact div_le_div_of_nonneg_right h hZ.le

private theorem deletionDensity_threshold (C : Comparisons P Q I) (Z s : ℝ) :
    deletionDensity C Z (threshold s) = (transformedMass C s).toReal / Z := by
  unfold deletionDensity threshold
  rw [sub_sub_cancel, Real.log_exp, neg_neg]

private theorem deletionDensity_logConcave (C : Comparisons P Q I) {Z : ℝ} (hZ : 0 < Z)
    (s t a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    deletionDensity C Z (threshold s) ^ a * deletionDensity C Z (threshold t) ^ b ≤
      deletionDensity C Z (threshold (a * s + b * t)) := by
  have hfin : transformedMass C (a * s + b * t) ≠ ⊤ :=
    ((transformedMass_le_one C _).trans_lt ENNReal.one_lt_top).ne
  have h := ENNReal.toReal_mono hfin (transformedMass_rpow_mul_le C s t ha hb hab)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
  simp only [deletionDensity_threshold, Real.div_rpow ENNReal.toReal_nonneg hZ.le]
  rw [div_mul_div_comm, ← Real.rpow_add hZ, hab, Real.rpow_one]
  exact div_le_div_of_nonneg_right h hZ.le

/-- The matched-beta bound applied directly to the transformed deletion density.
Its mass and mean can be supplied by a layer-cake calculation for the deletion window. -/
theorem deletionDensity_secondMoment (C : Comparisons P Q I) {Z W : ℝ} (hZ : 0 < Z)
    (hW : W ∈ Ioc 0 1) (hmass : (∫ y in Ioo 0 1, deletionDensity C Z y) = 1)
    (hmean : (∫ y in Ioo 0 1, y * deletionDensity C Z y) = W / 2) :
    (∫ y in Ioo 0 1, y ^ 2 * deletionDensity C Z y) ≤ W ^ 2 / (2 + W) ∧
    ((∫ y in Ioo 0 1, y ^ 2 * deletionDensity C Z y) = W ^ 2 / (2 + W) ↔
      deletionDensity C Z =ᵐ[volume.restrict (Ioo 0 1)] betaOneDensity (2 / W - 1)) :=
  secondMoment_le_matchedBeta hW (deletionDensity_integrable C hZ) hmass hmean
    (fun s t _ _ a b => deletionDensity_logConcave C hZ s t a b)

end AiresKahn
