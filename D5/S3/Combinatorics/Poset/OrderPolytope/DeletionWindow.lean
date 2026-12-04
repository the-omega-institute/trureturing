/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Logarithmic coordinates give a log-concave deletion-window mass. -/
import D5.S3.Arith.AbsoluteValues.Heights.PrekopaLeindler
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace AiresKahn

/-- The comparison relations within the three blocks and from the predecessor block
to the incomparable block and from the incomparable block to the successor block. -/
structure Comparisons (P Q I : Type*) where
  pre : P → P → Prop
  post : Q → Q → Prop
  inc : I → I → Prop
  preInc : P → I → Prop
  incPost : I → Q → Prop

abbrev Coordinates (P Q I : Type*) := P ⊕ Q ⊕ I → ℝ

abbrev preCoord {P Q I : Type*} (z : Coordinates P Q I) (p : P) := z (.inl p)
abbrev postCoord {P Q I : Type*} (z : Coordinates P Q I) (q : Q) := z (.inr (.inl q))
abbrev incCoord {P Q I : Type*} (z : Coordinates P Q I) (i : I) := z (.inr (.inr i))

/-- Joint support of the transformed deletion window. The last two conditions are the
exponential forms of the comparisons with incomparable coordinates. -/
def transformedDomain {P Q I : Type*} (C : Comparisons P Q I) :
    Set (ℝ × Coordinates P Q I) :=
  {w | 0 ≤ w.1 ∧
    (∀ p, preCoord w.2 p < 0) ∧
    (∀ q, 0 < postCoord w.2 q) ∧
    (∀ i, 0 < incCoord w.2 i ∧ incCoord w.2 i < 1) ∧
    (∀ p p', C.pre p p' → preCoord w.2 p ≤ preCoord w.2 p') ∧
    (∀ q q', C.post q q' → postCoord w.2 q ≤ postCoord w.2 q') ∧
    (∀ i i', C.inc i i' → incCoord w.2 i ≤ incCoord w.2 i') ∧
    (∀ p q, Real.exp (preCoord w.2 p) + Real.exp (-postCoord w.2 q) ≤ 1) ∧
    (∀ p i, C.preInc p i → Real.exp (preCoord w.2 p - w.1) ≤ incCoord w.2 i) ∧
    (∀ i q, C.incPost i q → Real.exp (-postCoord w.2 q - w.1) ≤ 1 - incCoord w.2 i)}

/-- A weighted average preserves an exponential upper bound with an affine right-hand side. -/
private theorem exp_mix_le {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : Real.exp x ≤ u) (hy : Real.exp y ≤ v) :
    Real.exp (a * x + b * y) ≤ a * u + b * v :=
  (convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

theorem convex_transformedDomain {P Q I : Type*} (C : Comparisons P Q I) :
    Convex ℝ (transformedDomain C) := by
  intro x hx y hy a b ha hb hab
  simp only [transformedDomain, mem_ofPred_eq] at hx hy ⊢
  rcases hx with ⟨hx0, hxp, hxq, hxi, hxpp, hxqq, hxii, hxgap, hxpi, hxiq⟩
  rcases hy with ⟨hy0, hyp, hyq, hyi, hypp, hyqq, hyii, hygap, hypi, hyiq⟩
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change a * preCoord x.2 p + b * preCoord y.2 p < 0
    have h := (convex_Iio (0 : ℝ)) (hxp p) (hyp p) ha hb hab
    exact h
  · intro q
    change 0 < a * postCoord x.2 q + b * postCoord y.2 q
    exact (convex_Ioi (0 : ℝ)) (hxq q) (hyq q) ha hb hab
  · intro i
    change a * incCoord x.2 i + b * incCoord y.2 i ∈ Ioo (0 : ℝ) 1
    exact (convex_Ioo (0 : ℝ) 1) (hxi i) (hyi i) ha hb hab
  · intro p p' hp
    exact add_le_add (mul_le_mul_of_nonneg_left (hxpp p p' hp) ha)
      (mul_le_mul_of_nonneg_left (hypp p p' hp) hb)
  · intro q q' hq
    exact add_le_add (mul_le_mul_of_nonneg_left (hxqq q q' hq) ha)
      (mul_le_mul_of_nonneg_left (hyqq q q' hq) hb)
  · intro i i' hi
    exact add_le_add (mul_le_mul_of_nonneg_left (hxii i i' hi) ha)
      (mul_le_mul_of_nonneg_left (hyii i i' hi) hb)
  · intro p q
    change Real.exp (a * preCoord x.2 p + b * preCoord y.2 p) +
      Real.exp (-(a * postCoord x.2 q + b * postCoord y.2 q)) ≤ 1
    rw [show -(a * postCoord x.2 q + b * postCoord y.2 q) =
      a * (-postCoord x.2 q) + b * (-postCoord y.2 q) by ring]
    have hp := exp_mix_le ha hb hab (le_refl <| Real.exp (preCoord x.2 p))
      (le_refl <| Real.exp (preCoord y.2 p))
    have hq := exp_mix_le ha hb hab (le_refl <| Real.exp (-postCoord x.2 q))
      (le_refl <| Real.exp (-postCoord y.2 q))
    linarith [mul_le_mul_of_nonneg_left (hxgap p q) ha,
      mul_le_mul_of_nonneg_left (hygap p q) hb]
  · intro p i hpi
    change Real.exp ((a * preCoord x.2 p + b * preCoord y.2 p) - (a * x.1 + b * y.1)) ≤
      a * incCoord x.2 i + b * incCoord y.2 i
    rw [show a * preCoord x.2 p + b * preCoord y.2 p - (a * x.1 + b * y.1) =
      a * (preCoord x.2 p - x.1) + b * (preCoord y.2 p - y.1) by ring]
    exact exp_mix_le ha hb hab (hxpi p i hpi) (hypi p i hpi)
  · intro i q hiq
    change Real.exp (-(a * postCoord x.2 q + b * postCoord y.2 q) - (a * x.1 + b * y.1)) ≤
      1 - (a * incCoord x.2 i + b * incCoord y.2 i)
    rw [show -(a * postCoord x.2 q + b * postCoord y.2 q) - (a * x.1 + b * y.1) =
      a * (-postCoord x.2 q - x.1) + b * (-postCoord y.2 q - y.1) by ring]
    have h := exp_mix_le ha hb hab (hxiq i q hiq) (hyiq i q hiq)
    linarith

theorem measurableSet_transformedDomain {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]
    (C : Comparisons P Q I) : MeasurableSet (transformedDomain C) := by
  unfold transformedDomain
  measurability

/-- The logarithm of the change-of-variables density in the transformed window. -/
noncomputable def logWeight {P Q I : Type*} [Fintype P] [Fintype Q] :
    (ℝ × Coordinates P Q I) →ₗ[ℝ] ℝ where
  toFun w := (∑ p, (preCoord w.2 p - w.1)) + ∑ q, (-postCoord w.2 q - w.1)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add]
    have distribute (u v a b : ℝ) : u + v - (a + b) = (u - a) + (v - b) := by ring
    simp_rw [distribute, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← mul_neg, ← mul_sub, ← Finset.mul_sum, ← mul_add]

/-- The transformed density with its value set to zero off the joint support. -/
noncomputable def transformedDensity {P Q I : Type*} [Fintype P] [Fintype Q]
    (C : Comparisons P Q I) (w : ℝ × Coordinates P Q I) : ℝ≥0∞ :=
  (transformedDomain C).indicator (fun w => ENNReal.ofReal (Real.exp (logWeight w))) w

theorem measurable_transformedDensity {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]
    (C : Comparisons P Q I) : Measurable (transformedDensity C) := by
  apply Measurable.indicator _ (measurableSet_transformedDomain C)
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (show Measurable (logWeight : (_ × Coordinates P Q I) → ℝ)
      by change Measurable (fun w : ℝ × Coordinates P Q I =>
           (∑ p, (preCoord w.2 p - w.1)) + ∑ q, (-postCoord w.2 q - w.1))
         fun_prop))

private theorem indicator_exp_linear_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hA : Convex ℝ A) (L : E →ₗ[ℝ] ℝ)
    (x y : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (A.indicator (fun z => ENNReal.ofReal (Real.exp (L z))) x) ^ a *
      (A.indicator (fun z => ENNReal.ofReal (Real.exp (L z))) y) ^ b ≤
      A.indicator (fun z => ENNReal.ofReal (Real.exp (L z))) (a • x + b • y) := by
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hA hx hy ha.le hb.le hab),
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_nonneg _) _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      rw [mul_comm (L x) a, mul_comm (L y) b]
    · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

/-- The unnormalized transformed window mass at logarithmic threshold `s`. -/
noncomputable def transformedMass {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]
    (C : Comparisons P Q I) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Coordinates P Q I, transformedDensity C (s, z)

theorem measurable_transformedMass {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]
    (C : Comparisons P Q I) : Measurable (transformedMass C) :=
  (measurable_transformedDensity C).lintegral_prod_right'

/-- Multiplicative log-concavity of the transformed fiber mass, including zero fibers. -/
theorem transformedMass_rpow_mul_le {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]
    (C : Comparisons P Q I) (s t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    transformedMass C s ^ a * transformedMass C t ^ b ≤ transformedMass C (a * s + b * t) := by
  let e : EuclideanSpace ℝ (P ⊕ Q ⊕ I) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (P ⊕ Q ⊕ I))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin _)
  have hPL : HasPrekopaLeindler (volume : Measure (Coordinates P Q I)) :=
    HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ _).symm
      (PiLp.volume_preserving_toLp _) (PiLp.volume_preserving_ofLp _).measurable
      (HasPrekopaLeindler.of_measurePreserving e.toLinearEquiv e.measurePreserving
        e.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _))
  have hmeas (u : ℝ) : Measurable (fun z => transformedDensity C (u, z)) :=
    (measurable_transformedDensity C).comp measurable_prodMk_left
  exact hPL a b ha hb hab _ _ _ (hmeas s) (hmeas t) (hmeas _) fun x y =>
    indicator_exp_linear_le (convex_transformedDomain C) logWeight (s, x) (t, y) ha hb hab

end AiresKahn
