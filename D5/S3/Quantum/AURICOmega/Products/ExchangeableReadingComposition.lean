/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A consistent family composes by one binary operation iff it is the iterated rule. -/

import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRange

/-! Composition of the readings of a consistent family.

Let `f` be a consistent family of marginal readings and let `ε = flipValue f 2` be its value at two
flipped cells. The family is given by a probability measure on `[-1, 1]` with mean zero, whose
moments are the values at flipped cells. The integrals of `(1 - q) (q + ε) ^ 2` and of
`(1 + q) (q - ε) ^ 2` are nonnegative, so the value at three flipped cells lies between
`-ε (1 - ε)` and `ε (1 - ε)`. It equals `ε (1 - ε)` exactly when the measure is carried by `1` and
`-ε`. Then the family is the two-cell rule `F a b = a b + ε (1 - a) (1 - b)`, iterated over the
cells.

The same condition decides composition. The following are equivalent: two cells may be replaced by
two cells with the same two-cell reading, in the presence of any further cells; one binary operation
gives the reading of two blocks of cells from the readings of the blocks; the family is the iterated
two-cell rule with parameter `ε`; the measure is the two-point law with parameter `ε`; the value at
three flipped cells is `ε (1 - ε)`. The binary operation is then the two-cell rule on `[0, 1]`.

For every real `ε` the consistent families with the value `ε` at two flipped cells take at three
flipped cells exactly the values between `-ε (1 - ε)` and `ε (1 - ε)`. The nonnegative families
among them take exactly the values between `0` and `ε (1 - ε)`. -/

open scoped InnerProductSpace Quaternion NNReal
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers (flipValue_two_bounds)
open D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
  (twoCellRule iteratedReading iteratedReading_eq_div forall_isMarginalReading_iteratedReading_iff)

variable {N : ℕ} {μ : Measure ℝ}
  {f g : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}

/-- Two cells may be replaced by two cells with the same two-cell reading, in the presence of any
further cells, without a change of the reading. -/
def IsPairReplaceable
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) : Prop :=
  ∀ (N : ℕ) (p q p' q' : Fin 2 → unitary ℍ[ℝ]) (x y : Fin N → unitary ℍ[ℝ]),
    f 2 p q = f 2 p' q' →
      f (2 + N) (Fin.append p x) (Fin.append q y) = f (2 + N) (Fin.append p' x) (Fin.append q' y)

/-- One binary operation gives the reading of two blocks of cells from the readings of the
blocks. -/
def IsCompositional
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) : Prop :=
  ∃ F : ℝ → ℝ → ℝ, ∀ (N M : ℕ) (x y : Fin N → unitary ℍ[ℝ]) (x' y' : Fin M → unitary ℍ[ℝ]),
    f (N + M) (Fin.append x x') (Fin.append y y') = F (f N x y) (f M x' y')

/-- The measure of a consistent family, with the flip values as its moments. -/
private theorem exists_moments (hf : IsConsistentFamily f) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ q, q ∂μ = 0 ∧ (∀ N, f N = exchangeableReading μ N) ∧
      ∀ k, ∫ q, q ^ k ∂μ = flipValue f k := by
  obtain ⟨μ, hp, hμ, hm, h⟩ := hf.exists_measure
  exact ⟨μ, hp, hμ, hm, (h μ).mpr rfl, (hf.eq_exchangeableReading_iff hμ).mp ((h μ).mpr rfl)⟩

/-- A continuous function is integrable against a finite measure carried by `[-1, 1]`. -/
private theorem integrable_of_continuous [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable h μ := by
  have h' := hh.integrableOn_Icc (μ := μ) (a := -1) (b := 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h'

/-- Two consistent families with the same values at flipped cells are equal. -/
private theorem member_eq_of_flipValue_eq (hf : IsConsistentFamily f) (hg : IsConsistentFamily g)
    (h : ∀ k, flipValue f k = flipValue g k) (N : ℕ) : f N = g N := by
  rw [hf.eq_mixture, hg.eq_mixture, funext h]

/-- For `0 ≤ ε ≤ 1` the two-cell rule with parameter `ε`, iterated over the cells, is a consistent
family. -/
private theorem isConsistentFamily_iteratedReading {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsConsistentFamily (iteratedReading ε) := by
  lift ε to ℝ≥0 using h0
  have hμ := (ae_mem_Icc_twoPointLaw_iff ε).mpr (by exact_mod_cast h1)
  have h : iteratedReading ε = exchangeableReading (twoPointLaw ε) :=
    funext fun N => (exchangeableReading_twoPointLaw ε N).symm
  have hM := (forall_isMarginalReading_iteratedReading_iff ε).mpr ⟨ε.coe_nonneg, h1⟩ 1
  rw [h, isConsistentFamily_exchangeableReading_iff hμ]
  rw [h, isMarginalReading_exchangeableReading_iff hμ] at hM
  exact hM.resolve_left one_ne_zero

/-- The single-cell reading of `1` against `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]

/-- The iterated two-cell rule with parameter `ε` has the value `(ε + (-ε) ^ k) / (1 + ε)` at `k`
flipped cells. -/
private theorem flipValue_iteratedReading {ε : ℝ} (h0 : 0 ≤ ε) (k : ℕ) :
    flipValue (iteratedReading ε) k = (ε + (-ε) ^ k) / (1 + ε) := by
  rw [flipValue, iteratedReading_eq_div (by linarith)]
  simp [signFlip, kappa_one_neg_one]

/-- The iterated two-cell rule with parameter `ε` has the value `ε` at two flipped cells. -/
private theorem flipValue_iteratedReading_two {ε : ℝ} (h0 : 0 ≤ ε) :
    flipValue (iteratedReading ε) 2 = ε := by
  rw [flipValue_iteratedReading h0, div_eq_iff (by linarith)]
  ring

/-- The iterated two-cell rule with parameter `ε` has the value `ε (1 - ε)` at three flipped
cells. -/
private theorem flipValue_iteratedReading_three {ε : ℝ} (h0 : 0 ≤ ε) :
    flipValue (iteratedReading ε) 3 = ε * (1 - ε) := by
  rw [flipValue_iteratedReading h0, div_eq_iff (by linarith)]
  ring

/-- The difference between `ε (1 - ε)` and the value at three flipped cells is the integral of
`(1 - q) (q + ε) ^ 2`. -/
private theorem integral_eq_sub [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) {ε : ℝ}
    (h2 : ∫ q, q ^ 2 ∂μ = ε) :
    ∫ q, (1 - q) * (q + ε) ^ 2 ∂μ = ε * (1 - ε) - ∫ q, q ^ 3 ∂μ := by
  have e : ∀ q : ℝ, (1 - q) * (q + ε) ^ 2 =
      ε ^ 2 + (2 * ε - ε ^ 2) * q + (1 - 2 * ε) * q ^ 2 - q ^ 3 := fun q => by ring
  simp only [e]
  rw [integral_sub (integrable_of_continuous hμ (by fun_prop))
      (integrable_of_continuous hμ (by fun_prop)),
    integral_add (integrable_of_continuous hμ (by fun_prop))
      (integrable_of_continuous hμ (by fun_prop)),
    integral_add (integrable_of_continuous hμ (by fun_prop))
      (integrable_of_continuous hμ (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hm, h2]
  ring

/-- The function `(1 - q) (q + ε) ^ 2` is nonnegative almost everywhere for a measure carried by
`[-1, 1]`. -/
private theorem ae_nonneg (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (ε : ℝ) :
    0 ≤ᵐ[μ] fun q => (1 - q) * (q + ε) ^ 2 :=
  hμ.mono fun q hq => mul_nonneg (sub_nonneg.mpr hq.2) (sq_nonneg (q + ε))

/-- With the value `ε` at two flipped cells, the value of a consistent family at three flipped
cells is at most `ε (1 - ε)`. -/
theorem flipValue_three_le (hf : IsConsistentFamily f) :
    flipValue f 3 ≤ flipValue f 2 * (1 - flipValue f 2) := by
  obtain ⟨μ, hp, hμ, hm, -, hk⟩ := exists_moments hf
  have h := integral_nonneg_of_ae (ae_nonneg hμ (flipValue f 2))
  rw [integral_eq_sub hμ hm (hk 2), hk 3] at h
  linarith

/-- The reflection of the measure of a consistent family at zero gives a consistent family whose
value at `k` flipped cells is multiplied by `(-1) ^ k`. -/
private theorem exists_reflection (hf : IsConsistentFamily f) :
    ∃ g, IsConsistentFamily g ∧ ∀ k, flipValue g k = (-1) ^ k * flipValue f k := by
  obtain ⟨μ, hp, hμ, hm, -, hk⟩ := exists_moments hf
  have hn : AEMeasurable (fun q : ℝ => -q) μ := measurable_neg.aemeasurable
  have : IsProbabilityMeasure (μ.map fun q : ℝ => -q) :=
    (Measure.isProbabilityMeasure_map_iff hn).mpr hp
  have hν : ∀ᵐ q ∂μ.map fun q : ℝ => -q, q ∈ Set.Icc (-1 : ℝ) 1 :=
    (ae_map_iff hn measurableSet_Icc).mpr (hμ.mono fun q hq =>
      ⟨neg_le_neg hq.2, neg_le.mp hq.1⟩)
  refine ⟨_, (isConsistentFamily_exchangeableReading_iff hν).mpr ⟨probReal_univ, ?_⟩, fun k => ?_⟩
  · rw [integral_map hn (by fun_prop), integral_neg, hm, neg_zero]
  · rw [flipValue, exchangeableReading_one_signFlip, Finset.card_univ, Fintype.card_fin,
      integral_map hn (by fun_prop), ← hk k, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => neg_pow q k)

/-- With the value `ε` at two flipped cells, the value of a consistent family at three flipped
cells is at least `-ε (1 - ε)`. -/
theorem neg_le_flipValue_three (hf : IsConsistentFamily f) :
    -(flipValue f 2 * (1 - flipValue f 2)) ≤ flipValue f 3 := by
  obtain ⟨g, hg, hk⟩ := exists_reflection hf
  have h := flipValue_three_le hg
  rw [hk 2, hk 3] at h
  norm_num at h
  linarith

/-- The value of a consistent family at three flipped cells is `ε (1 - ε)`, where `ε` is the value
at two flipped cells, exactly when the family is the two-cell rule with parameter `ε`, iterated
over the cells. -/
theorem flipValue_three_eq_iff (hf : IsConsistentFamily f) :
    flipValue f 3 = flipValue f 2 * (1 - flipValue f 2) ↔
      ∀ N, f N = iteratedReading (flipValue f 2) N := by
  obtain ⟨h0, h1⟩ := flipValue_two_bounds hf
  constructor
  · intro h3
    refine member_eq_of_flipValue_eq hf (isConsistentFamily_iteratedReading h0 h1) fun k => ?_
    rw [flipValue_iteratedReading h0]
    obtain ⟨μ, hp, hμ, hm, -, hk⟩ := exists_moments hf
    have h2 := hk 2
    generalize flipValue f 2 = ε at h0 h1 h2 h3 ⊢
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg hμ ε)
      (integrable_of_continuous hμ (by fun_prop))).mp (by
        rw [integral_eq_sub hμ hm h2, hk 3, h3, sub_self])
    have he : (fun q : ℝ => q ^ k) =ᵐ[μ]
        fun q => (ε + (-ε) ^ k) / (1 + ε) + (1 - (-ε) ^ k) / (1 + ε) * q := hz.mono fun q hq => by
      have hε : 1 + ε ≠ 0 := by linarith
      rcases mul_eq_zero.mp hq with hq | hq
      · obtain rfl : q = 1 := by linarith
        field_simp
        ring
      · obtain rfl : q = -ε := by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp hq]
        field_simp
        ring
    rw [← hk k, integral_congr_ae he, integral_add (integrable_const _)
      (integrable_of_continuous hμ (by fun_prop)), integral_const_mul, hm, integral_const,
      probReal_univ, one_smul, mul_zero, add_zero]
  · intro h
    have h3 := flipValue_iteratedReading_three h0
    rwa [flipValue, ← h 3] at h3

/-- The members of at most two cells of a consistent family are those of the iterated two-cell rule
with the same value at two flipped cells. -/
private theorem member_eq_iteratedReading (hf : IsConsistentFamily f) (hN : N ≤ 2) :
    f N = iteratedReading (flipValue f 2) N := by
  obtain ⟨h0, h1⟩ := flipValue_two_bounds hf
  have hg := isConsistentFamily_iteratedReading h0 h1
  obtain ⟨μ, hp, hμ, -, h, hk⟩ := exists_moments hf
  obtain ⟨ν, hp', hν, -, h', hk'⟩ := exists_moments hg
  rw [h N, h' N, exchangeableReading_eq_iff hμ hν]
  intro m hm
  have hm2 : m ≤ 2 := hm.trans hN
  rw [hk, hk']
  interval_cases m
  · rw [hf.isFairMomentSequence.zero, hg.isFairMomentSequence.zero]
  · rw [hf.isFairMomentSequence.one, hg.isFairMomentSequence.one]
  · exact (flipValue_iteratedReading_two h0).symm

/-- The member of one cell is the single-cell reading. -/
private theorem member_one (hf : IsConsistentFamily f) (x y : Fin 1 → unitary ℍ[ℝ]) :
    f 1 x y = quaternionModel.kappa (x 0) (y 0) := by
  rw [member_eq_iteratedReading hf (by norm_num)]
  simp [iteratedReading, twoCellRule]

/-- The member of two cells is the two-cell rule applied to the single-cell readings. -/
private theorem member_two (hf : IsConsistentFamily f) (x y : Fin 2 → unitary ℍ[ℝ]) :
    f 2 x y = twoCellRule (flipValue f 2) (quaternionModel.kappa (x 0) (y 0))
      (quaternionModel.kappa (x 1) (y 1)) := by
  rw [member_eq_iteratedReading hf le_rfl]
  simp [iteratedReading, twoCellRule]

/-- The single-cell reading takes every value in `[0, 1]`. -/
private theorem exists_kappa_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u v : unitary ℍ[ℝ], quaternionModel.kappa u v = r := by
  have hf := isConsistentFamily_iteratedReading le_rfl zero_le_one
  have h := MarginalReadingRange.IsMarginalReading.range_eq_Icc le_rfl (hf.isMarginalReading 1)
  have hr' : r ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty
      fun A : Finset (Fin 1) => iteratedReading 0 1 1 (signFlip A)) 1 :=
    ⟨(Finset.inf'_le _ (Finset.mem_univ Finset.univ)).trans
      (hf.isFairMomentSequence.one.le.trans hr.1), hr.2⟩
  rw [← h] at hr'
  obtain ⟨⟨x, y⟩, hxy⟩ := hr'
  exact ⟨x 0, y 0, (member_one hf x y).symm.trans hxy⟩

/-- If two cells of a consistent family may be replaced by two cells with the same two-cell
reading, then the value at three flipped cells is `ε (1 - ε)`. -/
private theorem IsPairReplaceable.flipValue_three (hf : IsConsistentFamily f)
    (h : IsPairReplaceable f) : flipValue f 3 = flipValue f 2 * (1 - flipValue f 2) := by
  obtain ⟨u, v, huv⟩ := exists_kappa_eq (flipValue_two_bounds hf)
  have h2 : f 2 1 (signFlip Finset.univ) = f 2 ![u, 1] ![v, 1] := by
    rw [member_two hf ![u, 1] ![v, 1]]
    simp [huv, quaternionModel.kappa_self, twoCellRule, flipValue]
  have h3 := h 1 _ _ _ _ 1 (signFlip Finset.univ) h2
  have e1 : Fin.append (1 : Fin 2 → unitary ℍ[ℝ]) (1 : Fin 1 → unitary ℍ[ℝ]) = 1 := by
    funext a
    fin_cases a <;> rfl
  have e2 : Fin.append (signFlip (Finset.univ : Finset (Fin 2)))
      (signFlip (Finset.univ : Finset (Fin 1))) = signFlip Finset.univ := by
    funext a
    fin_cases a <;> rfl
  rw [e1, e2, hf.succ_of_eq 2 1 (Fin.append ![u, 1] 1)
    (Fin.append ![v, 1] (signFlip Finset.univ)) rfl, member_two hf] at h3
  refine Eq.trans h3 ?_
  change twoCellRule _ (quaternionModel.kappa u v) (quaternionModel.kappa 1 (-1)) = _
  rw [huv, kappa_one_neg_one, twoCellRule]
  ring

/-- Folding the two-cell rule from `b` composes the fold from one with `b`. -/
private theorem foldr_twoCellRule (ε b : ℝ) (l : List ℝ) :
    l.foldr (twoCellRule ε) b = twoCellRule ε (l.foldr (twoCellRule ε) 1) b := by
  induction l with
  | nil => simp [twoCellRule]
  | cons k l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [twoCellRule]
    ring

/-- The iterated two-cell rule composes the readings of two blocks of cells by the two-cell
rule. -/
private theorem iteratedReading_append (ε : ℝ) {N M : ℕ} (x y : Fin N → unitary ℍ[ℝ])
    (x' y' : Fin M → unitary ℍ[ℝ]) :
    iteratedReading ε (N + M) (Fin.append x x') (Fin.append y y') =
      twoCellRule ε (iteratedReading ε N x y) (iteratedReading ε M x' y') := by
  have e : (fun a => quaternionModel.kappa (Fin.append x x' a) (Fin.append y y' a)) =
      Fin.append (fun a => quaternionModel.kappa (x a) (y a))
        fun a => quaternionModel.kappa (x' a) (y' a) := by
    funext a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
  rw [iteratedReading, e, List.ofFn_fin_append, List.foldr_append, foldr_twoCellRule]
  rfl

/-- For a consistent family with the value `ε` at two flipped cells the following are equivalent:
two cells may be replaced by two cells with the same two-cell reading; one binary operation gives
the reading of two blocks of cells from the readings of the blocks; the family is the two-cell rule
with parameter `ε`, iterated over the cells; the family is given by the two-point law with
parameter `ε`; the value at three flipped cells is `ε (1 - ε)`. -/
theorem tfae_compositional (hf : IsConsistentFamily f) : List.TFAE [
    IsPairReplaceable f,
    IsCompositional f,
    ∀ N, f N = iteratedReading (flipValue f 2) N,
    ∀ N, f N = exchangeableReading (twoPointLaw (flipValue f 2).toNNReal) N,
    flipValue f 3 = flipValue f 2 * (1 - flipValue f 2)] := by
  tfae_have 1 → 5 := IsPairReplaceable.flipValue_three hf
  tfae_have 5 ↔ 3 := flipValue_three_eq_iff hf
  tfae_have 3 ↔ 4 := by
    simp only [exchangeableReading_twoPointLaw, Real.coe_toNNReal _ (flipValue_two_bounds hf).1]
  tfae_have 3 → 2 := fun h => ⟨twoCellRule (flipValue f 2), fun N M x y x' y' => by
    rw [h (N + M), h N, h M, iteratedReading_append]⟩
  tfae_have 2 → 1 := by
    rintro ⟨F, hF⟩ N p q p' q' x y h
    rw [hF, hF, h]
  tfae_finish

/-- If one binary operation gives the reading of two blocks of cells of a consistent family from the
readings of the blocks, then on `[0, 1]` it is the two-cell rule whose parameter is the value at
two flipped cells. -/
theorem operation_eq_twoCellRule (hf : IsConsistentFamily f) {F : ℝ → ℝ → ℝ}
    (hF : ∀ (N M : ℕ) (x y : Fin N → unitary ℍ[ℝ]) (x' y' : Fin M → unitary ℍ[ℝ]),
      f (N + M) (Fin.append x x') (Fin.append y y') = F (f N x y) (f M x' y'))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    F a b = twoCellRule (flipValue f 2) a b := by
  obtain ⟨u, v, rfl⟩ := exists_kappa_eq ha
  obtain ⟨u', v', rfl⟩ := exists_kappa_eq hb
  have h := hF 1 1 (fun _ => u) (fun _ => v) (fun _ => u') fun _ => v'
  rw [member_one hf, member_one hf] at h
  exact h.symm.trans (member_two hf _ _)

/-- A convex combination of two consistent families is a consistent family. -/
private theorem isConsistentFamily_convex (hf : IsConsistentFamily f) (hg : IsConsistentFamily g)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsConsistentFamily fun N x y => s * f N x y + t * g N x y where
  isMarginalReading N :=
    { translate := fun u v x y => by
        simp only [(hf.isMarginalReading N).translate, (hg.isMarginalReading N).translate]
      gram := fun n p c => by
        have h : ∑ i, ∑ j, c i * c j * (s * f N (p i) (p j) + t * g N (p i) (p j)) =
            s * ∑ i, ∑ j, c i * c j * f N (p i) (p j) +
              t * ∑ i, ∑ j, c i * c j * g N (p i) (p j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h]
        exact add_nonneg (mul_nonneg hs ((hf.isMarginalReading N).gram n p c))
          (mul_nonneg ht ((hg.isMarginalReading N).gram n p c))
      marginal := fun a v => by
        simp only [(hf.isMarginalReading N).marginal, (hg.isMarginalReading N).marginal]
        rw [← add_mul, hst, one_mul] }
  succ_of_eq N a x y h := by simp only [hf.succ_of_eq N a x y h, hg.succ_of_eq N a x y h]

/-- For `0 ≤ ε ≤ 1` the iterated two-cell rule with parameter `ε` is nonnegative. -/
private theorem iteratedReading_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (x y : Fin N → unitary ℍ[ℝ]) : 0 ≤ iteratedReading ε N x y := by
  unfold iteratedReading
  suffices h : ∀ l : List ℝ, (∀ k ∈ l, 0 ≤ k ∧ k ≤ 1) →
      0 ≤ l.foldr (twoCellRule ε) 1 ∧ l.foldr (twoCellRule ε) 1 ≤ 1 by
    refine (h _ fun k hk => ?_).1
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hk
    exact ⟨quaternionModel.kappa_nonneg _ _,
      TernaryComparisonProduct.kappa_le_one quaternionModel _ _⟩
  intro l hl
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨ha, hb⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨hc, hd⟩ := hl k List.mem_cons_self
    rw [List.foldr_cons, twoCellRule]
    have h2 := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)
    have h3 := mul_nonneg (sub_nonneg.mpr h1) h2
    exact ⟨by linarith [mul_nonneg h0 h2, mul_nonneg hc ha], by nlinarith⟩

/-- If `ε (1 - ε)` is nonnegative, then `0 ≤ ε ≤ 1`. -/
private theorem mem_Icc_of_mul_nonneg {ε : ℝ} (h : 0 ≤ ε * (1 - ε)) : ε ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [sq_nonneg ε], by nlinarith [sq_nonneg (1 - ε)]⟩

/-- For every real `ε` the values at three flipped cells of the consistent families with the value
`ε` at two flipped cells are exactly the numbers between `-ε (1 - ε)` and `ε (1 - ε)`; both sets are
empty for `ε` outside `[0, 1]`. -/
theorem flipValue_three_range {ε : ℝ} :
    {t : ℝ | ∃ f, IsConsistentFamily f ∧ flipValue f 2 = ε ∧ flipValue f 3 = t} =
      Set.Icc (-(ε * (1 - ε))) (ε * (1 - ε)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, hf, rfl, rfl⟩
    exact ⟨neg_le_flipValue_three hf, flipValue_three_le hf⟩
  intro r hr
  have hε := mem_Icc_of_mul_nonneg (neg_le_self_iff.mp (hr.1.trans hr.2))
  have hc : Convex ℝ {t : ℝ | ∃ f, IsConsistentFamily f ∧ flipValue f 2 = ε ∧
      flipValue f 3 = t} := by
    rintro _ ⟨f, hf, h2, rfl⟩ _ ⟨g, hg, h2', rfl⟩ s t hs ht hst
    refine ⟨_, isConsistentFamily_convex hf hg hs ht hst, ?_, rfl⟩
    change s * flipValue f 2 + t * flipValue g 2 = ε
    rw [h2, h2', ← add_mul, hst, one_mul]
  have hi := isConsistentFamily_iteratedReading hε.1 hε.2
  obtain ⟨g, hg, hk⟩ := exists_reflection hi
  refine hc.ordConnected.out ⟨g, hg, ?_, ?_⟩
    ⟨_, hi, flipValue_iteratedReading_two hε.1, flipValue_iteratedReading_three hε.1⟩ hr
  · rw [hk, flipValue_iteratedReading_two hε.1]
    norm_num
  · rw [hk, flipValue_iteratedReading_three hε.1]
    norm_num

/-- For every real `ε` the values at three flipped cells of the nonnegative consistent families with
the value `ε` at two flipped cells are exactly the numbers between `0` and `ε (1 - ε)`; both sets
are empty for `ε` outside `[0, 1]`. -/
theorem flipValue_three_range_of_nonneg {ε : ℝ} :
    {t : ℝ | ∃ f, IsConsistentFamily f ∧ (∀ N x y, 0 ≤ f N x y) ∧ flipValue f 2 = ε ∧
      flipValue f 3 = t} = Set.Icc 0 (ε * (1 - ε)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, hf, hn, rfl, rfl⟩
    exact ⟨hn 3 _ _, flipValue_three_le hf⟩
  intro r hr
  have hε := mem_Icc_of_mul_nonneg (hr.1.trans hr.2)
  have hc : Convex ℝ {t : ℝ | ∃ f, IsConsistentFamily f ∧ (∀ N x y, 0 ≤ f N x y) ∧
      flipValue f 2 = ε ∧ flipValue f 3 = t} := by
    rintro _ ⟨f, hf, hn, h2, rfl⟩ _ ⟨g, hg, hn', h2', rfl⟩ s t hs ht hst
    refine ⟨_, isConsistentFamily_convex hf hg hs ht hst, fun N x y =>
      add_nonneg (mul_nonneg hs (hn N x y)) (mul_nonneg ht (hn' N x y)), ?_, rfl⟩
    change s * flipValue f 2 + t * flipValue g 2 = ε
    rw [h2, h2', ← add_mul, hst, one_mul]
  have h1 := sub_nonneg.mpr hε.2
  refine hc.ordConnected.out
    ⟨_, isConsistentFamily_convex (isConsistentFamily_iteratedReading le_rfl zero_le_one)
      (isConsistentFamily_iteratedReading zero_le_one le_rfl) h1 hε.1 (sub_add_cancel _ _),
      fun _ x y => add_nonneg (mul_nonneg h1 (iteratedReading_nonneg le_rfl zero_le_one x y))
        (mul_nonneg hε.1 (iteratedReading_nonneg zero_le_one le_rfl x y)), ?_, ?_⟩
    ⟨_, isConsistentFamily_iteratedReading hε.1 hε.2, fun _ => iteratedReading_nonneg hε.1 hε.2,
      flipValue_iteratedReading_two hε.1, flipValue_iteratedReading_three hε.1⟩ hr
  · change (1 - ε) * flipValue (iteratedReading 0) 2 + ε * flipValue (iteratedReading 1) 2 = ε
    rw [flipValue_iteratedReading_two le_rfl, flipValue_iteratedReading_two zero_le_one]
    ring
  · change (1 - ε) * flipValue (iteratedReading 0) 3 + ε * flipValue (iteratedReading 1) 3 = 0
    rw [flipValue_iteratedReading_three le_rfl, flipValue_iteratedReading_three zero_le_one]
    ring

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
