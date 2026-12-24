/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-cell value of a consistent family decides its ends, rigidity and least ranks. -/

import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes

/-! The two-cell member of a consistent family of marginal readings.

Let `f` be a consistent family and let `ε = flipValue f 2` be its value at two flipped cells. The
family is given by a unique probability measure on `[-1, 1]` with mean zero, and `ε` is the second
moment of this measure. Hence `0 ≤ ε ≤ 1`. The member of `N` cells is the product reading exactly
when `N ≤ 1` or `ε = 0`, and it is the tensor reading exactly when `N ≤ 1` or `ε = 1`. The
two-cell member decides the member of `N` cells exactly when `N ≤ 2`, `ε = 0` or `ε = 1`, and the
same holds if only nonnegative families are compared. If `0 < ε < 1`, two nonnegative families have
the same two-cell member as `f`. One is the two-cell rule with parameter `ε`, iterated over the
cells, with the positive value `ε (1 - ε)` at three flipped cells. The other is the mixture of the
product readings with weight `1 - ε` and the tensor readings with weight `ε`, with the value zero
at three flipped cells. The member of `N ≥ 3` cells determines that value, so at least one of the
two families differs from `f` at every `N ≥ 3`.

For `N ≥ 1` the least feature dimension of the member of `N` cells is `1 + 4 ^ N` if `ε = 1` and
`5 ^ N` otherwise. The members of at most two cells are nonnegative. No nonnegative marginal
reading of `N` cells has a feature map of smaller dimension than the member of `N` cells exactly
when `N = 1`, or `N = 2` and `ε = 1`. For `N = 0` the zero reading is a marginal reading with a
feature map into dimension zero, while the member is the constant one. For `N = 2` the least
dimension among the nonnegative marginal readings is `17`. For `N ≥ 3` the sets `∅`, all cells but
the first, all cells but the last, and the first and the last cell form a linear code, and the
reading of its code law has the least feature dimension `17 + 2 * 4 ^ (N - 1)`, which is smaller
than `1 + 4 ^ N`. -/

open scoped InnerProductSpace Quaternion NNReal symmDiff
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound (rankFactor rank_lower_bound_dim)
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes (isLeast_feature_dim_iff)
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank (tensorReading)
open D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
  (iteratedReading iteratedReading_eq_div forall_isMarginalReading_iteratedReading_iff)

variable {N : ℕ} {μ : Measure ℝ}
  {f g : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}

/-- The measure of a consistent family, with the flip values as its moments. -/
private theorem exists_moments (hf : IsConsistentFamily f) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ q, q ∂μ = 0 ∧ (∀ N, f N = exchangeableReading μ N) ∧
      ∀ k, ∫ q, q ^ k ∂μ = flipValue f k := by
  obtain ⟨μ, hp, hμ, hm, h⟩ := hf.exists_measure
  exact ⟨μ, hp, hμ, hm, (h μ).mpr rfl, (hf.eq_exchangeableReading_iff hμ).mp ((h μ).mpr rfl)⟩

/-- The square is integrable against a finite measure carried by `[-1, 1]`. -/
private theorem integrable_sq [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun q : ℝ => q ^ 2) μ :=
  Integrable.of_mem_Icc 0 1 (by fun_prop)
    (hμ.mono fun q hq => ⟨sq_nonneg q, by nlinarith [hq.1, hq.2]⟩)

/-- A probability measure carried by `[-1, 1]` gives no mass to `(-1, 1)` exactly when its second
moment is one. -/
private theorem Ioo_eq_zero_iff [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    μ (Set.Ioo (-1) 1) = 0 ↔ ∫ q, q ^ 2 ∂μ = 1 := by
  have hi := (integrable_const (μ := μ) (1 : ℝ)).sub (integrable_sq hμ)
  have h0 : 0 ≤ᵐ[μ] (fun _ => (1 : ℝ)) - fun q : ℝ => q ^ 2 := hμ.mono fun q hq => by
    simp only [Pi.zero_apply, Pi.sub_apply]
    nlinarith [hq.1, hq.2]
  have h := integral_eq_zero_iff_of_nonneg_ae h0 hi
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (integrable_sq hμ), integral_const, probReal_univ,
    one_smul, sub_eq_zero, eq_comm] at h
  rw [h, measure_eq_zero_iff_ae_notMem]
  refine Filter.eventually_congr (hμ.mono fun q hq => ?_)
  simp only [Set.mem_Ioo, Pi.sub_apply, Pi.zero_apply]
  constructor
  · intro hq'
    by_contra hne
    refine hq' ⟨lt_of_le_of_ne hq.1 fun h => hne ?_, lt_of_le_of_ne hq.2 fun h => hne ?_⟩
    · rw [← h]
      norm_num
    · rw [h]
      norm_num
  · rintro h1 ⟨h2, h3⟩
    nlinarith

/-- The value of a consistent family at two flipped cells lies between zero and one. -/
theorem flipValue_two_bounds (hf : IsConsistentFamily f) :
    0 ≤ flipValue f 2 ∧ flipValue f 2 ≤ 1 := by
  obtain ⟨μ, hp, hμ, -, -, hk⟩ := exists_moments hf
  rw [← hk 2]
  refine ⟨integral_nonneg fun q => sq_nonneg q, ?_⟩
  have h := integral_mono_ae (integrable_sq hμ) (integrable_const (1 : ℝ))
    (hμ.mono fun q hq => by nlinarith [hq.1, hq.2] : ∀ᵐ q ∂μ, q ^ 2 ≤ (1 : ℝ))
  simpa using h

/-- The member of `N` cells of a consistent family is the product reading exactly when `N ≤ 1` or
the value at two flipped cells is zero. -/
theorem member_eq_productReading_iff (hf : IsConsistentFamily f) :
    f N = productReading N ↔ N ≤ 1 ∨ flipValue f 2 = 0 := by
  obtain ⟨μ, hp, hμ, hm, h, hk⟩ := exists_moments hf
  rw [h, exchangeableReading_eq_productReading_iff hμ hm, ← hk 2,
    integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg q) (integrable_sq hμ)]
  exact or_congr_right (Filter.eventually_congr (Filter.Eventually.of_forall fun q => by simp))

/-- The member of `N` cells of a consistent family is the tensor reading exactly when `N ≤ 1` or
the value at two flipped cells is one. -/
theorem member_eq_tensorReading_iff (hf : IsConsistentFamily f) :
    f N = tensorReading N ↔ N ≤ 1 ∨ flipValue f 2 = 1 := by
  obtain ⟨μ, hp, hμ, hm, h, hk⟩ := exists_moments hf
  rw [h, exchangeableReading_eq_tensorReading_iff hμ hm, ← hk 2, ← Ioo_eq_zero_iff hμ]

/-- The members of `N` cells of two consistent families agree exactly when the families have the
same values at up to `N` flipped cells. -/
private theorem member_eq_iff (hf : IsConsistentFamily f) (hg : IsConsistentFamily g) :
    g N = f N ↔ ∀ m ≤ N, flipValue g m = flipValue f m := by
  obtain ⟨μ, hp, hμ, -, h1, hk⟩ := exists_moments hf
  obtain ⟨ν, hp', hν, -, h2, hk'⟩ := exists_moments hg
  rw [h1, h2, exchangeableReading_eq_iff hν hμ]
  simp only [hk, hk']

/-- The members of at most two cells of two consistent families agree if the families have the
same value at two flipped cells. -/
private theorem member_eq_of_le_two (hf : IsConsistentFamily f) (hg : IsConsistentFamily g)
    (h : flipValue g 2 = flipValue f 2) (hN : N ≤ 2) : g N = f N := by
  refine (member_eq_iff hf hg).mpr fun m hm => ?_
  have hm2 : m ≤ 2 := hm.trans hN
  interval_cases m
  · rw [hf.isFairMomentSequence.zero, hg.isFairMomentSequence.zero]
  · rw [hf.isFairMomentSequence.one, hg.isFairMomentSequence.one]
  · exact h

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

/-- The iterated two-cell rule with parameter `ε` has the value `(ε + (-ε) ^ k) / (1 + ε)` at `k`
flipped cells. -/
private theorem flipValue_iteratedReading {ε : ℝ} (h0 : 0 ≤ ε) (k : ℕ) :
    flipValue (iteratedReading ε) k = (ε + (-ε) ^ k) / (1 + ε) := by
  have hk : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
    change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
    norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [flipValue, iteratedReading_eq_div (by linarith)]
  simp [signFlip, hk]

/-- The member of `N` cells of a consistent family is nonnegative exactly when the values at up to
`N` flipped cells are nonnegative. -/
private theorem member_nonneg_iff (hf : IsConsistentFamily f) :
    (∀ x y, 0 ≤ f N x y) ↔ ∀ m ≤ N, 0 ≤ flipValue f m := by
  obtain ⟨μ, hp, hμ, -, h, hk⟩ := exists_moments hf
  rw [h, exchangeableReading_nonneg_iff hμ]
  simp only [hk]

/-- For `0 ≤ ε ≤ 1` the iterated two-cell rule with parameter `ε` is nonnegative. -/
private theorem iteratedReading_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (x y : Fin N → unitary ℍ[ℝ]) : 0 ≤ iteratedReading ε N x y := by
  refine (member_nonneg_iff (isConsistentFamily_iteratedReading h0 h1)).mpr (fun m _ => ?_) x y
  rw [flipValue_iteratedReading h0]
  refine div_nonneg ?_ (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero]
    linarith
  · have h := neg_abs_le ((-ε) ^ m)
    rw [abs_pow, abs_neg, abs_of_nonneg h0] at h
    linarith [pow_le_of_le_one h0 h1 hm.ne']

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

/-- If `N ≤ 2` or the value at two flipped cells is zero or one, two consistent families with the
same two-cell member have the same member of `N` cells. -/
private theorem member_eq_of_two_eq (hf : IsConsistentFamily f) (hg : IsConsistentFamily g)
    (h2 : g 2 = f 2) (h : N ≤ 2 ∨ flipValue f 2 = 0 ∨ flipValue f 2 = 1) : g N = f N := by
  have h2' : flipValue g 2 = flipValue f 2 := congrFun (congrFun h2 1) _
  rcases h with h | h | h
  · exact member_eq_of_le_two hf hg h2' h
  · rw [(member_eq_productReading_iff hf).mpr (Or.inr h),
      (member_eq_productReading_iff hg).mpr (Or.inr (h2'.trans h))]
  · rw [(member_eq_tensorReading_iff hf).mpr (Or.inr h),
      (member_eq_tensorReading_iff hg).mpr (Or.inr (h2'.trans h))]

/-- For a consistent family the following are equivalent: the two-cell member decides the member of
`N` cells among all consistent families; it decides the member of `N` cells among the nonnegative
consistent families; `N ≤ 2` or the value at two flipped cells is zero or one. -/
theorem tfae_determined_by_two (hf : IsConsistentFamily f) : List.TFAE [
    ∀ g, IsConsistentFamily g → g 2 = f 2 → g N = f N,
    ∀ g, IsConsistentFamily g → (∀ (M : ℕ) (x y : Fin M → unitary ℍ[ℝ]), 0 ≤ g M x y) →
      g 2 = f 2 → g N = f N,
    N ≤ 2 ∨ flipValue f 2 = 0 ∨ flipValue f 2 = 1] := by
  tfae_have 1 → 2 := fun h g hg _ => h g hg
  tfae_have 3 → 1 := fun h _ hg h2 => member_eq_of_two_eq hf hg h2 h
  tfae_have 2 → 3 := by
    intro h
    by_contra! hne
    obtain ⟨hN, hne0, hne1⟩ := hne
    obtain ⟨h0, h1⟩ := flipValue_two_bounds hf
    have h3 : ∀ g, IsConsistentFamily g → (∀ (M : ℕ) (x y : Fin M → unitary ℍ[ℝ]), 0 ≤ g M x y) →
        flipValue g 2 = flipValue f 2 → flipValue g 3 = flipValue f 3 := fun g hg hn h2 =>
      (member_eq_iff hf hg).mp (h g hg hn (member_eq_of_le_two hf hg h2 le_rfl)) 3 hN
    have hε : 1 + flipValue f 2 ≠ 0 := by linarith
    have ha := h3 _ (isConsistentFamily_iteratedReading h0 h1)
      (fun _ => iteratedReading_nonneg h0 h1) (by
        rw [flipValue_iteratedReading h0, div_eq_iff hε]
        ring)
    have hk : ∀ k, flipValue (fun N x y => (1 - flipValue f 2) * iteratedReading 0 N x y +
        flipValue f 2 * iteratedReading 1 N x y) k =
        (1 - flipValue f 2) * ((0 + (-0) ^ k) / (1 + 0)) +
          flipValue f 2 * ((1 + (-1) ^ k) / (1 + 1)) := fun k => by
      rw [← flipValue_iteratedReading le_rfl, ← flipValue_iteratedReading zero_le_one]
      rfl
    have hb := h3 _ (isConsistentFamily_convex
      (isConsistentFamily_iteratedReading le_rfl zero_le_one)
      (isConsistentFamily_iteratedReading zero_le_one le_rfl) (sub_nonneg.mpr h1) h0
      (sub_add_cancel _ _)) (fun _ x y => add_nonneg
        (mul_nonneg (sub_nonneg.mpr h1) (iteratedReading_nonneg le_rfl zero_le_one x y))
        (mul_nonneg h0 (iteratedReading_nonneg zero_le_one le_rfl x y))) (by
          rw [hk]
          norm_num)
    rw [hk] at hb
    norm_num at hb
    rw [← hb, flipValue_iteratedReading h0, div_eq_iff hε] at ha
    have hpos := lt_of_le_of_ne h0 hne0.symm
    have hlt := lt_of_le_of_ne h1 hne1
    nlinarith [mul_pos hpos (mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1 + flipValue f 2))]
  tfae_finish

/-- For `N ≥ 1` the least dimension of a real Euclidean space carrying a feature map of the member
of `N` cells of a consistent family is `1 + 4 ^ N` if the value at two flipped cells is one and
`5 ^ N` otherwise. -/
theorem member_least_feature_rank (hf : IsConsistentFamily f) (hN : 1 ≤ N) :
    IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
      ∀ x y, f N x y = ⟪φ x, φ y⟫_ℝ} (if flipValue f 2 = 1 then 1 + 4 ^ N else 5 ^ N) := by
  obtain ⟨μ, hp, hμ, hm, h, hk⟩ := exists_moments hf
  have hr := exchangeableReading_least_feature_rank hμ hm hN
  simp only [Ioo_eq_zero_iff hμ, hk 2, ← h] at hr
  exact hr

/-- For `N ≥ 3` cells the empty set, all cells but the first, all cells but the last, and the
first and the last cell form a linear code that covers every cell. -/
private theorem exists_code (hN : 3 ≤ N) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧ ∑ S ∈ K, 4 ^ S.card = 17 + 2 * 4 ^ (N - 1) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : Fin N, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    ⟨⟨0, by omega⟩, ⟨N - 1, by omega⟩, ⟨1, by omega⟩, by simp; omega, by simp, by simp; omega⟩
  have hs : (Finset.univ.erase a) ∆ (Finset.univ.erase b) = {a, b} := by
    ext t
    by_cases h1 : t = a <;> by_cases h2 : t = b <;> simp_all [Finset.mem_symmDiff]
  have hs1 : (Finset.univ.erase a) ∆ {a, b} = Finset.univ.erase b := by
    rw [← hs, symmDiff_symmDiff_cancel_left]
  have hs2 : (Finset.univ.erase b) ∆ {a, b} = Finset.univ.erase a := by
    rw [← hs, symmDiff_comm (Finset.univ.erase a), symmDiff_symmDiff_cancel_left]
  refine ⟨{∅, {a, b}, Finset.univ.erase a, Finset.univ.erase b}, by simp, ?_, fun t => ?_, ?_⟩
  · intro S hS T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT ⊢
    rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl <;>
      simp [← Finset.bot_eq_empty, hs, hs1, hs2, symmDiff_comm {a, b},
        symmDiff_comm (Finset.univ.erase b) (Finset.univ.erase a)]
  · by_cases h : t = a
    · exact ⟨{a, b}, by simp, by simp [h]⟩
    · exact ⟨Finset.univ.erase a, by simp, by simp [h]⟩
  · have h1 : ∅ ∉ ({{a, b}, Finset.univ.erase a, Finset.univ.erase b} :
        Finset (Finset (Fin N))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.insert_nonempty _ _).ne_empty.symm,
        (Finset.ne_empty_of_mem (a := b) (by simp [hab.symm])).symm,
        (Finset.ne_empty_of_mem (a := a) (by simp [hab])).symm⟩
    have h2 : ({a, b} : Finset (Fin N)) ∉ ({Finset.univ.erase a, Finset.univ.erase b} :
        Finset (Finset (Fin N))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by simpa using Finset.ext_iff.mp h a,
        fun h => by simpa using Finset.ext_iff.mp h b⟩
    have h3 : (Finset.univ.erase a : Finset (Fin N)) ≠ Finset.univ.erase b := fun h => by
      simpa [hab] using Finset.ext_iff.mp h a
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3, Finset.card_pair hab,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_empty]
    ring

/-- For `N ≥ 3` there is a nonnegative marginal reading of `N` cells with least feature dimension
`17 + 2 * 4 ^ (N - 1)`, and every feature map of the member of `N` cells of a consistent family
has a larger dimension. -/
theorem exists_marginalReading_rank_lt (hN : 3 ≤ N) :
    ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
      IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
        ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ} (17 + 2 * 4 ^ (N - 1)) ∧
      ∀ f, IsConsistentFamily f → ∀ (r : ℕ)
        (φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)),
        (∀ x y, f N x y = ⟪φ x, φ y⟫_ℝ) → 17 + 2 * 4 ^ (N - 1) < r := by
  obtain ⟨K, hK0, hK, hcov, hrank⟩ := exists_code hN
  have hc := (isFairLaw_codeLaw_iff hK).mpr hcov
  have hκ := hc.isMarginalReading_mixture
  refine ⟨mixture (codeLaw K), hκ, fun x y => (Finset.le_inf' _ _ fun A _ => ?_).trans
    (hκ.isLeast.2 ⟨(x, y), rfl⟩), ?_, fun f hf r φ hφ => ?_⟩
  · rw [mixture_one_flip_codeLaw hK0 hK]
    split_ifs <;> norm_num
  · rw [← hrank, ← rank_codeLaw]
    exact MarginalReadingFeatureRank.least_feature_rank hc.nonneg
  · have h := (member_least_feature_rank hf (by omega : 1 ≤ N)).2 ⟨φ, hφ⟩
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
    have h4 : 0 < 4 ^ n := by positivity
    have h45 : 4 ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by norm_num) n
    rw [show n + 3 - 1 = n + 2 by omega]
    simp only [pow_add] at h ⊢
    split_ifs at h <;> omega

/-- The members of at most two cells of a consistent family are nonnegative. In every dimension in
which some nonnegative marginal reading of `N` cells has a feature map, the member of `N` cells has
a feature map of at most that dimension, exactly when `N = 1`, or `N = 2` and the value at two
flipped cells is one. For `N = 0` the zero reading has a feature map into dimension zero and the
member, the constant one, has none. -/
theorem member_least_rank_iff (hf : IsConsistentFamily f) :
    (N ≤ 2 → ∀ x y, 0 ≤ f N x y) ∧
      ((∀ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
        IsMarginalReading κ → (∀ x y, 0 ≤ κ x y) →
          ∀ (r : ℕ) (φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)),
            (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
              ∃ r' ≤ r, ∃ ψ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r'),
                ∀ x y, f N x y = ⟪ψ x, ψ y⟫_ℝ) ↔
        N = 1 ∨ N = 2 ∧ flipValue f 2 = 1) := by
  refine ⟨fun hN => ?_, fun h => ?_, ?_⟩
  · refine (member_nonneg_iff hf).mpr fun m hm => ?_
    have hm2 : m ≤ 2 := hm.trans hN
    interval_cases m
    · rw [hf.isFairMomentSequence.zero]
      exact zero_le_one
    · exact hf.isFairMomentSequence.one.ge
    · exact (flipValue_two_bounds hf).1
  · rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | hN | rfl | hN
    · have hz : IsFairLaw fun _ : Finset (Fin 0) => (0 : ℝ) :=
        ⟨fun _ => le_rfl, fun a => a.elim0, fun a => a.elim0⟩
      obtain ⟨r', hr', ψ, hψ⟩ := h _ hz.isMarginalReading_mixture (fun x y => by simp [mixture]) 0
        (fun _ => 0) (fun x y => by simp [mixture])
      obtain rfl : r' = 0 := by omega
      have h1 := hf.isFairMomentSequence.zero
      rw [flipValue, hψ, Subsingleton.elim (ψ 1) 0, inner_zero_left] at h1
      exact absurd h1 zero_ne_one
    · exact Or.inl hN
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hne
      obtain ⟨κ, hκ, h0, φ, hφ⟩ := (isLeast_feature_dim_iff (N := 2)).mpr
        ⟨2, le_rfl, by norm_num, by norm_num⟩ |>.1
      obtain ⟨r', hr', ψ, hψ⟩ := h κ hκ h0 _ φ hφ
      have hl := (member_least_feature_rank hf (N := 2) (by norm_num)).2 ⟨ψ, hψ⟩
      rw [ite_eq_right hne] at hl
      norm_num [rankFactor] at hr' hl
      omega
    · obtain ⟨κ, hκ, h0, ⟨⟨φ, hφ⟩, -⟩, hlt⟩ := exists_marginalReading_rank_lt hN
      obtain ⟨r', hr', ψ, hψ⟩ := h κ hκ h0 _ φ hφ
      exact absurd (hlt f hf r' ψ hψ) (not_lt.mpr hr')
  · intro hN κ hκ h0 r φ hφ
    have hN1 : 1 ≤ N := by omega
    refine ⟨_, ?_, (member_least_feature_rank hf hN1).1⟩
    have hl := rank_lower_bound_dim hN1 hκ h0 hφ
    rcases hN with rfl | ⟨rfl, h1⟩
    · norm_num [rankFactor] at hl ⊢
      exact hl
    · rw [ite_eq_left h1]
      norm_num [rankFactor] at hl ⊢
      exact hl

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
