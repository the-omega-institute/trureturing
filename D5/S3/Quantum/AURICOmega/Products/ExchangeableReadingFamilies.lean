/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consistent families of marginal readings are the mean-zero laws on [-1,1]. -/

import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
import D5.S3.Quantum.AURICOmega.Products.HausdorffMomentInterval

/-! Families of marginal readings that are consistent under restriction of the cells.

A consistent family has one marginal reading for every number of unit-quaternion cells, and
holding one of `N + 1` cells equal turns the reading of `N + 1` cells into the reading of the
other `N` cells. The consistent families are exactly the families `exchangeableReading μ` of the
probability measures `μ` with mean zero carried by `[-1, 1]`, and `μ` is unique. Its `k`-th moment
is the value of the family at `k` flipped cells, so consistent families also correspond one to one
to the real sequences that start with `1, 0` and give nonnegative weights `momentWeight`. -/

open scoped InnerProductSpace Quaternion Polynomial
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalComparison (mixture_eq_sum_flip)
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open D5.S3.Quantum.AURICOmega.Products.HausdorffMomentInterval (momentFunctional
  momentFunctional_X_pow momentWeight_eq_momentFunctional existsUnique_probabilityMeasure_iff
  measure_eq_of_moments_eq)

variable {N : ℕ} {f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}

/-- A family of marginal readings, one for every number of cells, such that holding one cell
equal turns the reading of `N + 1` cells into the reading of the other `N` cells. -/
structure IsConsistentFamily
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) : Prop where
  /-- Every member of the family is a marginal reading. -/
  isMarginalReading : ∀ N, IsMarginalReading (f N)
  /-- If two configurations of `N + 1` cells agree in cell `a`, their reading is the reading of
  the other `N` cells. -/
  succ_of_eq : ∀ (N : ℕ) (a : Fin (N + 1)) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x a = y a →
    f (N + 1) x y = f N (x ∘ a.succAbove) (y ∘ a.succAbove)

/-- The value of a family at `k` cells, all of them flipped. -/
def flipValue (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) (k : ℕ) : ℝ :=
  f k 1 (signFlip Finset.univ)

/-- The weight that a sequence `m` gives to a set of `s` among `N` cells: the binomial expansion
of `((1 + q) / 2) ^ (N - s) * ((1 - q) / 2) ^ s` with `m k` in place of `q ^ k`. -/
def momentWeight (m : ℕ → ℝ) (N s : ℕ) : ℝ :=
  (1 / 2) ^ N * HausdorffMomentInterval.momentWeight m N s

/-- A sequence that starts with `1, 0` and gives nonnegative weights. -/
structure IsFairMomentSequence (m : ℕ → ℝ) : Prop where
  /-- The term of order zero is one. -/
  zero : m 0 = 1
  /-- The term of order one is zero. -/
  one : m 1 = 0
  /-- All weights are nonnegative. -/
  nonneg : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s

/-- If a family has the restriction property, its value at a flip configuration depends only on
the number of flipped cells. The members need not be marginal readings. -/
theorem flip_eq_flipValue
    (hf : ∀ (N : ℕ) (a : Fin (N + 1)) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x a = y a →
      f (N + 1) x y = f N (x ∘ a.succAbove) (y ∘ a.succAbove)) :
    ∀ {N : ℕ} (A : Finset (Fin N)), f N 1 (signFlip A) = flipValue f A.card := by
  intro N
  induction N with
  | zero =>
    intro A
    obtain rfl : A = Finset.univ := Subsingleton.elim _ _
    rfl
  | succ N ih =>
    intro A
    by_cases hA : A = Finset.univ
    · subst hA
      rw [flipValue, Finset.card_univ, Fintype.card_fin]
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ A := by simpa [Finset.eq_univ_iff_forall] using hA
      set B : Finset (Fin N) := Finset.univ.filter fun b => a.succAbove b ∈ A with hB
      have hs : (signFlip A : Fin (N + 1) → unitary ℍ[ℝ]) ∘ a.succAbove = signFlip B := by
        funext b
        simp [signFlip, hB]
      have hc : B.card = A.card := by
        rw [← Finset.card_map a.succAboveEmb]
        congr 1
        ext b
        simp only [hB, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_succAboveEmb]
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact hc
        · intro hb
          obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (x := b) (y := a) fun h => ha (h ▸ hb)
          exact ⟨c, hb, rfl⟩
      rw [hf N a 1 (signFlip A) (by simp [signFlip, ha]), hs, ← hc, ← ih B]
      rfl

/-- The moment functional takes out constants. -/
private theorem functional_C_mul (m : ℕ → ℝ) (r : ℝ) (p : ℝ[X]) :
    momentFunctional m (Polynomial.C r * p) = r * momentFunctional m p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The weight as the value of the moment functional. -/
private theorem momentWeight_eq (m : ℕ → ℝ) {s : ℕ} (hs : s ≤ N) :
    momentWeight m N s =
      momentFunctional m ((Polynomial.C (1 / 2) * (1 + Polynomial.X)) ^ (N - s) *
        (Polynomial.C (1 / 2) * (1 - Polynomial.X)) ^ s) := by
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hs, ← Polynomial.C_pow,
    functional_C_mul, momentWeight, momentWeight_eq_momentFunctional]

/-- The polynomial in the parameter whose values are the independent-cell readings. -/
private def cellPolynomial (x y : Fin N → unitary ℍ[ℝ]) : ℝ[X] :=
  ∏ a, (Polynomial.C (quaternionModel.kappa (x a) (y a)) +
    Polynomial.C (1 - quaternionModel.kappa (x a) (y a)) * Polynomial.X)

/-- The mixture with the weights of a sequence applies the functional to the product of the
cells. -/
private theorem mixture_eq_functional (m : ℕ → ℝ) (x y : Fin N → unitary ℍ[ℝ]) :
    mixture (fun S => momentWeight m N S.card) x y = momentFunctional m (cellPolynomial x y) := by
  have h : ∀ a, Polynomial.C (quaternionModel.kappa (x a) (y a)) +
      Polynomial.C (1 - quaternionModel.kappa (x a) (y a)) * Polynomial.X =
      Polynomial.C ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ *
        (Polynomial.C (1 / 2) * (1 - Polynomial.X)) +
        Polynomial.C (1 / 2) * (1 + Polynomial.X) := fun a => by
    have hk : quaternionModel.kappa (x a) (y a) =
        1 / 2 + 1 / 2 * ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ := by
      change (1 + _) / 2 = _
      ring
    have h1 : 1 - quaternionModel.kappa (x a) (y a) =
        1 / 2 - 1 / 2 * ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ := by
      rw [hk]
      ring
    rw [h1, hk]
    simp only [map_add, map_sub, map_mul]
    ring
  rw [cellPolynomial, Finset.prod_congr rfl fun a _ => h a, Finset.prod_add,
    Finset.powerset_univ, map_sum, mixture]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff,
    Fintype.card_fin, ← map_prod, mul_assoc, functional_C_mul,
    momentWeight_eq m (by simpa using S.card_le_univ), mul_comm,
    mul_comm (_ ^ S.card) (_ ^ (N - S.card))]

/-- For every sequence, the mixtures with its weights take the value `m |A|` at the flip
configuration of a set `A` of cells. -/
theorem mixture_momentWeight_one_signFlip (m : ℕ → ℝ) (A : Finset (Fin N)) :
    mixture (fun S => momentWeight m N S.card) 1 (signFlip A) = m A.card := by
  have h : ∀ a, Polynomial.C (quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) a)
      (signFlip A a)) + Polynomial.C (1 - quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) a)
        (signFlip A a)) * Polynomial.X = if a ∈ A then Polynomial.X else 1 := fun a => by
    have h0 : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
      change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
      norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    unfold signFlip
    split_ifs
    · simp [h0]
    · simp [quaternionModel.kappa_self]
  rw [mixture_eq_functional, cellPolynomial, Finset.prod_congr rfl fun a _ => h a,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, momentFunctional_X_pow]

/-- For every sequence, the mixtures with its weights have the restriction property: if two
configurations of `N + 1` cells agree in cell `a`, their value is that of the other `N` cells. -/
theorem mixture_momentWeight_succ_of_eq (m : ℕ → ℝ) (a : Fin (N + 1))
    {x y : Fin (N + 1) → unitary ℍ[ℝ]} (h : x a = y a) :
    mixture (fun S => momentWeight m (N + 1) S.card) x y =
      mixture (fun S => momentWeight m N S.card) (x ∘ a.succAbove) (y ∘ a.succAbove) := by
  rw [mixture_eq_functional, mixture_eq_functional, cellPolynomial, cellPolynomial,
    Fin.prod_univ_succAbove _ a, h, quaternionModel.kappa_self]
  simp only [sub_self, map_zero, map_one, zero_mul, add_zero, one_mul, Function.comp_apply]

/-- For every sequence, the mixtures with its weights do not depend on the order of the
cells. -/
private theorem mixture_momentWeight_comp_perm (m : ℕ → ℝ) (σ : Equiv.Perm (Fin N))
    (x y : Fin N → unitary ℍ[ℝ]) :
    mixture (fun S => momentWeight m N S.card) (x ∘ σ) (y ∘ σ) =
      mixture (fun S => momentWeight m N S.card) x y := by
  rw [mixture_eq_functional, mixture_eq_functional]
  exact congrArg _ (Equiv.prod_comp σ fun a =>
    Polynomial.C (quaternionModel.kappa (x a) (y a)) +
      Polynomial.C (1 - quaternionModel.kappa (x a) (y a)) * Polynomial.X)

/-- The mixtures with the weights of a fair moment sequence form a consistent family. -/
theorem IsFairMomentSequence.isConsistentFamily {m : ℕ → ℝ} (hm : IsFairMomentSequence m) :
    IsConsistentFamily fun N => mixture fun S : Finset (Fin N) => momentWeight m N S.card where
  isMarginalReading N :=
    { translate := mixture_translate _
      gram := (gram_nonneg_mixture_iff _).mpr fun S =>
        hm.nonneg N _ (by simpa using S.card_le_univ)
      marginal := fun a v => by
        have h1 := momentFunctional_X_pow m 1
        have h0 := momentFunctional_X_pow m 0
        rw [pow_one, hm.one] at h1
        rw [pow_zero, hm.zero] at h0
        rw [mixture_eq_functional, cellPolynomial, Finset.prod_eq_single a (fun b _ hb => by
          rw [Pi.mulSingle_eq_of_ne hb, Pi.one_apply, quaternionModel.kappa_self]
          simp) (by simp), Pi.mulSingle_eq_same, Pi.one_apply, map_add, functional_C_mul, h1,
          ← mul_one (Polynomial.C _), functional_C_mul, h0]
        ring }
  succ_of_eq _ a _ _ h := mixture_momentWeight_succ_of_eq m a h

/-- Every member of a consistent family is the mixture of cell overlaps with the weights of the
sequence of flip values. -/
theorem IsConsistentFamily.eq_mixture (hf : IsConsistentFamily f) (N : ℕ) :
    f N = mixture fun S => momentWeight (flipValue f) N S.card := by
  funext x y
  rw [(hf.isMarginalReading N).eq_sum_flip, mixture_eq_sum_flip]
  simp only [flip_eq_flipValue hf.succ_of_eq, mixture_momentWeight_one_signFlip]

/-- The readings of a consistent family do not depend on the order of the cells. -/
theorem IsConsistentFamily.comp_perm (hf : IsConsistentFamily f) (σ : Equiv.Perm (Fin N))
    (x y : Fin N → unitary ℍ[ℝ]) : f N (x ∘ σ) (y ∘ σ) = f N x y := by
  rw [hf.eq_mixture, mixture_momentWeight_comp_perm]

/-- The flip values of a consistent family form a fair moment sequence. -/
theorem IsConsistentFamily.isFairMomentSequence (hf : IsConsistentFamily f) :
    IsFairMomentSequence (flipValue f) where
  zero := by
    have h := (hf.isMarginalReading 1).marginal 0 1
    rw [Pi.mulSingle_one, quaternionModel.kappa_self] at h
    have h' := flip_eq_flipValue hf.succ_of_eq (∅ : Finset (Fin 1))
    rw [(signFlip_eq_one_iff ∅).mpr rfl, h, Finset.card_empty] at h'
    exact h'.symm
  one := by
    have h := (hf.isMarginalReading 1).marginal 0 (-1)
    have e : Pi.mulSingle 0 (-1 : unitary ℍ[ℝ]) = signFlip (Finset.univ : Finset (Fin 1)) := by
      funext b
      obtain rfl := Subsingleton.elim b 0
      simp [signFlip]
    rw [e] at h
    refine h.trans ?_
    change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
    norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]
  nonneg N s hs := by
    obtain ⟨S, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hs)
    exact (gram_nonneg_mixture_iff _).mp (hf.eq_mixture N ▸ (hf.isMarginalReading N).gram) S

/-- The mixtures with the weights of a sequence form a consistent family exactly when the
sequence is a fair moment sequence. -/
theorem isConsistentFamily_mixture_iff (m : ℕ → ℝ) :
    IsConsistentFamily (fun N => mixture fun S : Finset (Fin N) => momentWeight m N S.card) ↔
      IsFairMomentSequence m := by
  refine ⟨fun h => ?_, IsFairMomentSequence.isConsistentFamily⟩
  have hm : flipValue (fun N => mixture fun S : Finset (Fin N) => momentWeight m N S.card) = m := by
    funext k
    rw [flipValue, mixture_momentWeight_one_signFlip, Finset.card_univ, Fintype.card_fin]
  exact hm ▸ h.isFairMomentSequence

/-- The consistent families are exactly the families of mixtures with the weights of a fair
moment sequence, and the sequence is unique. -/
theorem isConsistentFamily_iff
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) :
    IsConsistentFamily f ↔ ∃! m : ℕ → ℝ, IsFairMomentSequence m ∧
      ∀ N, f N = mixture fun S => momentWeight m N S.card := by
  constructor
  · intro hf
    refine ⟨flipValue f, ⟨hf.isFairMomentSequence, hf.eq_mixture⟩, fun m hm => ?_⟩
    funext k
    rw [flipValue, hm.2, mixture_momentWeight_one_signFlip, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨m, ⟨hm, hf⟩, -⟩
    obtain rfl : f = fun N => mixture fun S => momentWeight m N S.card := funext hf
    exact hm.isConsistentFamily

variable {μ : Measure ℝ}

/-- For a finite measure carried by `[-1, 1]` the mixture of the independent-cell readings is the
mixture with the weights of the sequence of moments. -/
theorem exchangeableReading_eq_mixture_momentWeight [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (N : ℕ) :
    exchangeableReading μ N = mixture fun S => momentWeight (fun k => ∫ q, q ^ k ∂μ) N S.card := by
  funext x y
  rw [exchangeableReading_eq_mixture hμ, mixture_eq_sum_flip, ← exchangeableReading_eq_mixture hμ,
    mixture_eq_sum_flip]
  simp only [exchangeableReading_one_signFlip, mixture_momentWeight_one_signFlip]

/-- For a finite measure carried by `[-1, 1]` the weights of the sequence of moments are the
integrals of `((1 + q) / 2) ^ (N - s) * ((1 - q) / 2) ^ s`. -/
theorem momentWeight_moments [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1)
    {s : ℕ} (hs : s ≤ N) :
    momentWeight (fun k => ∫ q, q ^ k ∂μ) N s =
      ∫ q, ((1 + q) / 2) ^ (N - s) * ((1 - q) / 2) ^ s ∂μ := by
  obtain ⟨S, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hs)
  exact congrFun (mixture_injective ((exchangeableReading_eq_mixture_momentWeight hμ N).symm.trans
    (exchangeableReading_eq_mixture hμ))) S

/-- For a measure carried by `[-1, 1]` the readings `exchangeableReading μ N` form a consistent
family exactly when the measure has total mass one and mean zero. -/
theorem isConsistentFamily_exchangeableReading_iff (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    IsConsistentFamily (exchangeableReading μ) ↔ μ.real Set.univ = 1 ∧ ∫ q, q ∂μ = 0 := by
  constructor
  · intro h
    simpa using (isMarginalReading_exchangeableReading_iff hμ).mp (h.isMarginalReading 1)
  · exact fun h => ⟨fun N => (isMarginalReading_exchangeableReading_iff hμ).mpr (Or.inr h),
      fun _ a _ _ => exchangeableReading_succ_of_eq μ a⟩

/-- The moments of a probability measure with mean zero carried by `[-1, 1]` form a fair moment
sequence. -/
theorem isFairMomentSequence_moments [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) :
    IsFairMomentSequence fun k => ∫ q, q ^ k ∂μ := by
  rw [← isConsistentFamily_mixture_iff]
  simp only [← exchangeableReading_eq_mixture_momentWeight hμ]
  exact (isConsistentFamily_exchangeableReading_iff hμ).mpr ⟨probReal_univ, hm⟩

/-- The readings of a consistent family are the readings of a measure carried by `[-1, 1]` exactly
when the moments of the measure are the flip values of the family. -/
theorem IsConsistentFamily.eq_exchangeableReading_iff (hf : IsConsistentFamily f)
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ N, f N = exchangeableReading μ N) ↔ ∀ k, ∫ q, q ^ k ∂μ = flipValue f k := by
  constructor
  · intro h k
    rw [flipValue, h, exchangeableReading_one_signFlip, Finset.card_univ, Fintype.card_fin]
  · intro h N
    have h1 : μ.real Set.univ = 1 := by
      simpa [hf.isFairMomentSequence.zero] using h 0
    have := isProbabilityMeasure_iff_real.mpr h1
    rw [hf.eq_mixture, exchangeableReading_eq_mixture_momentWeight hμ, funext h]

/-- A real sequence is a fair moment sequence exactly when its term of order one is zero and it is
the moment sequence of a unique probability measure carried by `[-1, 1]`. -/
theorem isFairMomentSequence_iff_existsUnique_measure (m : ℕ → ℝ) :
    IsFairMomentSequence m ↔ m 1 = 0 ∧ ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k := by
  have h : ∀ N s, 0 ≤ momentWeight m N s ↔ 0 ≤ HausdorffMomentInterval.momentWeight m N s :=
    fun N s => mul_nonneg_iff_of_pos_left (by positivity)
  rw [existsUnique_probabilityMeasure_iff]
  simp only [← h]
  exact ⟨fun hm => ⟨hm.one, hm.zero, hm.nonneg⟩, fun hm => ⟨hm.2.1, hm.1, hm.2.2⟩⟩

/-- Every consistent family is the family of readings of a probability measure with mean zero
carried by `[-1, 1]`, and no other measure carried by `[-1, 1]`, of whatever mass and mean, gives
the same readings. -/
theorem IsConsistentFamily.exists_measure (hf : IsConsistentFamily f) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ q, q ∂μ = 0 ∧ (∀ N, f N = exchangeableReading μ N) ∧
      ∀ ν : Measure ℝ, (∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1) →
        (∀ N, f N = exchangeableReading ν N) → ν = μ := by
  obtain ⟨h1, μ, ⟨hp, hμ, hm⟩, -⟩ :=
    (isFairMomentSequence_iff_existsUnique_measure _).mp hf.isFairMomentSequence
  refine ⟨μ, hp, hμ, by simpa [h1] using hm 1, (hf.eq_exchangeableReading_iff hμ).mpr hm,
    fun ν hν h => ?_⟩
  have hn := (hf.eq_exchangeableReading_iff hν).mp h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.mpr (by
    simpa [hf.isFairMomentSequence.zero] using hn 0)
  exact measure_eq_of_moments_eq hν hμ fun k => (hn k).trans (hm k).symm

/-- The consistent families are exactly the families of readings `exchangeableReading μ` of the
probability measures `μ` with mean zero carried by `[-1, 1]`, and the measure is unique. -/
theorem isConsistentFamily_iff_existsUnique_measure
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) :
    IsConsistentFamily f ↔ ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧ ∫ q, q ∂μ = 0 ∧
      ∀ N, f N = exchangeableReading μ N := by
  constructor
  · intro hf
    obtain ⟨μ, hp, hμ, h0, h, hu⟩ := hf.exists_measure
    exact ⟨μ, ⟨hp, hμ, h0, h⟩, fun ν hν => hu ν hν.2.1 hν.2.2.2⟩
  · rintro ⟨μ, ⟨hp, hμ, h0, h⟩, -⟩
    obtain rfl : f = exchangeableReading μ := funext h
    exact (isConsistentFamily_exchangeableReading_iff hμ).mpr ⟨probReal_univ, h0⟩

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
