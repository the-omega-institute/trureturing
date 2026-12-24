/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consistent families of marginal readings are the mean-zero laws on [-1,1], uniquely. -/

import D5.S3.Analysis.HausdorffMomentInterval
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings

/-! Families of marginal readings that are consistent under restriction of the cells.

A consistent family has one marginal reading for every number of unit-quaternion cells, and
holding one of `N + 1` cells equal turns the reading of `N + 1` cells into the reading of the
other `N` cells. The consistent families are exactly the families `exchangeableReading μ` of the
probability measures `μ` with mean zero carried by `[-1, 1]`, and no other measure on the real line
gives the same readings. The `k`-th moment of `μ` is the value of the family at `k` flipped cells,
so consistent families also correspond one to one to the real sequences that start with `1, 0` and
give nonnegative weights `momentWeight`. -/

open scoped InnerProductSpace Quaternion Polynomial
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalComparison (mixture_eq_sum_flip)
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open D5.S3.Analysis.HausdorffMomentInterval (momentFunctional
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
  (1 / 2) ^ N * Analysis.HausdorffMomentInterval.momentWeight m N s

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

/-- For a measure carried by `[-1, 1]` the readings `exchangeableReading μ N` form a consistent
family exactly when the measure has total mass one and mean zero. -/
theorem isConsistentFamily_exchangeableReading_iff (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    IsConsistentFamily (exchangeableReading μ) ↔ μ.real Set.univ = 1 ∧ ∫ q, q ∂μ = 0 := by
  constructor
  · intro h
    simpa using (isMarginalReading_exchangeableReading_iff hμ).mp (h.isMarginalReading 1)
  · exact fun h => ⟨fun N => (isMarginalReading_exchangeableReading_iff hμ).mpr (Or.inr h),
      fun _ a _ _ => exchangeableReading_succ_of_eq μ a⟩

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
  have h : ∀ N s, 0 ≤ momentWeight m N s ↔
      0 ≤ Analysis.HausdorffMomentInterval.momentWeight m N s :=
    fun N s => mul_nonneg_iff_of_pos_left (by positivity)
  rw [existsUnique_probabilityMeasure_iff]
  simp only [← h]
  exact ⟨fun hm => ⟨hm.one, hm.zero, hm.nonneg⟩, fun hm => ⟨hm.2.1, hm.1, hm.2.2⟩⟩

/-- If all even moments of `g` exist and are at most one, then `|g| ≤ 1` almost everywhere. -/
private theorem ae_abs_le_one {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hi : ∀ n : ℕ, Integrable (fun q => g q ^ (2 * n)) ν)
    (h : ∀ n : ℕ, ∫ q, g q ^ (2 * n) ∂ν ≤ 1) : ∀ᵐ q ∂ν, |g q| ≤ 1 := by
  have key (k : ℕ) : ν.real {q | 1 + 1 / ((k : ℝ) + 1) ≤ |g q|} = 0 := by
    set r : ℝ := 1 + 1 / ((k : ℝ) + 1)
    have hr : 1 < r := by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hb (n : ℕ) : ν.real {q | r ≤ |g q|} * r ^ (2 * n) ≤ 1 := by
      have h1 := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all ν fun q => (even_two_mul n).pow_nonneg (g q)) (hi n) (r ^ (2 * n))
      refine (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (h1.trans (h n)))
      refine measureReal_mono fun q hq => ?_
      have hq' : r ≤ |g q| := hq
      have h2 := pow_le_pow_left₀ (by linarith) hq' (2 * n)
      rwa [(even_two_mul n).pow_abs] at h2
    by_contra h0
    have hp : 0 < ν.real {q | r ≤ |g q|} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ν.real {q | r ≤ |g q|})
      (one_lt_pow₀ hr two_ne_zero)
    have h3 := hb n
    rw [pow_mul] at h3
    rw [div_lt_iff₀ hp] at hn
    linarith
  have hz : ∀ᵐ q ∂ν, ∀ k : ℕ, ¬ 1 + 1 / ((k : ℝ) + 1) ≤ |g q| :=
    ae_all_iff.2 fun k => by
      rw [ae_iff]
      simpa [measureReal_eq_zero_iff] using key k
  filter_upwards [hz] with q hq
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  linarith [not_le.1 (hq k)]

/-- The two-cell overlap of `1` and `i` is one half. -/
private theorem kappa_unitI : quaternionModel.kappa 1 unitI = 1 / 2 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), (unitI : ℍ[ℝ])⟫_ℝ) / 2 = 1 / 2
  simp [Quaternion.inner_def, unitI]

/-- The reading at the configurations `1` and `i` integrates a power of `(1 + q) / 2`. -/
private theorem reading_unitI (ρ : Measure ℝ) (N : ℕ) :
    exchangeableReading ρ N 1 (fun _ => unitI) = ∫ q, ((1 + q) / 2) ^ N ∂ρ := by
  unfold exchangeableReading independentReading
  congr 1
  funext q
  simp only [Pi.one_apply, kappa_unitI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Every measure on the real line that gives the readings of a consistent family is carried by
`[-1, 1]`. -/
theorem IsConsistentFamily.ae_mem_Icc_of_eq {ν : Measure ℝ} (hf : IsConsistentFamily f)
    (h : ∀ N, f N = exchangeableReading ν N) : ∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, μ, ⟨hp, hμ, hk⟩, -⟩ :=
    (isFairMomentSequence_iff_existsUnique_measure _).mp hf.isFairMomentSequence
  have h0 : ∫ q, q ∂μ = 0 := by simpa [h1] using hk 1
  have he (N : ℕ) : exchangeableReading ν N = exchangeableReading μ N := by
    rw [← h, (hf.eq_exchangeableReading_iff hμ).mpr hk]
  have hm (k : ℕ) : ∫ q, q ^ k ∂ν = ∫ q, q ^ k ∂μ := by
    rw [hk, flipValue, h, exchangeableReading_one_signFlip, Finset.card_univ, Fintype.card_fin]
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.mpr (by simpa using hm 0)
  have hint {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
    have h1 := hg.integrableOn_Icc (μ := μ) (a := -1) (b := 1)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h1
  have ht (N : ℕ) : ∫ q, ((1 + q) / 2) ^ N ∂ν = ∫ q, ((1 + q) / 2) ^ N ∂μ := by
    rw [← reading_unitI, ← reading_unitI, he]
  have hpos (N : ℕ) : 0 < ∫ q, ((1 + q) / 2) ^ N ∂μ := by
    have h1 : ∫ q, (1 / 2 : ℝ) ^ N * (1 + N * q) ∂μ ≤ ∫ q, ((1 + q) / 2) ^ N ∂μ := by
      refine integral_mono_ae (hint (by fun_prop)) (hint (by fun_prop)) (hμ.mono fun q hq => ?_)
      have := one_add_mul_le_pow (a := q) (by linarith [hq.1]) N
      calc (1 / 2 : ℝ) ^ N * (1 + N * q) ≤ (1 / 2) ^ N * (1 + q) ^ N := by gcongr
        _ = ((1 + q) / 2) ^ N := by rw [← mul_pow]; ring
    have h2 : ∫ q, (1 / 2 : ℝ) ^ N * (1 + N * q) ∂μ = (1 / 2) ^ N := by
      rw [integral_const_mul, integral_add (integrable_const _) (hint (by fun_prop)),
        integral_const_mul, h0]
      simp
    exact (by positivity : (0 : ℝ) < (1 / 2) ^ N).trans_le (h2 ▸ h1)
  have hle {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ q ∈ Set.Icc (-1 : ℝ) 1, g q ≤ 1) :
      ∫ q, g q ∂μ ≤ 1 := by
    simpa using integral_mono_ae (hint hg) (integrable_const 1) (hμ.mono hb)
  have hhalf := ae_abs_le_one (ν := ν) (g := fun q => (1 + q) / 2)
    (fun n => by
      by_contra hn
      exact (hpos (2 * n)).ne' ((ht _).symm.trans (integral_undef hn)))
    (fun n => (ht _).trans_le (hle (by fun_prop) fun q hq =>
      pow_le_one₀ (by linarith [hq.1]) (by linarith [hq.2])))
  have habs := ae_abs_le_one (ν := ν) (g := fun q => q)
    (fun n => Integrable.of_bound (by fun_prop) (3 ^ (2 * n)) (hhalf.mono fun q hq => by
      rw [abs_le] at hq
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg q) (abs_le.2 ⟨by linarith, by linarith⟩) _))
    (fun n => (hm _).trans_le (hle (by fun_prop) fun q hq => by
      rw [← (even_two_mul n).pow_abs]
      exact pow_le_one₀ (abs_nonneg q) (abs_le.2 hq)))
  exact habs.mono fun q hq => abs_le.1 hq

/-- Every consistent family is the family of readings of a probability measure with mean zero
carried by `[-1, 1]`, and no other measure on the real line gives the same readings. -/
theorem IsConsistentFamily.exists_measure (hf : IsConsistentFamily f) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ q, q ∂μ = 0 ∧ ∀ ν : Measure ℝ, (∀ N, f N = exchangeableReading ν N) ↔ ν = μ := by
  obtain ⟨h1, μ, ⟨hp, hμ, hm⟩, -⟩ :=
    (isFairMomentSequence_iff_existsUnique_measure _).mp hf.isFairMomentSequence
  refine ⟨μ, hp, hμ, by simpa [h1] using hm 1, fun ν => ⟨fun h => ?_, fun e =>
    e ▸ (hf.eq_exchangeableReading_iff hμ).mpr hm⟩⟩
  have hν := hf.ae_mem_Icc_of_eq h
  have hn := (hf.eq_exchangeableReading_iff hν).mp h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_iff_real.mpr (by
    simpa [hf.isFairMomentSequence.zero] using hn 0)
  exact measure_eq_of_moments_eq hν hμ fun k => (hn k).trans (hm k).symm

/-- The consistent families are exactly the families of readings `exchangeableReading μ` of the
probability measures `μ` with mean zero carried by `[-1, 1]`, and no other measure on the real line
gives the same readings. -/
theorem isConsistentFamily_iff_exists_measure
    (f : (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) :
    IsConsistentFamily f ↔ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧ ∫ q, q ∂μ = 0 ∧
      ∀ ν : Measure ℝ, (∀ N, f N = exchangeableReading ν N) ↔ ν = μ := by
  refine ⟨IsConsistentFamily.exists_measure, ?_⟩
  rintro ⟨μ, hp, hμ, h0, h⟩
  obtain rfl : f = exchangeableReading μ := funext ((h μ).mpr rfl)
  exact (isConsistentFamily_exchangeableReading_iff hμ).mpr ⟨probReal_univ, h0⟩

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
