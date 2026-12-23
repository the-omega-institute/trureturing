/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marginal readings of N >= 1 unit-quaternion cells are the joint laws of N fair bits. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReading
import D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity

/-! Classification of the marginal readings of several unit-quaternion cells.

The marginal readings of `N` cells are exactly the functions
`∑ S, c S * ∏ a ∈ S, ⟪x a, y a⟫` whose weights `c` on the sets of cells are nonnegative and give
every cell total weight one half both on the sets that contain it and on the sets that do not.
For `N ≥ 1` these weights are the joint laws of `N` fair bits. The weights are determined by the
reading. For all weights, the mixture is invariant under simultaneous two-sided translation of
both configurations. Its finite Gram forms are all nonnegative exactly when every weight is
nonnegative. A flip configuration is the configuration of ones exactly when its set is empty. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading

variable {N : ℕ}

/-- The function of two configurations attached to weights on the sets of cells:
`∑ S, c S * ∏ a ∈ S, ⟪x a, y a⟫`. -/
def mixture (c : Finset (Fin N) → ℝ) (x y : Fin N → unitary ℍ[ℝ]) : ℝ :=
  ∑ S, c S * ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ

/-- Weights on the sets of cells that are nonnegative and give every cell total weight one half
both on the sets that contain it and on the sets that do not. -/
structure IsFairLaw (c : Finset (Fin N) → ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ S, 0 ≤ c S
  /-- The sets that contain a given cell have total weight one half. -/
  sum_mem : ∀ a, ∑ S with a ∈ S, c S = 1 / 2
  /-- The sets that do not contain a given cell have total weight one half. -/
  sum_notMem : ∀ a, ∑ S with a ∉ S, c S = 1 / 2

/-- Multiplying a kernel with nonnegative Gram forms by the overlaps of quaternions keeps the
Gram forms nonnegative. -/
private theorem gram_inner_mul_nonneg {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * K i j) (q : Fin n → ℍ[ℝ])
    (c : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * (⟪q i, q j⟫_ℝ * K i j) := by
  have h := add_nonneg (add_nonneg (add_nonneg (hK fun i => c i * (q i).re)
    (hK fun i => c i * (q i).imI)) (hK fun i => c i * (q i).imJ)) (hK fun i => c i * (q i).imK)
  refine h.trans_eq ?_
  simp only [← Finset.sum_add_distrib, inner_eq_components]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every finite Gram form of a product of cell overlaps over a set of cells is nonnegative. -/
theorem gram_prod_inner_nonneg (S : Finset (Fin N)) (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ])
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ∏ a ∈ S, ⟪(p i a : ℍ[ℝ]), (p j a : ℍ[ℝ])⟫_ℝ := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact gram_inner_mul_nonneg _ ih (fun i => (p i a : ℍ[ℝ])) c

/-- The product of the cell signs of one set over another set is the sign of their
intersection. -/
private theorem prod_sign (S A : Finset (Fin N)) :
    ∏ a ∈ S, (if a ∈ A then (-1 : ℝ) else 1) = (-1) ^ (S ∩ A).card := by
  rw [Finset.prod_ite_mem, Finset.prod_const]

/-- The overlap of two flip configurations in one cell is the product of the two cell signs. -/
private theorem inner_flip (A B : Finset (Fin N)) (a : Fin N) :
    ⟪(signFlip A a : ℍ[ℝ]), (signFlip B a : ℍ[ℝ])⟫_ℝ =
      (if a ∈ A then -1 else 1) * (if a ∈ B then -1 else 1) := by
  unfold signFlip
  split_ifs <;> simp [Unitary.coe_neg, inner_neg_left, inner_neg_right]

/-- A flip configuration is the configuration of ones exactly when its set is empty. -/
theorem signFlip_eq_one_iff (A : Finset (Fin N)) : signFlip A = 1 ↔ A = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have h1 := congrArg (fun x : Fin N → unitary ℍ[ℝ] => ((x a : unitary ℍ[ℝ]) : ℍ[ℝ]).re) h
    simp only [signFlip, ha, ite_true, Pi.one_apply, Unitary.coe_neg, OneMemClass.coe_one,
      QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one] at h1
    norm_num at h1
  · rintro rfl
    funext a
    simp [signFlip]

/-- The value at two flip configurations: the weights summed with the product of the signs. -/
private theorem mixture_flip_flip (c : Finset (Fin N) → ℝ) (A B : Finset (Fin N)) :
    mixture c (signFlip A) (signFlip B) =
      ∑ S, c S * ((-1) ^ (S ∩ A).card * (-1) ^ (S ∩ B).card) := by
  simp only [mixture, inner_flip, Finset.prod_mul_distrib, prod_sign]

/-- The value at a flip configuration: the weights summed with the signs `(-1) ^ |S ∩ A|`. -/
theorem mixture_one_flip (c : Finset (Fin N) → ℝ) (A : Finset (Fin N)) :
    mixture c 1 (signFlip A) = ∑ S, c S * (-1) ^ (S ∩ A).card := by
  rw [← (signFlip_eq_one_iff ∅).mpr rfl, mixture_flip_flip]
  simp only [Finset.inter_empty, Finset.card_empty, pow_zero, one_mul]

/-- Orthogonality of the sign characters of the sets of cells. -/
private theorem sum_sign_mul_sign (S T : Finset (Fin N)) :
    ∑ A : Finset (Fin N), (-1 : ℝ) ^ (S ∩ A).card * (-1) ^ (T ∩ A).card =
      if S = T then 2 ^ N else 0 := by
  have h : ∀ A : Finset (Fin N), (-1 : ℝ) ^ (S ∩ A).card * (-1) ^ (T ∩ A).card =
      ∏ a ∈ A, ((if a ∈ S then -1 else 1) * (if a ∈ T then -1 else 1)) := by
    intro A
    rw [Finset.prod_mul_distrib, prod_sign, prod_sign, Finset.inter_comm A S,
      Finset.inter_comm A T]
  simp only [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hST
  · subst hST
    have h2 : ∀ a : Fin N,
        (1 : ℝ) + (if a ∈ S then -1 else 1) * (if a ∈ S then -1 else 1) = 2 := by
      intro a
      split_ifs <;> norm_num
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨a, ha⟩ := not_forall.mp fun h' => hST (Finset.ext h')
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp_all

/-- The signed double sum over the flip configurations recovers one weight. -/
theorem sum_flip_mixture (c : Finset (Fin N) → ℝ) (T : Finset (Fin N)) :
    ∑ A : Finset (Fin N), ∑ B : Finset (Fin N),
        (-1) ^ (T ∩ A).card * (-1) ^ (T ∩ B).card * mixture c (signFlip A) (signFlip B) =
      4 ^ N * c T := by
  have key : ∀ S, ∑ A : Finset (Fin N), ∑ B : Finset (Fin N),
      (-1 : ℝ) ^ (T ∩ A).card * (-1) ^ (T ∩ B).card *
        (c S * ((-1) ^ (S ∩ A).card * (-1) ^ (S ∩ B).card)) =
      c S * (if T = S then 2 ^ N else 0) ^ 2 := by
    intro S
    rw [← sum_sign_mul_sign, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    ring
  simp only [mixture_flip_flip, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun S _ => key S]
  simp only [ite_pow, mul_ite]
  rw [← pow_mul, mul_comm N 2, pow_mul]
  norm_num
  ring

/-- The signed sum over the flip configurations of the values against the configuration of
ones recovers one weight. -/
theorem sum_mixture_one_flip (c : Finset (Fin N) → ℝ) (T : Finset (Fin N)) :
    ∑ A : Finset (Fin N), (-1) ^ (T ∩ A).card * mixture c 1 (signFlip A) = 2 ^ N * c T := by
  have key : ∀ S, ∑ A : Finset (Fin N), (-1 : ℝ) ^ (T ∩ A).card * (c S * (-1) ^ (S ∩ A).card) =
      c S * if T = S then 2 ^ N else 0 := by
    intro S
    rw [← sum_sign_mul_sign, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  simp only [mixture_one_flip, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun S _ => key S]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The weights are determined by the function they define. -/
theorem mixture_injective : Function.Injective (mixture (N := N)) := by
  intro c d h
  funext T
  have h1 := sum_flip_mixture c T
  rw [h, sum_flip_mixture d T] at h1
  exact (mul_left_cancel₀ (pow_ne_zero N (by norm_num)) h1).symm

/-- The mixture is invariant under simultaneous two-sided translation of both configurations,
for all weights. -/
theorem mixture_translate (c : Finset (Fin N) → ℝ) (g h x y : Fin N → unitary ℍ[ℝ]) :
    mixture c (g * x * h) (g * y * h) = mixture c x y := by
  have hi : ∀ u v w z : unitary ℍ[ℝ],
      ⟪((u * w * v : unitary ℍ[ℝ]) : ℍ[ℝ]), ((u * z * v : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ =
        ⟪(w : ℍ[ℝ]), (z : ℍ[ℝ])⟫_ℝ := fun u v w z => by
    have h1 := QuaternionTwoPointHomogeneity.kappa_mul_mul u v w z
    simp only [quaternionModel] at h1
    linarith
  simp only [mixture, Pi.mul_apply, hi]

/-- Every finite Gram form of the mixture is nonnegative exactly when all weights are
nonnegative. -/
theorem gram_nonneg_mixture_iff (c : Finset (Fin N) → ℝ) :
    (∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c' : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c' i * c' j * mixture c (p i) (p j)) ↔ ∀ S, 0 ≤ c S := by
  constructor
  · intro h T
    have h' := gram_nonneg_of_fintype h signFlip fun A => (-1 : ℝ) ^ (T ∩ A).card
    rw [sum_flip_mixture] at h'
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h'
  · intro hc n p c'
    have h : ∑ i, ∑ j, c' i * c' j * mixture c (p i) (p j) =
        ∑ S, c S * ∑ i, ∑ j, c' i * c' j * ∏ a ∈ S, ⟪(p i a : ℍ[ℝ]), (p j a : ℍ[ℝ])⟫_ℝ := by
      simp only [mixture, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (hc S) (gram_prod_inner_nonneg S n p c')

/-- The mixture of a fair law is a marginal reading. -/
theorem IsFairLaw.isMarginalReading_mixture {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) :
    IsMarginalReading (mixture c) where
  translate := mixture_translate c
  gram := (gram_nonneg_mixture_iff c).mpr hc.nonneg
  marginal a v := by
    have hb : ∀ b, b ≠ a →
        ⟪((1 : Fin N → unitary ℍ[ℝ]) b : ℍ[ℝ]),
          ((Pi.mulSingle a v : Fin N → unitary ℍ[ℝ]) b : ℍ[ℝ])⟫_ℝ = 1 := by
      intro b hb
      rw [Pi.mulSingle_eq_of_ne hb, Pi.one_apply, real_inner_self_eq_norm_sq,
        CStarRing.norm_coe_unitary, one_pow]
    have hS : ∀ S : Finset (Fin N), ∏ b ∈ S,
        ⟪((1 : Fin N → unitary ℍ[ℝ]) b : ℍ[ℝ]),
          ((Pi.mulSingle a v : Fin N → unitary ℍ[ℝ]) b : ℍ[ℝ])⟫_ℝ =
          if a ∈ S then ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), (v : ℍ[ℝ])⟫_ℝ else 1 := by
      intro S
      split_ifs with ha
      · rw [Finset.prod_eq_single_of_mem a ha fun b _ => hb b, Pi.mulSingle_eq_same,
          Pi.one_apply]
      · exact Finset.prod_eq_one fun b hbS => hb b fun h => ha (h ▸ hbS)
    simp only [mixture, hS, mul_ite, mul_one, Finset.sum_ite, ← Finset.sum_mul, hc.sum_mem,
      hc.sum_notMem]
    change _ = (1 + _) / 2
    ring

/-- The product weight of a flip set is the signed sum of the products of cell overlaps. -/
private theorem prod_weight (n : Fin N → ℝ) (A : Finset (Fin N)) :
    ∏ a, (if a ∈ A then 1 - (1 + n a) / 2 else (1 + n a) / 2) =
      (1 / 2) ^ N * ∑ S, (-1 : ℝ) ^ (S ∩ A).card * ∏ a ∈ S, n a := by
  have h : ∀ a, (if a ∈ A then 1 - (1 + n a) / 2 else (1 + n a) / 2) =
      1 / 2 * (1 + (if a ∈ A then -1 else 1) * n a) := by
    intro a
    split_ifs <;> ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_one_add, Finset.powerset_univ]
  simp only [Finset.prod_mul_distrib, prod_sign]

/-- A marginal reading is the mixture of the weights obtained from its values at the flip
configurations by signed sums. -/
private theorem eq_mixture {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}
    (hκ : IsMarginalReading κ) :
    κ = mixture fun S => (1 / 2) ^ N * ∑ A, κ 1 (signFlip A) * (-1) ^ (S ∩ A).card := by
  have hk : ∀ u v : unitary ℍ[ℝ],
      quaternionModel.kappa u v = (1 + ⟪(u : ℍ[ℝ]), (v : ℍ[ℝ])⟫_ℝ) / 2 := fun _ _ => rfl
  funext x y
  rw [hκ.eq_sum_flip x y]
  simp only [hk, prod_weight, mixture, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun A _ => ?_
  ring

/-- The weights of a marginal reading form a fair law. -/
private theorem isFairLaw_of {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}
    (hκ : IsMarginalReading κ) {c : Finset (Fin N) → ℝ} (hc : κ = mixture c) : IsFairLaw c := by
  have hsplit : ∀ a, ∑ S with a ∈ S, c S + ∑ S with a ∉ S, c S = ∑ S, c S := fun a =>
    Finset.sum_filter_add_sum_filter_not _ _ _
  have htot : ∀ a : Fin N, ∑ S, c S = 1 := by
    intro a
    have h := hκ.marginal a 1
    rw [Pi.mulSingle_one, quaternionModel.kappa_self, hc, ← (signFlip_eq_one_iff ∅).mpr rfl,
      mixture_flip_flip] at h
    simpa only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] using h
  have hdiff : ∀ a, ∑ S with a ∉ S, c S - ∑ S with a ∈ S, c S = 0 := by
    intro a
    have e2 : Pi.mulSingle a (-1 : unitary ℍ[ℝ]) = signFlip {a} := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [signFlip]
      · simp [signFlip, hb]
    have h := hκ.marginal a (-1)
    rw [e2, hc, mixture_one_flip] at h
    have hS : ∀ S, c S * (-1 : ℝ) ^ (S ∩ {a}).card = if a ∈ S then -c S else c S := by
      intro S
      split_ifs with haS
      · rw [Finset.inter_singleton_of_mem haS]
        simp
      · rw [Finset.inter_singleton_of_notMem haS]
        simp
    have hk : quaternionModel.kappa 1 (-1) = 0 := by
      change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
      rw [Unitary.coe_neg, inner_neg_right, OneMemClass.coe_one, real_inner_self_eq_norm_sq,
        norm_one]
      norm_num
    rw [hk] at h
    simp only [hS, Finset.sum_ite, Finset.sum_neg_distrib] at h
    linarith
  refine ⟨fun T => ?_, fun a => ?_, fun a => ?_⟩
  · exact (gram_nonneg_mixture_iff c).mp (hc ▸ hκ.gram) T
  · linarith [hsplit a, hdiff a, htot a]
  · linarith [hsplit a, hdiff a, htot a]

/-- The marginal readings of `N` unit-quaternion cells are exactly the mixtures of products of
cell overlaps whose weights form a fair law, and the fair law is unique. -/
theorem isMarginalReading_iff (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) :
    IsMarginalReading κ ↔ ∃! c : Finset (Fin N) → ℝ, IsFairLaw c ∧ κ = mixture c := by
  constructor
  · intro hκ
    exact ⟨_, ⟨isFairLaw_of hκ (eq_mixture hκ), eq_mixture hκ⟩,
      fun d hd => mixture_injective (hd.2.symm.trans (eq_mixture hκ))⟩
  · rintro ⟨c, ⟨hc, rfl⟩, -⟩
    exact hc.isMarginalReading_mixture

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
