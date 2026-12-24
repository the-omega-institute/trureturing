/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalComparison
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When a mixture of cell overlaps is the reading of a ternary comparison structure. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

/-! Ternary comparison structures whose reading is a mixture of cell overlaps.

For weights `c` on the sets of `N` unit-quaternion cells, the mixture
`∑ S, c S * ∏ a ∈ S, ⟪x a, y a⟫` is a convex combination of its flip values
`mixture c 1 (signFlip A)`, with the product weights of the single-cell readings, whatever the
weights. For nonnegative weights of total one, two configurations read one exactly when, on
every cell that lies in a set of positive weight, the second is the first multiplied by a flip
configuration whose flip value is one; if every cell lies in such a set, as for every fair law
with `N ≥ 1`, the second configuration is the first multiplied by that flip configuration.

The mixture is the reading of a ternary comparison structure on configurations exactly when the
weights are nonnegative, every flip value is nonnegative, and the flip value is one exactly at
the empty flip; this holds whatever the transfer, and in that case the cellwise transfer
`(x, y, z) ↦ x y⁻¹ z` gives the structure `mixtureModel`. For a fair law and `N ≥ 1` the weights
are nonnegative, the flip values are at most one and the empty flip has value one, so the
condition reads: every flip value is nonnegative and every nonempty flip has value below one. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalComparison

open D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

variable {N : ℕ}

/-- A product over a set of cells equals the signed sum of the product weights of the flips. -/
private theorem prod_eq_sum_weight (n : Fin N → ℝ) (S : Finset (Fin N)) :
    ∏ a ∈ S, n a = ∑ A : Finset (Fin N), (-1 : ℝ) ^ (S ∩ A).card *
      ∏ a, if a ∈ A then 1 - (1 + n a) / 2 else (1 + n a) / 2 := by
  have h1 : ∀ a, (if a ∈ S then n a else 1) =
      (if a ∈ S then -1 else 1) * (1 - (1 + n a) / 2) + (1 + n a) / 2 := by
    intro a
    split_ifs <;> ring
  have hS : ∏ a ∈ S, n a = ∏ a, if a ∈ S then n a else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hS, Finset.prod_congr rfl fun a _ => h1 a, Fintype.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hpw := Finset.prod_piecewise Finset.univ A (fun a => 1 - (1 + n a) / 2)
    (fun a => (1 + n a) / 2)
  simp only [Finset.piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] at hpw
  rw [hpw, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_const, Finset.inter_comm]
  ring

/-- Whatever the weights, the mixture is the combination of its flip values with the product
weights of the single-cell readings and their complements. -/
theorem mixture_eq_sum_flip (c : Finset (Fin N) → ℝ) (x y : Fin N → unitary ℍ[ℝ]) :
    mixture c x y = ∑ A : Finset (Fin N), mixture c 1 (signFlip A) *
      ∏ a, if a ∈ A then 1 - quaternionModel.kappa (x a) (y a)
        else quaternionModel.kappa (x a) (y a) := by
  have hk : ∀ a, quaternionModel.kappa (x a) (y a) =
      (1 + ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) / 2 := fun _ => rfl
  simp only [hk, mixture_one_flip, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold mixture
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_eq_sum_weight (fun a => ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- If every flip value is nonnegative, so is the mixture. -/
private theorem mixture_nonneg {c : Finset (Fin N) → ℝ}
    (h : ∀ A, 0 ≤ mixture c 1 (signFlip A)) (x y : Fin N → unitary ℍ[ℝ]) :
    0 ≤ mixture c x y := by
  rw [mixture_eq_sum_flip]
  refine Finset.sum_nonneg fun A _ => mul_nonneg (h A) (Finset.prod_nonneg fun a _ => ?_)
  split_ifs
  · linarith [TernaryComparisonProduct.kappa_le_one quaternionModel (x a) (y a)]
  · exact quaternionModel.kappa_nonneg _ _

/-- The overlap of a unit quaternion with its product by the flip configuration of `A` in cell
`a` is the sign of that cell. -/
private theorem inner_mul_flip (A : Finset (Fin N)) (u : unitary ℍ[ℝ]) (a : Fin N) :
    ⟪(u : ℍ[ℝ]), ((u * signFlip A a : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ = if a ∈ A then -1 else 1 := by
  unfold signFlip
  split_ifs <;> simp [Unitary.coe_neg, inner_neg_right]

/-- For nonnegative weights, if the second configuration is the first multiplied by the flip
configuration of `A` on every cell that lies in a set of positive weight, the mixture is the
flip value of `A`. -/
private theorem mixture_eq_flip {c : Finset (Fin N) → ℝ} (hc0 : ∀ S, 0 ≤ c S)
    (A : Finset (Fin N)) {x y : Fin N → unitary ℍ[ℝ]}
    (hy : ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → y a = x a * signFlip A a) :
    mixture c x y = mixture c 1 (signFlip A) := by
  rw [mixture_one_flip]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases (hc0 S).eq_or_lt with hS | hS
  · rw [← hS, zero_mul, zero_mul]
  · rw [Finset.prod_congr rfl fun a ha => by rw [hy a ⟨S, ha, hS⟩, inner_mul_flip],
      Finset.prod_ite_mem, Finset.prod_const]

/-- For nonnegative weights of total one, two configurations read one exactly when, for some
flip of value one, the second configuration is the first multiplied by that flip on every cell
that lies in a set of positive weight. -/
theorem mixture_eq_one_iff {c : Finset (Fin N) → ℝ} (hc0 : ∀ S, 0 ≤ c S)
    (hc1 : ∑ S, c S = 1) (x y : Fin N → unitary ℍ[ℝ]) :
    mixture c x y = 1 ↔ ∃ A, mixture c 1 (signFlip A) = 1 ∧
      ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → y a = x a * signFlip A a := by
  constructor
  · intro h
    have hn1 : ∀ a, |⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ| ≤ 1 := fun a =>
      abs_le.mpr ⟨neg_one_le_real_inner_of_norm_eq_one (CStarRing.norm_coe_unitary (x a))
        (CStarRing.norm_coe_unitary (y a)), real_inner_le_one_of_norm_eq_one
        (CStarRing.norm_coe_unitary (x a)) (CStarRing.norm_coe_unitary (y a))⟩
    have hp1 : ∀ S : Finset (Fin N), |∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ| ≤ 1 :=
      fun S => by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun a _ => abs_nonneg _) fun a _ => hn1 a
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))),
        0 ≤ c S * (1 - ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) := fun S _ =>
      mul_nonneg (hc0 S) (sub_nonneg.mpr ((le_abs_self _).trans (hp1 S)))
    have hsum : ∑ S, c S * (1 - ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hc1]
      change 1 - mixture c x y = 0
      rw [h, sub_self]
    have hprod : ∀ S, 0 < c S → ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ = 1 := by
      intro S hS
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum S
        (Finset.mem_univ S)) with h' | h'
      · exact absurd h' hS.ne'
      · linarith
    have habs : ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → |⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ| = 1 := by
      rintro a ⟨S, haS, hS⟩
      have h2 := congrArg abs (hprod S hS)
      rw [← Finset.mul_prod_erase S _ haS, abs_mul, abs_one] at h2
      have h3 := hp1 (S.erase a)
      refine le_antisymm (hn1 a) ?_
      nlinarith [abs_nonneg ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ,
        abs_nonneg (∏ b ∈ S.erase a, ⟪(x b : ℍ[ℝ]), (y b : ℍ[ℝ])⟫_ℝ)]
    set A := Finset.univ.filter fun a => ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ = -1 with hA
    have hy : ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → y a = x a * signFlip A a := by
      intro a ha
      have hxa := CStarRing.norm_coe_unitary (x a)
      have hya := CStarRing.norm_coe_unitary (y a)
      apply Subtype.ext
      rcases (abs_eq zero_le_one).mp (habs a ha) with h1 | h1
      · have hne : a ∉ A := by
          rw [hA, Finset.mem_filter, h1]
          norm_num
        simp only [signFlip, hne, ite_false, mul_one]
        exact ((inner_eq_one_iff_of_norm_eq_one hxa hya).mp h1).symm
      · have hmem : a ∈ A := by
          rw [hA, Finset.mem_filter]
          exact ⟨Finset.mem_univ a, h1⟩
        simp only [signFlip, hmem, ite_true, mul_neg, mul_one, Unitary.coe_neg,
          (inner_eq_neg_one_iff_of_norm_eq_one hxa hya).mp h1, neg_neg]
    exact ⟨A, (mixture_eq_flip hc0 A hy).symm.trans h, hy⟩
  · rintro ⟨A, hA, hy⟩
    rw [mixture_eq_flip hc0 A hy, hA]

/-- If the flip value is one exactly at the empty flip, the weights have total one. -/
private theorem sum_weights_eq_one {c : Finset (Fin N) → ℝ}
    (h : ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅) : ∑ S, c S = 1 := by
  have h1 := (h ∅).mpr rfl
  rw [mixture_one_flip] at h1
  simpa only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] using h1

/-- For nonnegative weights whose flip value is one exactly at the empty flip, every cell lies
in a set of positive weight: otherwise the flip of that cell alone would have the value of the
empty flip. -/
private theorem cover {c : Finset (Fin N) → ℝ} (hc0 : ∀ S, 0 ≤ c S)
    (h : ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅) (a : Fin N) : ∃ S, a ∈ S ∧ 0 < c S := by
  by_contra hne
  push Not at hne
  have h1 : mixture c 1 (signFlip {a}) = 1 := by
    rw [mixture_one_flip, ← sum_weights_eq_one h]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases haS : a ∈ S
    · rw [le_antisymm (hne S haS) (hc0 S), zero_mul]
    · rw [Finset.inter_singleton_of_notMem haS, Finset.card_empty, pow_zero, mul_one]
  exact Finset.singleton_ne_empty a ((h {a}).mp h1)

/-- For nonnegative weights whose flip values are nonnegative and equal one exactly at the empty
flip, the cellwise transfer `(x, y, z) ↦ x y⁻¹ z` and the mixture form a ternary comparison
structure on configurations of `N` unit quaternions. -/
def mixtureModel (c : Finset (Fin N) → ℝ) (hc0 : ∀ S, 0 ≤ c S)
    (hflip0 : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (hflip1 : ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅) :
    TernaryComparison (Fin N → unitary ℍ[ℝ]) where
  tri x y z := x * y⁻¹ * z
  kappa := mixture c
  tri_self_left x z := by rw [mul_inv_cancel, one_mul]
  tri_self_right x z := inv_mul_cancel_right x z
  tri_assoc x y z u v := by simp only [mul_assoc]
  kappa_symm x y := by simp only [mixture, real_inner_comm]
  kappa_eq_one_iff x y := by
    rw [mixture_eq_one_iff hc0 (sum_weights_eq_one hflip1)]
    constructor
    · rintro ⟨A, hA, hy⟩
      obtain rfl := (hflip1 A).mp hA
      funext a
      rw [hy a (cover hc0 hflip1 a)]
      simp [signFlip]
    · rintro rfl
      exact ⟨∅, (hflip1 ∅).mpr rfl, fun a _ => by simp [signFlip]⟩
  kappa_nonneg := mixture_nonneg hflip0
  kappa_tri_right x y u v := by
    simpa only [one_mul, mul_assoc] using mixture_translate c 1 (u⁻¹ * v) x y
  kappa_tri_left u v x y := by
    simpa only [mul_one] using mixture_translate c (u * v⁻¹) 1 x y
  kappa_gram_nonneg := (gram_nonneg_mixture_iff c).mpr hc0

/-- The mixture with weights `c` is the reading of some ternary comparison structure on
configurations of `N` unit quaternions exactly when the weights are nonnegative, every flip value
is nonnegative and the flip value is one exactly at the empty flip, whatever the transfer; in that
case `mixtureModel` realizes it with the cellwise transfer. -/
theorem exists_ternaryComparison_mixture_iff (c : Finset (Fin N) → ℝ) :
    (∃ C : TernaryComparison (Fin N → unitary ℍ[ℝ]), C.kappa = mixture c) ↔
      (∀ S, 0 ≤ c S) ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
        ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅ := by
  constructor
  · rintro ⟨C, hK⟩
    refine ⟨(gram_nonneg_mixture_iff c).mp fun n p c' => hK ▸ C.kappa_gram_nonneg n p c',
      fun A => hK ▸ C.kappa_nonneg 1 (signFlip A), fun A => ?_⟩
    rw [← hK, C.kappa_eq_one_iff, eq_comm, signFlip_eq_one_iff]
  · rintro ⟨h0, h1, h2⟩
    exact ⟨mixtureModel c h0 h1 h2, rfl⟩

end D5.S3.Quantum.AURICOmega.Products.MarginalComparison
