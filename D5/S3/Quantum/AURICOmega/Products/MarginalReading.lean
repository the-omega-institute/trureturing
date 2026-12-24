/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReading
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReading
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marginal readings of N unit-quaternion cells are convex mixtures of flip readings. -/

import D5.S3.Quantum.AURICOmega.QuaternionReadingOnePointExtension
import D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity
import D5.S3.Quantum.AURICOmega.TernaryComparisonProduct

/-! Marginal readings of several unit-quaternion cells.

A marginal reading of `N` cells is a real function of two configurations that is invariant under
two-sided translation, has nonnegative finite Gram forms, and reads a configuration that differs
from the configuration of ones in one cell only as that cell alone. Two configurations that
differ in one cell then read as the single-cell reading `(1 + ⟪u, v⟫) / 2` of that cell. Every
such reading is the convex mixture, with the product weights of the single-cell readings, of its
values at the `2 ^ N` flip configurations. Hence its least value is the least of those `2 ^ N`
values. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReading

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity (kappa_mul_mul
  exists_unitary_mul_eq_mul)
open D5.S3.Quantum.AURICOmega.QuaternionReadingOnePointExtension (tfae_onePointExtension)

variable {N : ℕ}

/-- A marginal reading of `N` unit-quaternion cells: invariant under two-sided translation, with
nonnegative finite Gram forms, and equal to the single-cell reading against the configuration of
ones on every configuration that differs from it in one cell only. -/
structure IsMarginalReading
    (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) : Prop where
  /-- Invariance under simultaneous left and right translation of both configurations. -/
  translate : ∀ g h x y : Fin N → unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y
  /-- Every finite Gram form is nonnegative. -/
  gram : ∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * κ (p i) (p j)
  /-- A configuration that differs from the configuration of ones in one cell reads as that
  cell alone. -/
  marginal : ∀ (a : Fin N) (v : unitary ℍ[ℝ]),
    κ 1 (Pi.mulSingle a v) = quaternionModel.kappa 1 v

/-- The flip configuration of a set of cells: `-1` on the set and `1` elsewhere. -/
def signFlip (A : Finset (Fin N)) : Fin N → unitary ℍ[ℝ] := fun a => if a ∈ A then -1 else 1

/-- Nonnegativity of the Gram forms indexed by `Fin n` gives nonnegativity of the Gram forms
indexed by any finite type. -/
theorem gram_nonneg_of_fintype {X ι : Type*} [Fintype ι] {K : X → X → ℝ}
    (hK : ∀ (n : ℕ) (p : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (p i) (p j))
    (p : ι → X) (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * K (p i) (p j) := by
  refine (hK _ (p ∘ (Fintype.equivFin ι).symm) (c ∘ (Fintype.equivFin ι).symm)).trans_eq ?_
  rw [← Equiv.sum_comp (Fintype.equivFin ι).symm fun i => ∑ j, c i * c j * K (p i) (p j)]
  exact Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp (Fintype.equivFin ι).symm fun j => c _ * c j * K (p _) (p j)

/-- The single-cell reading of the unit-quaternion model. -/
private theorem kappa_def (a b : unitary ℍ[ℝ]) :
    quaternionModel.kappa a b = (1 + ⟪(a : ℍ[ℝ]), (b : ℍ[ℝ])⟫_ℝ) / 2 :=
  rfl

/-- Every unit quaternion is conjugate to its inverse by a unit quaternion, because the two
have the same real part. -/
private theorem exists_conj_eq_inv (u : unitary ℍ[ℝ]) :
    ∃ w : unitary ℍ[ℝ], w⁻¹ * u * w = u⁻¹ := by
  obtain ⟨c, hc⟩ := exists_unitary_mul_eq_mul u u⁻¹ (by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Quaternion.re_star])
  exact ⟨c⁻¹, by rw [inv_inv, hc, mul_inv_cancel_right]⟩

variable {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}

/-- Two configurations that differ in one cell only read as the single-cell reading of that
cell. -/
theorem IsMarginalReading.marginal_update (hκ : IsMarginalReading κ) (a : Fin N)
    (x : Fin N → unitary ℍ[ℝ]) (u v : unitary ℍ[ℝ]) :
    κ (Function.update x a u) (Function.update x a v) = quaternionModel.kappa u v := by
  have e1 : (Function.update x a u)⁻¹ * Function.update x a u * 1 = 1 := by
    rw [inv_mul_cancel, mul_one]
  have e2 : (Function.update x a u)⁻¹ * Function.update x a v * 1 =
      Pi.mulSingle a (u⁻¹ * v) := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]
  rw [← hκ.translate (Function.update x a u)⁻¹ 1, e1, e2, hκ.marginal]
  have h := kappa_mul_mul u 1 1 (u⁻¹ * v)
  rw [mul_one, mul_one, mul_one, mul_inv_cancel_left] at h
  exact h.symm

/-- A marginal reading depends only on `x⁻¹ * y`. -/
private theorem IsMarginalReading.eq_one_inv_mul (hκ : IsMarginalReading κ)
    (x y : Fin N → unitary ℍ[ℝ]) : κ x y = κ 1 (x⁻¹ * y) := by
  have h := hκ.translate x⁻¹ 1 x y
  simp only [inv_mul_cancel, mul_one] at h
  exact h.symm

/-- A marginal reading against `1` is invariant under conjugation. -/
private theorem IsMarginalReading.conj (hκ : IsMarginalReading κ)
    (g q : Fin N → unitary ℍ[ℝ]) : κ 1 (g⁻¹ * q * g) = κ 1 q := by
  have h := hκ.translate g⁻¹ g 1 q
  rwa [mul_one, inv_mul_cancel] at h

/-- A marginal reading is symmetric: `x⁻¹ * y` is conjugate to its inverse cell by cell. -/
private theorem IsMarginalReading.symm (hκ : IsMarginalReading κ)
    (x y : Fin N → unitary ℍ[ℝ]) : κ x y = κ y x := by
  choose w hw using fun a => exists_conj_eq_inv ((x⁻¹ * y) a)
  have hq : w⁻¹ * (x⁻¹ * y) * w = y⁻¹ * x := by
    funext a
    change (w a)⁻¹ * (x⁻¹ * y) a * w a = (y a)⁻¹ * x a
    rw [hw a]
    change ((x a)⁻¹ * y a)⁻¹ = (y a)⁻¹ * x a
    rw [mul_inv_rev, inv_inv]
  rw [hκ.eq_one_inv_mul, ← hκ.conj w, hq, ← hκ.eq_one_inv_mul]

/-- One cell of a marginal reading against `1` splits into its values at `1` and at `-1` in
that cell, weighted by the single-cell reading of `1` against the cell. -/
private theorem IsMarginalReading.eq_update (hκ : IsMarginalReading κ) (a : Fin N)
    (q : Fin N → unitary ℍ[ℝ]) :
    κ 1 q = quaternionModel.kappa 1 (q a) * κ 1 (Function.update q a 1) +
      (1 - quaternionModel.kappa 1 (q a)) * κ 1 (Function.update q a (-1)) := by
  have hconj : ∀ g : unitary ℍ[ℝ], κ 1 (Function.update q a (g⁻¹ * q a * g)) = κ 1 q := by
    intro g
    have e : (Function.update (1 : Fin N → unitary ℍ[ℝ]) a g)⁻¹ * q *
        Function.update (1 : Fin N → unitary ℍ[ℝ]) a g =
        Function.update q a (g⁻¹ * q a * g) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb]
    rw [← e, hκ.conj]
  obtain ⟨α, b, -, hf⟩ := ((tfae_onePointExtension (fun y => κ 1 (Function.update q a y))
    (κ 1 1)).out 1 3).1 (by
      intro n x c t
      have h := gram_nonneg_of_fintype hκ.gram
        (fun o : Option (Fin n) => o.elim 1 fun i => Function.update q a (x i))
        (fun o => o.elim t c)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some,
        hκ.marginal_update] at h
      rw [Finset.sum_add_distrib] at h
      have e1 : ∑ j, t * c j * κ 1 (Function.update q a (x j)) =
          t * ∑ i, c i * κ 1 (Function.update q a (x i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ i, c i * t * κ (Function.update q a (x i)) 1 =
          t * ∑ i, c i * κ 1 (Function.update q a (x i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hκ.symm]; ring
      rw [e1, e2] at h
      linarith)
  have h0 := hf (q a)
  have hI := hf (unitI⁻¹ * q a * unitI)
  have hJ := hf (unitJ⁻¹ * q a * unitJ)
  have hK := hf ((unitI * unitJ)⁻¹ * q a * (unitI * unitJ))
  have hp := hf 1
  have hm := hf (-1)
  simp only [Function.update_eq_self, hconj] at h0 hI hJ hK
  simp only [MulMemClass.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_neg,
    OneMemClass.coe_one, inner_eq_components] at h0 hI hJ hK hp hm
  simp only [unitI, unitJ, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
    QuaternionAlgebra.imK_one, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, mul_one, one_mul, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero, neg_neg, neg_mul, mul_neg,
    sub_neg_eq_add] at hI hJ hK hp hm
  have hq : κ 1 q = (α + b.re * (q a : ℍ[ℝ]).re) / Real.sqrt 2 := by
    linear_combination (h0 + hI + hJ + hK) / 4
  have hk : quaternionModel.kappa 1 (q a) = (1 + (q a : ℍ[ℝ]).re) / 2 := by
    rw [kappa_def, inner_eq_components]
    simp
  rw [hk, hq, hp, hm]
  ring

/-- The configuration that agrees with `q` outside `s` and is the flip of `A` on `s`. -/
private def fill (q : Fin N → unitary ℍ[ℝ]) (s A : Finset (Fin N)) : Fin N → unitary ℍ[ℝ] :=
  fun b => if b ∈ s then (if b ∈ A then -1 else 1) else q b

/-- Splitting the cells of `s` one after another expresses a marginal reading against `1` as
the mixture of its values at the configurations `fill q s A` for `A ⊆ s`. -/
private theorem IsMarginalReading.eq_sum_powerset (hκ : IsMarginalReading κ)
    (q : Fin N → unitary ℍ[ℝ]) (s : Finset (Fin N)) :
    κ 1 q = ∑ A ∈ s.powerset, (∏ a ∈ s, if a ∈ A then 1 - quaternionModel.kappa 1 (q a)
      else quaternionModel.kappa 1 (q a)) * κ 1 (fill q s A) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : fill q ∅ ∅ = q := funext fun b => ite_eq_right (Finset.notMem_empty b)
    simp [h]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, ih]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA' : A ⊆ s := Finset.mem_powerset.1 hA
    have haA : a ∉ A := fun h => ha (hA' h)
    have e1 : Function.update (fill q s A) a 1 = fill q (insert a s) A := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [fill, haA]
      · simp [fill, hb]
    have e2 : Function.update (fill q s A) a (-1) = fill q (insert a s) (insert a A) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [fill]
      · simp [fill, hb]
    have hsplit := hκ.eq_update a (fill q s A)
    rw [e1, e2] at hsplit
    have hfa : fill q s A a = q a := ite_eq_right ha
    rw [hfa] at hsplit
    have e3 : (∏ b ∈ s, if b ∈ insert a A then 1 - quaternionModel.kappa 1 (q b)
        else quaternionModel.kappa 1 (q b)) = ∏ b ∈ s, if b ∈ A then
          1 - quaternionModel.kappa 1 (q b) else quaternionModel.kappa 1 (q b) :=
      Finset.prod_congr rfl fun b hb => by
        simp only [Finset.mem_insert, ne_of_mem_of_not_mem hb ha, false_or]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ite_eq_right haA,
      ite_eq_left (Finset.mem_insert_self a A), e3, hsplit]
    ring

/-- A marginal reading is the mixture of its values at the flip configurations, weighted by the
products of the single-cell readings and their complements. -/
theorem IsMarginalReading.eq_sum_flip (hκ : IsMarginalReading κ)
    (x y : Fin N → unitary ℍ[ℝ]) :
    κ x y = ∑ A : Finset (Fin N), κ 1 (signFlip A) *
      ∏ a, if a ∈ A then 1 - quaternionModel.kappa (x a) (y a)
        else quaternionModel.kappa (x a) (y a) := by
  have hk : ∀ a, quaternionModel.kappa 1 ((x⁻¹ * y) a) = quaternionModel.kappa (x a) (y a) := by
    intro a
    have h := kappa_mul_mul (x a) 1 1 ((x⁻¹ * y) a)
    change quaternionModel.kappa (x a * 1 * 1) (x a * ((x a)⁻¹ * y a) * 1) = _ at h
    rw [mul_one, mul_one, mul_one, mul_inv_cancel_left] at h
    exact h.symm
  rw [hκ.eq_one_inv_mul x y, hκ.eq_sum_powerset (x⁻¹ * y) Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hf : fill (x⁻¹ * y) Finset.univ A = signFlip A := funext fun b => by simp [fill, signFlip]
  simp only [hf, hk]
  ring

/-- The least value of a marginal reading is the least of its values at the flip
configurations. -/
theorem IsMarginalReading.isLeast (hκ : IsMarginalReading κ) :
    IsLeast (Set.range fun p : (Fin N → unitary ℍ[ℝ]) × (Fin N → unitary ℍ[ℝ]) => κ p.1 p.2)
      (Finset.univ.inf' Finset.univ_nonempty fun A : Finset (Fin N) => κ 1 (signFlip A)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun A : Finset (Fin N) => κ 1 (signFlip A)
    exact ⟨(1, signFlip A), hA.symm⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    change _ ≤ κ x y
    rw [hκ.eq_sum_flip x y]
    have hle : ∀ a, quaternionModel.kappa (x a) (y a) ≤ 1 := fun a =>
      TernaryComparisonProduct.kappa_le_one quaternionModel (x a) (y a)
    have hw0 : ∀ A : Finset (Fin N), 0 ≤ ∏ a, if a ∈ A then
        1 - quaternionModel.kappa (x a) (y a) else quaternionModel.kappa (x a) (y a) :=
      fun A => Finset.prod_nonneg fun a _ => by
        split_ifs
        · linarith [hle a]
        · exact quaternionModel.kappa_nonneg _ _
    have hw1 : ∑ A : Finset (Fin N), (∏ a, if a ∈ A then
        1 - quaternionModel.kappa (x a) (y a) else quaternionModel.kappa (x a) (y a)) = 1 := by
      have hpw : ∀ A : Finset (Fin N), (∏ a, if a ∈ A then
          1 - quaternionModel.kappa (x a) (y a) else quaternionModel.kappa (x a) (y a)) =
          (∏ a ∈ A, (1 - quaternionModel.kappa (x a) (y a))) *
            ∏ a ∈ Aᶜ, quaternionModel.kappa (x a) (y a) := fun A => by
        have h := Finset.prod_piecewise Finset.univ A
          (fun a => 1 - quaternionModel.kappa (x a) (y a))
          (fun a => quaternionModel.kappa (x a) (y a))
        simpa only [Finset.piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] using h
      simp only [hpw, ← Fintype.prod_add, sub_add_cancel, Finset.prod_const_one]
    calc Finset.univ.inf' Finset.univ_nonempty (fun A : Finset (Fin N) => κ 1 (signFlip A))
        = ∑ A : Finset (Fin N), Finset.univ.inf' Finset.univ_nonempty
            (fun A : Finset (Fin N) => κ 1 (signFlip A)) * ∏ a, (if a ∈ A then
              1 - quaternionModel.kappa (x a) (y a) else quaternionModel.kappa (x a) (y a)) := by
          rw [← Finset.mul_sum, hw1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun A _ =>
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ A)) (hw0 A)

end D5.S3.Quantum.AURICOmega.Products.MarginalReading
