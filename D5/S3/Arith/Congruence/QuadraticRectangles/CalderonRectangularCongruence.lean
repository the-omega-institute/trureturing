/- GID: D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence
   generality: I
   mirror-B: D5/B/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Calderon's inert quadratic rectangular congruence and p-adic limit. -/
import D5.S3.Arith.Congruence.QuadraticOrderMoments.CalderonReciprocalMoments

/-!
Kevin Calderon, arXiv:2608.00347v1, §6.1, gives the Newton identity and
translated-block reduction for Conjecture 6.4. The Gaussian antecedents are
Lemma 2.1, Lemmas 3.2–3.3, equation (3.8), Theorem 1.2 and Corollary 6.2.
Both frozen moment bounds are used in the translated product.
-/

open scoped BigOperators QuadraticAlgebra
open CalderonReciprocalMoments

namespace CalderonRectangles

noncomputable section

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

private theorem padicInt_isUnit_iff (a : ℤ_[p]) : IsUnit a ↔ PadicInt.toZMod a ≠ 0 := by
  rw [PadicInt.toZMod_eq_residueField_comp_residue]
  change IsUnit a ↔ PadicInt.residueField ((IsLocalRing.residue ℤ_[p]) a) ≠ 0
  rw [_root_.map_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]

private theorem coordinates_element (x y : ℕ) :
    coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p]) (element p T N x y) =
      (⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p])) := by
  ext <;> simp [coordinateEquiv, rootToCoordinates, element]

private theorem noRoot_of_discriminant_nonsquare {F : Type*} [Field F] {T N : F}
    (hD : ¬ IsSquare (T ^ 2 - 4 * N)) (w : F) : w ^ 2 ≠ -N + T * w := by
  intro hw
  apply hD
  refine ⟨2 * w - T, ?_⟩
  linear_combination -4 * hw

private theorem element_isUnit (p : ℕ) [Fact p.Prime] (T N : ℤ) (h : Admissible p T N) (x y : ℕ)
    (hxy : ¬ (p ∣ x ∧ p ∣ y)) : IsUnit (element p T N x y) := by
  have hD : ¬ IsSquare ((T : ZMod p) ^ 2 - 4 * (N : ZMod p)) := by
    simpa using (legendreSym.eq_neg_one_iff p).mp h.2.2.2
  have hpair : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff, not_and_or] using hxy
  let : Fact (∀ w : ZMod p, w ^ 2 ≠ -(N : ZMod p) + (T : ZMod p) * w) :=
    ⟨noRoot_of_discriminant_nonsquare hD⟩
  let z : QuadraticAlgebra (ZMod p) (-(N : ZMod p)) (T : ZMod p) :=
    ⟨(x : ZMod p), (y : ZMod p)⟩
  have hz : z ≠ 0 := by
    intro heq
    apply hpair.elim
    · intro hx
      exact hx (congrArg QuadraticAlgebra.re heq)
    · intro hy
      exact hy (congrArg QuadraticAlgebra.im heq)
  have hn : QuadraticAlgebra.norm z ≠ 0 :=
    fun hn => hz (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn)
  have hu : IsUnit (⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p])) := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, padicInt_isUnit_iff]
    simpa [QuadraticAlgebra.norm_def, map_add, map_sub, map_mul, map_neg, map_natCast,
      map_intCast, pow_two, sub_neg_eq_add, mul_assoc, z] using hn
  have he := IsUnit.map (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])).symm.toRingHom hu
  rw [← coordinates_element p T N x y] at he
  change IsUnit ((coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])).symm
    ((coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])) (element p T N x y))) at he
  simpa only [AlgEquiv.symm_apply_apply] using he

abbrev K := QuadraticAlgebra ℚ_[p] (-(N : ℚ_[p])) (T : ℚ_[p])

private theorem padic_discriminant_nonsquare (h : Admissible p T N) :
    ¬ IsSquare ((T : ℚ_[p]) ^ 2 - 4 * (N : ℚ_[p])) := by
  rintro ⟨w, hw⟩
  let disc : ℤ_[p] := (T : ℤ_[p]) ^ 2 - 4 * (N : ℤ_[p])
  have hd : (disc : ℚ_[p]) = (T : ℚ_[p]) ^ 2 - 4 * (N : ℚ_[p]) := by
    change PadicInt.Coe.ringHom disc = _
    simp only [disc, map_sub, map_pow, map_mul, map_intCast, map_ofNat]
  have hnorm : ‖w‖ * ‖w‖ ≤ 1 := by
    rw [← norm_mul, ← hw, ← hd, PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hwint : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  let w' : ℤ_[p] := ⟨w, hwint⟩
  have hweq : disc = w' * w' := by
    apply Subtype.coe_injective
    change (disc : ℚ_[p]) = w * w
    exact hd.trans hw
  have hns : ¬ IsSquare ((T : ZMod p) ^ 2 - 4 * (N : ZMod p)) := by
    simpa using (legendreSym.eq_neg_one_iff p).mp h.2.2.2
  apply hns
  refine ⟨PadicInt.toZMod w', ?_⟩
  simpa only [disc, map_sub, map_pow, map_mul, map_intCast, map_ofNat] using congrArg PadicInt.toZMod hweq

/-- Inertness makes the quadratic algebra over the p-adic field a field. -/
instance localNoRoot [Fact (Admissible p T N)] :
    Fact (∀ w : ℚ_[p], w ^ 2 ≠ -(N : ℚ_[p]) + (T : ℚ_[p]) * w) :=
  ⟨noRoot_of_discriminant_nonsquare (padic_discriminant_nonsquare p T N Fact.out)⟩

private def coeCoordinates :
    QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p]) →+* K p T N where
  toFun z := ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- Embed the paper's order into the p-adic quadratic algebra, coordinatewise
through the same root equivalence used by the frozen moments. -/
def intoK : R p T N →+* K p T N :=
  (coeCoordinates p T N).comp (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])).toRingHom

private theorem intoK_injective : Function.Injective (intoK p T N) := by
  intro x y h
  apply (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])).injective
  exact QuadraticAlgebra.ext
    (Subtype.coe_injective (congrArg QuadraticAlgebra.re h))
    (Subtype.coe_injective (congrArg QuadraticAlgebra.im h))

private theorem intoK_element (x y : ℕ) :
    intoK p T N (element p T N x y) = (⟨(x : ℚ_[p]), (y : ℚ_[p])⟩ : K p T N) := by
  change coeCoordinates p T N (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p]) (element p T N x y)) = _
  rw [coordinates_element]
  ext <;> simp [coeCoordinates]

variable [Fact (Admissible p T N)]

/-- Calderon's equation (6.2), with zero-based indices for the numerator and
one-based coordinates for the denominator. -/
def sourceRatio (A B C D : ℕ) : K p T N :=
  (∏ z : Fin C × Fin D,
    ((A : K p T N) + (B : K p T N) * QuadraticAlgebra.omega -
      ((z.1.val : K p T N) + (z.2.val : K p T N) * QuadraticAlgebra.omega))) /
  (∏ z : Fin C × Fin D,
    (((z.1.val + 1 : ℕ) : K p T N) + ((z.2.val + 1 : ℕ) : K p T N) * QuadraticAlgebra.omega))

end
end CalderonRectangles

open Polynomial Filter CalderonReciprocalMoments
open scoped BigOperators QuadraticAlgebra

namespace TranslatedProduct

/-- The low-degree expansion of a finite product of linear factors, with an exact
polynomial remainder and the quadratic Newton identity. This holds in every
commutative ring, including rings in which 2 is not invertible. -/
private theorem prod_linear_expand {ι A : Type*} [CommRing A] (s : Finset ι) (a : ι → A) :
    ∃ (e₂ : A) (tail : A[X]),
      (∏ i ∈ s, (1 + C (a i) * X)) =
        1 + C (∑ i ∈ s, a i) * X + C e₂ * X ^ 2 + X ^ 3 * tail ∧
      2 * e₂ = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e₂, tail, hexp, hnewton⟩ := ih
    let e₁ := ∑ j ∈ s, a j
    refine ⟨e₂ + a i * e₁, (1 + C (a i) * X) * tail + C (a i * e₂), ?_, ?_⟩
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, hexp]
      simp only [map_add, map_mul, e₁]
      ring
    · rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change 2 * (e₂ + a i * e₁) = (a i + e₁) ^ 2 - ((a i) ^ 2 + ∑ j ∈ s, a j ^ 2)
      linear_combination hnewton

/-- Two reciprocal moment bounds imply a cubic congruence for a translated
product of units. The modulus parameter may be any element of the ring. -/
private theorem prod_add_sub_dvd_of_moments {ι A : Type*} [CommRing A] (s : Finset ι)
    (u : ι → A) (hu : ∀ i ∈ s, IsUnit (u i)) (q t : A) (htwo : IsUnit (2 : A))
    (h₁ : q ^ 2 ∣ ∑ i ∈ s, Ring.inverse (u i))
    (h₂ : q ∣ ∑ i ∈ s, Ring.inverse (u i) ^ 2) :
    q ^ 3 ∣ (∏ i ∈ s, (u i + q * t)) - ∏ i ∈ s, u i := by
  let a := fun i => Ring.inverse (u i)
  obtain ⟨e₂, tail, hexp, hnewton⟩ := prod_linear_expand s a
  obtain ⟨m₁, hm₁⟩ := h₁
  obtain ⟨m₂, hm₂⟩ := h₂
  change (∑ i ∈ s, a i) = q ^ 2 * m₁ at hm₁
  change (∑ i ∈ s, a i ^ 2) = q * m₂ at hm₂
  rw [hm₁, hm₂] at hnewton
  obtain ⟨two, ht⟩ := htwo
  have he₂ : e₂ = q * ((↑two⁻¹ : A) * (q ^ 3 * m₁ ^ 2 - m₂)) := by
    apply (Units.mul_right_inj two).mp
    calc
      (↑two : A) * e₂ = (q ^ 2 * m₁) ^ 2 - q * m₂ := ht ▸ hnewton
      _ = q * (q ^ 3 * m₁ ^ 2 - m₂) := by ring
      _ = (↑two : A) * (q * ((↑two⁻¹ : A) * (q ^ 3 * m₁ ^ 2 - m₂))) := by
        rw [← mul_assoc, mul_comm (two : A) q, mul_assoc q, ← mul_assoc (two : A), Units.mul_inv, one_mul]
  have heval := congrArg (Polynomial.eval (q * t)) hexp
  simp only [eval_prod, eval_add, eval_mul, eval_one, eval_C, eval_X, eval_pow] at heval
  have hfactor :
      (∏ i ∈ s, (u i + q * t)) = (∏ i ∈ s, u i) * ∏ i ∈ s, (1 + a i * (q * t)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [mul_add, mul_one, ← mul_assoc]
    have hiu : u i * a i = 1 := by
      change u i * Ring.inverse (u i) = 1
      exact Ring.mul_inverse_cancel _ (hu i hi)
    rw [hiu, one_mul]
  rw [hfactor, heval, hm₁, he₂]
  refine ⟨(∏ i ∈ s, u i) *
    (m₁ * t + (↑two⁻¹ : A) * (q ^ 3 * m₁ ^ 2 - m₂) * t ^ 2 +
      t ^ 3 * tail.eval (q * t)), ?_⟩
  ring

end TranslatedProduct

namespace CalderonRectangles

noncomputable section

section

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

private theorem element_injective : Function.Injective (fun z : ℕ × ℕ => element p T N z.1 z.2) := by
  intro x y h
  have h' := congrArg (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])) h
  rw [coordinates_element, coordinates_element] at h'
  exact Prod.ext (Nat.cast_injective (R := ℤ_[p]) (congrArg QuadraticAlgebra.re h'))
    (Nat.cast_injective (R := ℤ_[p]) (congrArg QuadraticAlgebra.im h'))

private theorem element_block_add (q i j x y : ℕ) :
    element p T N (q * i + x) (q * j + y) =
      element p T N x y + (q : R p T N) * element p T N i j := by
  simp only [element, Nat.cast_add, Nat.cast_mul]
  ring

private theorem mem_U_isUnit (h : Admissible p T N) (k : ℕ) {z : R p T N}
    (hz : z ∈ U p T N k) : IsUnit z := by
  classical
  unfold U at hz
  obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hz
  exact element_isUnit p T N h xy.1 xy.2 (Finset.mem_filter.mp hxy).2

/-- Products over the exact endpoint-inclusive unit grid are invariant under
translation by a multiple of p^k, modulo p^(3k). -/
private theorem translatedUnitBlock (h : Admissible p T N) (k : ℕ) (hk : 1 ≤ k) (t : R p T N) :
    (p : R p T N) ^ (3 * k) ∣
      (∏ z ∈ U p T N k, (z + (p : R p T N) ^ k * t)) - ∏ z ∈ U p T N k, z := by
  obtain ⟨h₁, h₂⟩ := CalderonReciprocalMoments.result p ‹Fact p.Prime› T N h k hk
  rw [Ideal.mem_span_singleton, show 2 * k = k * 2 by omega, pow_mul] at h₁
  rw [Ideal.mem_span_singleton] at h₂
  have htwoPadic : IsUnit (2 : ℤ_[p]) := by
    rw [padicInt_isUnit_iff]
    change PadicInt.toZMod (↑(2 : ℕ)) ≠ 0
    rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := h.1
    omega
  have htwo : IsUnit (2 : R p T N) := by
    simpa only [map_ofNat] using htwoPadic.map (algebraMap ℤ_[p] (R p T N))
  rw [show 3 * k = k * 3 by omega, pow_mul]
  exact TranslatedProduct.prod_add_sub_dvd_of_moments (U p T N k) id
    (fun _ hz => mem_U_isUnit p T N h k hz) _ t htwo h₁ h₂

end

section

/-- A positive-coordinate rectangle with lower endpoints a+1 and b+1
and side lengths X and Y. -/
private def rectProd {M : Type*} [CommMonoid M] (a b X Y : ℕ) (f : ℕ → ℕ → M) : M :=
  ∏ z : Fin X × Fin Y, f (a + z.1.val + 1) (b + z.2.val + 1)

/-- Exact tiling of an aligned rectangle by its complete square blocks. -/
private theorem rectProd_tile {M : Type*} [CommMonoid M] (q a b X Y : ℕ) (f : ℕ → ℕ → M) :
    rectProd (q * a) (q * b) (X * q) (Y * q) f =
      ∏ ij : Fin X × Fin Y, rectProd (q * (a + ij.1.val)) (q * (b + ij.2.val)) q q f := by
  let rearrange : ((Fin X × Fin Y) × (Fin q × Fin q)) ≃ (Fin (X * q) × Fin (Y * q)) :=
    (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)
  unfold rectProd
  rw [← Fintype.prod_prod_type (f := fun z : (Fin X × Fin Y) × (Fin q × Fin q) =>
    f (q * (a + z.1.1.val) + z.2.1.val + 1) (q * (b + z.1.2.val) + z.2.2.val + 1))]
  symm
  apply Fintype.prod_equiv rearrange
  intro z
  congr 1 <;> simp only [rearrange, Equiv.trans_apply, Equiv.prodProdProdComm_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, finProdFinEquiv_apply_val] <;> ring

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

private noncomputable def unitFactor (x y : ℕ) : R p T N :=
  if p ∣ x ∧ p ∣ y then 1 else element p T N x y

private noncomputable def unitRect (a b X Y : ℕ) : R p T N :=
  rectProd a b X Y (unitFactor p T N)

private theorem dvd_shift_iff {p q i x : ℕ} (hpq : p ∣ q) :
    p ∣ q * i + x ↔ p ∣ x :=
  (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpq _)).symm

private theorem image_positive_grid (k : ℕ) :
    let grid : Finset (Fin (p ^ k) × Fin (p ^ k)) :=
      Finset.univ.filter (fun z => ¬ (p ∣ z.1.val + 1 ∧ p ∣ z.2.val + 1))
    grid.image (fun z => element p T N (z.1.val + 1) (z.2.val + 1)) = U p T N k := by
  classical
  intro grid
  ext u
  unfold U
  simp only [grid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨(x.val+1, y.val+1), ⟨⟨⟨by omega, x.isLt⟩, ⟨by omega, y.isLt⟩⟩, h⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx, hX⟩, ⟨hy, hY⟩⟩, h⟩, rfl⟩
    have hx' : x - 1 + 1 = x := by omega
    have hy' : y - 1 + 1 = y := by omega
    exact ⟨(⟨x-1, by omega⟩, ⟨y-1, by omega⟩), by simpa only [hx', hy'] using h, by simp [hx', hy']⟩

/-- The filtered product in each complete square equals the translated product
indexed by Calderon's frozen finite set. -/
private theorem unitRect_block_eq (k : ℕ) (hk : 1 ≤ k) (i j : ℕ) :
    unitRect p T N (p ^ k * i) (p ^ k * j) (p ^ k) (p ^ k) =
      ∏ z ∈ U p T N k, (z + (p : R p T N) ^ k * element p T N i j) := by
  classical
  have hpq : p ∣ p ^ k := by simpa using pow_dvd_pow p hk
  rw [unitRect, rectProd, ← image_positive_grid p T N k, Finset.prod_image]
  · simp only [unitFactor, add_assoc, dvd_shift_iff hpq, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro z _
    by_cases h : p ∣ z.1.val + 1 ∧ p ∣ z.2.val + 1
    · simp [h]
    · simpa only [h, not_false_eq_true, ite_true, ite_false, Nat.cast_pow] using
        element_block_add p T N (p ^ k) i j (z.1.val + 1) (z.2.val + 1)
  · intro x _ y _ h
    have hh := element_injective p T N (a₁ := (x.1.val + 1, x.2.val + 1))
      (a₂ := (y.1.val + 1, y.2.val + 1)) h
    apply Prod.ext
    · exact Fin.ext (Nat.succ.inj (congrArg Prod.fst hh))
    · exact Fin.ext (Nat.succ.inj (congrArg Prod.snd hh))

private theorem prod_sub_dvd_of_each {ι S : Type*} [CommRing S] (s : Finset ι)
    (m : S) (f g : ι → S) (h : ∀ i ∈ s, m ∣ f i - g i) :
    m ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self i s)
    obtain ⟨d, hd⟩ := hi'
    obtain ⟨e, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine ⟨d * (∏ j ∈ s, f j) + g i * e, ?_⟩
    linear_combination (∏ j ∈ s, f j) * hd + g i * he

/-- All aligned filtered rectangles of the same dimensions give the same
product modulo p^(3k), including those with zero offsets. -/
private theorem unitRect_congr (h : Admissible p T N) (k : ℕ) (hk : 1 ≤ k) (a b X Y : ℕ) :
    (p : R p T N) ^ (3 * k) ∣
      unitRect p T N (p ^ k * a) (p ^ k * b) (X * p ^ k) (Y * p ^ k) -
      (∏ z ∈ U p T N k, z) ^ (X * Y) := by
  rw [unitRect, rectProd_tile]
  have hexp : (∏ _ : Fin X × Fin Y, ∏ z ∈ U p T N k, z) =
      (∏ z ∈ U p T N k, z) ^ (X * Y) := by simp
  rw [← hexp]
  apply prod_sub_dvd_of_each
  intro ij _
  change _ ∣ unitRect p T N (p ^ k * (a + ij.1.val)) (p ^ k * (b + ij.2.val)) _ _ - _
  rw [unitRect_block_eq p T N k hk]
  exact translatedUnitBlock p T N h k hk _

end

section

/-- The number of multiples of p in the interval (a,a+X]. -/
private def divLength (p a X : ℕ) : ℕ := (a + X) / p - a / p

private noncomputable def multiplesEquiv {p : ℕ} (hp : 0 < p) (a X : ℕ) :
    Fin (divLength p a X) ≃ {i : Fin X // p ∣ a + i.val + 1} := by
  let locate : Fin (divLength p a X) → ℕ := fun i => p * (a / p + i.val + 1)
  have hloc (i : Fin (divLength p a X)) : a < locate i ∧ locate i ≤ a + X := by
    have hi := i.isLt
    unfold divLength at hi
    unfold locate
    rw [mul_comm p, ← Nat.div_lt_iff_lt_mul hp, ← Nat.le_div_iff_mul_le hp]
    omega
  refine Equiv.ofBijective (fun i =>
    ⟨⟨locate i - a - 1, by have := hloc i; omega⟩, ?_⟩) ?_
  · have ha : a + (locate i - a - 1) + 1 = locate i := by have := hloc i; omega
    rw [ha]
    exact dvd_mul_right _ _
  · constructor
    · intro i j hij
      have hv := congrArg (fun x : {i : Fin X // p ∣ a + i.val + 1} => x.val.val) hij
      dsimp at hv
      have hi := hloc i
      have hj := hloc j
      have hval : locate i = locate j := by omega
      apply Fin.ext
      dsimp [locate] at hval
      have he := Nat.eq_of_mul_eq_mul_left hp hval
      omega
    · rintro ⟨i, hi⟩
      obtain ⟨n, hn⟩ := hi
      have hna : a / p < n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← hn]; omega)
      have hnb : n ≤ (a + X) / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm, ← hn]; omega)
      let j : Fin (divLength p a X) := ⟨n - a / p - 1, by unfold divLength; omega⟩
      refine ⟨j, Subtype.ext (Fin.ext ?_)⟩
      have hlocate : locate j = a + i.val + 1 := by
        unfold locate
        rw [hn]
        congr 1
        dsimp [j]
        omega
      change locate j - a - 1 = i.val
      omega

/-- Removing all factors except simultaneous multiples of p advances both
intervals to the divided endpoints. -/
private theorem rectProd_multiples {M : Type*} [CommMonoid M] {p : ℕ} (hp : 0 < p)
    (a b X Y : ℕ) (f : ℕ → ℕ → M) :
    rectProd a b X Y (fun x y => if p ∣ x ∧ p ∣ y then f x y else 1) =
      rectProd (a / p) (b / p) (divLength p a X) (divLength p b Y)
        (fun x y => f (p * x) (p * y)) := by
  classical
  let keep (z : Fin X × Fin Y) := p ∣ a + z.1.val + 1 ∧ p ∣ b + z.2.val + 1
  let e : Fin (divLength p a X) × Fin (divLength p b Y) ≃ {z : Fin X × Fin Y // keep z} :=
    (Equiv.prodCongr (multiplesEquiv hp a X) (multiplesEquiv hp b Y)).trans
      Equiv.subtypeProdEquivProd.symm
  unfold rectProd
  change (∏ z : Fin X × Fin Y, if keep z then f (a + z.1.val + 1) (b + z.2.val + 1) else 1) = _
  rw [← Finset.prod_filter, ← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
  symm
  apply Fintype.prod_equiv e
  intro z
  apply congrArg₂ f
  · have h : a < p * (a / p + z.1.val + 1) :=
      by rw [Nat.mul_comm p, ← Nat.div_lt_iff_lt_mul hp]; omega
    change _ = a + (p * (a / p + z.1.val + 1) - a - 1) + 1
    omega
  · have h : b < p * (b / p + z.2.val + 1) :=
      by rw [Nat.mul_comm p, ← Nat.div_lt_iff_lt_mul hp]; omega
    change _ = b + (p * (b / p + z.2.val + 1) - b - 1) + 1
    omega

private theorem rectProd_dvd_of_le {M : Type*} [CommMonoid M] (a b : ℕ) {X Y X' Y' : ℕ}
    (hx : X ≤ X') (hy : Y ≤ Y') (f : ℕ → ℕ → M) :
    rectProd a b X Y f ∣ rectProd a b X' Y' f := by
  classical
  let emb : Fin X × Fin Y ↪ Fin X' × Fin Y' :=
    (Fin.castLEEmb hx).prodMap (Fin.castLEEmb hy)
  let g := fun z : Fin X' × Fin Y' => f (a + z.1.val + 1) (b + z.2.val + 1)
  have h := Finset.prod_dvd_prod_of_subset (Finset.univ.map emb) Finset.univ g
    (Finset.subset_univ _)
  rw [Finset.prod_map] at h
  exact h

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

private noncomputable def fullRect (a b X Y : ℕ) : R p T N :=
  rectProd a b X Y (element p T N)

private theorem unitRect_isUnit (h : Admissible p T N) (a b X Y : ℕ) :
    IsUnit (unitRect p T N a b X Y) := by
  unfold unitRect rectProd
  apply Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
  intro z _
  unfold unitFactor
  split
  · exact isUnit_one
  · exact element_isUnit p T N h _ _ ‹_›

/-- Separate the unit factors and explicitly account for every scalar p
extracted from a nonunit factor. -/
private theorem fullRect_split (a b X Y : ℕ) :
    fullRect p T N a b X Y =
      unitRect p T N a b X Y * (p : R p T N) ^ (divLength p a X * divLength p b Y) *
        fullRect p T N (a / p) (b / p) (divLength p a X) (divLength p b Y) := by
  have hprod : fullRect p T N a b X Y =
      unitRect p T N a b X Y *
        rectProd a b X Y (fun x y => if p ∣ x ∧ p ∣ y then element p T N x y else 1) := by
    unfold fullRect unitRect rectProd
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro z _
    simp only [unitFactor]
    split <;> simp_all
  rw [hprod, rectProd_multiples (Fact.out : p.Prime).pos]
  have hs (x y : ℕ) :
      element p T N (p * x) (p * y) = (p : R p T N) * element p T N x y := by
    simpa [element] using element_block_add p T N p x y 0 0
  simp only [hs, fullRect, rectProd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, mul_assoc]

end

section

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

omit [Fact p.Prime] in
private theorem divLength_lower_bound (a X : ℕ) : X / p ≤ divLength p a X := by
  have h : a / p + X / p ≤ (a + X) / p := Nat.div_add_div_le_add_div
  unfold divLength
  omega

/-- The basic rectangle divides every translate of the same dimensions.
At each level the translated intervals contain at least as many multiples
as the basic intervals, the counting inequality of Calderon's Lemma 2.1. -/
private theorem basicRect_dvd_translate (h : Admissible p T N) (a b C D : ℕ) :
    fullRect p T N 0 0 C D ∣ fullRect p T N a b C D := by
  induction C using Nat.strong_induction_on generalizing a b D with
  | h C ih =>
    by_cases hC : C = 0
    · subst C
      simp [fullRect, rectProd]
    have hp := (Fact.out : p.Prime).one_lt
    have hlt : C / p < C := Nat.div_lt_self (Nat.pos_of_ne_zero hC) hp
    have hcoarse : fullRect p T N 0 0 (C / p) (D / p) ∣
        fullRect p T N (a / p) (b / p) (divLength p a C) (divLength p b D) :=
      (ih _ hlt (a / p) (b / p) (D / p)).trans
        (rectProd_dvd_of_le (a / p) (b / p) (divLength_lower_bound p a C)
          (divLength_lower_bound p b D) (element p T N))
    have hpow : (p : R p T N) ^ (C / p * (D / p)) ∣
        (p : R p T N) ^ (divLength p a C * divLength p b D) :=
      pow_dvd_pow _ (Nat.mul_le_mul (divLength_lower_bound p a C) (divLength_lower_bound p b D))
    have hu : unitRect p T N 0 0 C D ∣ unitRect p T N a b C D :=
      (isUnit_iff_dvd_one.mp (unitRect_isUnit p T N h 0 0 C D)).trans (one_dvd _)
    rw [fullRect_split p T N 0 0 C D, fullRect_split p T N a b C D]
    simp only [divLength, Nat.zero_add, Nat.zero_div, Nat.sub_zero] at hcoarse hpow hu ⊢
    exact mul_dvd_mul (mul_dvd_mul hu hpow) hcoarse

end

section

variable (p : ℕ) [Fact p.Prime] (T N : ℤ) [Fact (Admissible p T N)]

private theorem fullRect_image_ne_zero (a b X Y : ℕ) :
    intoK p T N (fullRect p T N a b X Y) ≠ 0 := by
  unfold fullRect rectProd
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro z _
  rw [intoK_element]
  intro hz
  have hh : ((a + z.1.val + 1 : ℕ) : ℚ_[p]) = 0 := congrArg QuadraticAlgebra.re hz
  exact (Nat.cast_ne_zero.mpr (by omega : a + z.1.val + 1 ≠ 0)) hh

/-- The ratio of an upper rectangle with offsets a,b to the basic rectangle
of the same shape. -/
private def rectRatio (a b C D : ℕ) : K p T N :=
  intoK p T N (fullRect p T N a b C D) /
    intoK p T N (fullRect p T N 0 0 C D)

private theorem rectRatio_integral (a b C D : ℕ) :
    ∃ r : R p T N, rectRatio p T N a b C D = intoK p T N r := by
  obtain ⟨r, hr⟩ := basicRect_dvd_translate p T N Fact.out a b C D
  refine ⟨r, ?_⟩
  rw [rectRatio, hr, map_mul]
  exact (div_eq_iff (fullRect_image_ne_zero p T N 0 0 C D)).mpr (mul_comm _ _)

/-- The ratio at scale p^k. Using offsets permits equality at either upper endpoint. -/
private def scaledRatio (a b C D k : ℕ) : K p T N :=
  rectRatio p T N (p ^ k * a) (p ^ k * b) (C * p ^ k) (D * p ^ k)

private theorem divLength_aligned (q a X : ℕ) :
    divLength p (p * q * a) (X * (p * q)) = X * q := by
  have hp := (Fact.out : p.Prime).pos
  unfold divLength
  rw [show p * q * a + X * (p * q) = p * (q * a + X * q) by ring, mul_assoc,
    Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  omega

omit [Fact (Admissible p T N)] in
/-- The nonunit part of the scaled rectangle is the whole previous rectangle
times the scalar p raised to the number of coarser points. -/
private theorem fullRect_scaled_succ (a b C D k : ℕ) :
    fullRect p T N (p ^ (k+1) * a) (p ^ (k+1) * b) (C * p ^ (k+1)) (D * p ^ (k+1)) =
      unitRect p T N (p ^ (k+1) * a) (p ^ (k+1) * b) (C * p ^ (k+1)) (D * p ^ (k+1)) *
        (p : R p T N) ^ ((C * p ^ k) * (D * p ^ k)) *
          fullRect p T N (p ^ k * a) (p ^ k * b) (C * p ^ k) (D * p ^ k) := by
  have hp := (Fact.out : p.Prime).pos
  simp only [pow_succ']
  rw [fullRect_split p T N, divLength_aligned p, divLength_aligned p, mul_assoc p,
    mul_assoc p, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]

/-- The normalized recurrence follows by cancelling equal nonunit scalars.
The coarser ratio is used as a field element. -/
private theorem scaledRatio_succ (a b C D k : ℕ) :
    scaledRatio p T N a b C D (k+1) =
      (intoK p T N (unitRect p T N (p ^ (k+1) * a) (p ^ (k+1) * b) (C * p ^ (k+1)) (D * p ^ (k+1))) /
        intoK p T N (unitRect p T N 0 0 (C * p ^ (k+1)) (D * p ^ (k+1)))) *
        scaledRatio p T N a b C D k := by
  unfold scaledRatio rectRatio
  rw [fullRect_scaled_succ p T N]
  have hsplit := fullRect_scaled_succ p T N 0 0 C D k
  simp only [mul_zero] at hsplit
  rw [hsplit]
  simp only [map_mul, map_pow, map_natCast]
  have hp : (p : K p T N) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [mul_div_mul_comm, mul_div_mul_comm, div_self (pow_ne_zero _ hp), mul_one]

/-- The additive form of the adjacent-scale congruence. The witness lies
in the integral order even when the coarser ratio has positive valuation. -/
private theorem scaledRatio_succ_congr (a b C D k : ℕ) :
    ∃ w : R p T N,
      scaledRatio p T N a b C D (k+1) - scaledRatio p T N a b C D k =
        intoK p T N ((p : R p T N) ^ (3 * (k+1)) * w) := by
  let num := unitRect p T N (p ^ (k+1) * a) (p ^ (k+1) * b) (C * p ^ (k+1)) (D * p ^ (k+1))
  let den := unitRect p T N 0 0 (C * p ^ (k+1)) (D * p ^ (k+1))
  let modulus := (p : R p T N) ^ (3 * (k+1))
  have hnum := unitRect_congr p T N Fact.out (k+1) (by omega) a b C D
  have hden := unitRect_congr p T N Fact.out (k+1) (by omega) 0 0 C D
  simp only [mul_zero] at hden
  have hdiff : modulus ∣ num - den := by
    convert dvd_sub hnum hden using 1
    ring
  obtain ⟨d, hd⟩ := hdiff
  obtain ⟨r, hr⟩ := rectRatio_integral p T N (p ^ k * a) (p ^ k * b) (C * p ^ k) (D * p ^ k)
  change scaledRatio p T N a b C D k = intoK p T N r at hr
  obtain ⟨u, hu⟩ := unitRect_isUnit p T N Fact.out 0 0 (C * p ^ (k+1)) (D * p ^ (k+1))
  change (u : R p T N) = den at hu
  have he : (intoK p T N den) * (intoK p T N (↑u⁻¹ : R p T N)) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  have hi : (intoK p T N den)⁻¹ = intoK p T N (↑u⁻¹ : R p T N) := inv_eq_of_mul_eq_one_right he
  refine ⟨d * (↑u⁻¹ : R p T N) * r, ?_⟩
  rw [scaledRatio_succ p T N, hr]
  change (intoK p T N num / intoK p T N den) * intoK p T N r - intoK p T N r = _
  calc
    _ = (intoK p T N (num - den) * (intoK p T N den)⁻¹) * intoK p T N r := by
      rw [map_sub, sub_mul, hi, he, div_eq_mul_inv, hi]
      ring
    _ = _ := by rw [hd, hi, map_mul, map_mul, map_mul, map_mul]; ring

end

section

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

/-- The two p-adic coordinates in the basis (1,ω). -/
private def coordinatePair (x : R p T N) : ℤ_[p] × ℤ_[p] :=
  let z := coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p]) x
  (z.re, z.im)

private theorem coordinatePair_sub (x y : R p T N) :
    coordinatePair p T N (x-y) = coordinatePair p T N x - coordinatePair p T N y := by
  unfold coordinatePair
  rw [map_sub]
  rfl

private theorem coordinatePair_pow_mul (n : ℕ) (x : R p T N) :
    coordinatePair p T N ((p : R p T N) ^ n * x) =
      (((p : ℤ_[p]) ^ n) * (coordinatePair p T N x).1,
       ((p : ℤ_[p]) ^ n) * (coordinatePair p T N x).2) := by
  unfold coordinatePair
  rw [map_mul, map_pow, map_natCast]
  rw [show (p : QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p])) ^ n =
    algebraMap ℤ_[p] _ ((p : ℤ_[p]) ^ n) by simp]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero]

/-- Principal powers of p are exactly coordinatewise principal powers. -/
private theorem pow_dvd_iff_coordinatePair (n : ℕ) (x : R p T N) :
    (p : R p T N) ^ n ∣ x ↔
      (p : ℤ_[p]) ^ n ∣ (coordinatePair p T N x).1 ∧
      (p : ℤ_[p]) ^ n ∣ (coordinatePair p T N x).2 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [coordinatePair_pow_mul]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let e := coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])
    let y := e.symm ⟨a,b⟩
    have hy : coordinatePair p T N y = (a,b) := by
      unfold coordinatePair y
      rw [AlgEquiv.apply_symm_apply]
    refine ⟨y, e.injective ?_⟩
    apply QuadraticAlgebra.ext
    · change (coordinatePair p T N x).1 = (coordinatePair p T N ((p : R p T N) ^ n * y)).1
      rw [coordinatePair_pow_mul, ha, hy]
    · change (coordinatePair p T N x).2 = (coordinatePair p T N ((p : R p T N) ^ n * y)).2
      rw [coordinatePair_pow_mul, hb, hy]

/-- The p-adic topology on the order is the one induced by the two
coordinates. The ideal formulation below also gives convergence directly
in the principal-power neighborhoods. -/
@[instance_reducible] def padicOrderTopology : TopologicalSpace (R p T N) :=
  TopologicalSpace.induced (coordinatePair p T N) inferInstance

private theorem norm_sub_le_pow_of_dvd (n : ℕ) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ n ∣ x-y) :
    dist x y ≤ ‖(p : ℤ_[p])‖ ^ n := by
  obtain ⟨d, hd⟩ := h
  rw [dist_eq_norm, hd, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem padicOrder_tendsto_iff (f : ℕ → R p T N) (l : R p T N) :
    @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l) ↔
      ∀ n : ℕ, ∀ᶠ k in atTop, (p : R p T N) ^ n ∣ f k - l := by
  rw [padicOrderTopology, nhds_induced, Filter.tendsto_comap_iff]
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  constructor
  · intro ht n
    have hpos : 0 < ‖(p : ℤ_[p])‖ ^ n := pow_pos
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) _
    have h := Metric.tendsto_atTop.mp ht _ hpos
    obtain ⟨j, hj⟩ := h
    filter_upwards [eventually_ge_atTop j] with k hk
    have hdst := hj k hk
    rw [Prod.dist_eq, max_lt_iff] at hdst
    have hdvd (x y : ℤ_[p]) (hxy : dist x y < ‖(p : ℤ_[p])‖ ^ n) :
        (p : ℤ_[p]) ^ n ∣ x-y := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
        ← PadicInt.norm_p_pow, norm_pow, ← dist_eq_norm]
      exact hxy.le
    rw [pow_dvd_iff_coordinatePair, coordinatePair_sub]
    exact ⟨hdvd _ _ hdst.1, hdvd _ _ hdst.2⟩
  · intro hd
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hd n)
    refine ⟨j, fun k hk => ?_⟩
    have h := (pow_dvd_iff_coordinatePair p T N n _).mp (hj k hk)
    rw [coordinatePair_sub] at h
    rw [Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (norm_sub_le_pow_of_dvd p n h.1)
      (norm_sub_le_pow_of_dvd p n h.2)) hn

private theorem pow_dvd_sub_of_step (f : ℕ → R p T N)
    (h : ∀ j, (p : R p T N) ^ (3 * (j+1)) ∣ f (j+1) - f j)
    {j k : ℕ} (hjk : j ≤ k) : (p : R p T N) ^ j ∣ f k - f j := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hs : (p : R p T N) ^ j ∣ f (k+1) - f k :=
      (pow_dvd_pow _ (by omega : j ≤ 3 * (k+1))).trans (h k)
    simpa only [sub_add_sub_cancel] using dvd_add hs ih

private theorem padicOrder_complete_for_sequence (f : ℕ → R p T N)
    (h : ∀ j, (p : R p T N) ^ (3 * (j+1)) ∣ f (j+1) - f j) :
    ∃ l : R p T N, @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l) := by
  have hc : CauchySeq (coordinatePair p T N ∘ f) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hp : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_def, PadicInt.coe_natCast]
      exact Padic.norm_p_lt_one
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hp
    refine ⟨j, fun k hk => ?_⟩
    have hd := (pow_dvd_iff_coordinatePair p T N j _).mp (pow_dvd_sub_of_step p T N f h hk)
    rw [coordinatePair_sub] at hd
    rw [Function.comp_apply, Function.comp_apply, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (norm_sub_le_pow_of_dvd p j hd.1)
      (norm_sub_le_pow_of_dvd p j hd.2)) hj
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  let e := coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])
  let l' := e.symm ⟨l.1,l.2⟩
  refine ⟨l', ?_⟩
  rw [padicOrderTopology, nhds_induced, Filter.tendsto_comap_iff]
  have hv : coordinatePair p T N l' = l := by
    unfold coordinatePair l'
    rw [AlgEquiv.apply_symm_apply]
  simpa only [hv] using hl

variable [Fact (Admissible p T N)]

/-- The field-valued ratios all lift to the order, and those lifts converge
in its p-adic topology. -/
private theorem scaledRatio_converges (a b C D : ℕ) :
    ∃ (f : ℕ → R p T N) (l : R p T N),
      (∀ k, scaledRatio p T N a b C D k = intoK p T N (f k)) ∧
        @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l) := by
  have hi (k : ℕ) : ∃ r : R p T N, scaledRatio p T N a b C D k = intoK p T N r :=
    rectRatio_integral p T N _ _ _ _
  choose f hf using hi
  have hstep (k : ℕ) : (p : R p T N) ^ (3 * (k+1)) ∣ f (k+1) - f k := by
    obtain ⟨w, hw⟩ := scaledRatio_succ_congr p T N a b C D k
    refine ⟨w, intoK_injective p T N ?_⟩
    rw [map_sub, ← hf, ← hf]
    exact hw
  obtain ⟨l, hl⟩ := padicOrder_complete_for_sequence p T N f hstep
  exact ⟨f, l, hf, hl⟩

end

variable (p : ℕ) [Fact p.Prime] (T N : ℤ)

private theorem omega_coordinate (x y : ℕ) :
    intoK p T N (element p T N x y) =
      (x : K p T N) + (y : K p T N) * QuadraticAlgebra.omega := by
  rw [intoK_element]
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

variable [Fact (Admissible p T N)]

private theorem sourceRatio_eq_rectRatio {A B C D : ℕ} (hA : C ≤ A) (hB : D ≤ B) :
    sourceRatio p T N A B C D = rectRatio p T N (A-C) (B-D) C D := by
  unfold sourceRatio rectRatio fullRect rectProd
  simp only [map_prod, omega_coordinate, Nat.zero_add]
  congr 1
  apply Fintype.prod_equiv (Equiv.prodCongr Fin.revPerm Fin.revPerm)
  intro z
  have hx : (A - C) + z.1.rev.val + 1 = A - z.1.val := by
    have := z.1.isLt
    simp only [Fin.val_rev]
    omega
  have hy : (B - D) + z.2.rev.val + 1 = B - z.2.val := by
    have := z.2.isLt
    simp only [Fin.val_rev]
    omega
  change _ = (((A - C) + z.1.rev.val + 1 : ℕ) : K p T N) +
    (((B - D) + z.2.rev.val + 1 : ℕ) : K p T N) * QuadraticAlgebra.omega
  rw [hx, hy, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

private theorem scaledSourceRatio_eq_scaledRatio {A B C D : ℕ} (hA : C ≤ A) (hB : D ≤ B) (k : ℕ) :
    sourceRatio p T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D) =
      scaledRatio p T N (A-C) (B-D) C D k := by
  rw [sourceRatio_eq_rectRatio p T N (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hB)]
  simp only [scaledRatio, Nat.mul_sub_left_distrib]
  rw [Nat.mul_comm (p ^ k) C, Nat.mul_comm (p ^ k) D]

/-- Conjecture 6.4 with its adjacent-scale indexing and convergence in the
p-adic topology of the integral order. Divisibility in the field is expressed
as membership in the image of the order's principal ideal via a witness. -/
theorem conjecture64 (A B C D : ℕ) (_hC : 1 ≤ C) (_hD : 1 ≤ D) (hA : C ≤ A) (hB : D ≤ B) :
    let ratio := fun k : ℕ =>
      sourceRatio p T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
    (∀ k : ℕ, 1 ≤ k → ∃ w : R p T N,
      ratio k - ratio (k-1) = intoK p T N ((p : R p T N) ^ (3*k) * w)) ∧
    (∃ (f : ℕ → R p T N) (l : R p T N),
      (∀ k, ratio k = intoK p T N (f k)) ∧
      @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l)) := by
  dsimp only
  simp only [scaledSourceRatio_eq_scaledRatio p T N hA hB]
  refine ⟨?_, scaledRatio_converges p T N (A-C) (B-D) C D⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k-1, by omega⟩
  simpa only [Nat.add_sub_cancel] using scaledRatio_succ_congr p T N (A-C) (B-D) C D j

end
end CalderonRectangles
