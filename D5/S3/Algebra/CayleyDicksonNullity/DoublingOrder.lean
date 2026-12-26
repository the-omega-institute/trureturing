/- GID: D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/DoublingOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two usual Cayley-Dickson doublings are isomorphic with matching basis vectors. -/

/-
admission_basis: escape-witness
altMul: definition.
exists_doubling_equiv: content.  escape_witness: the recursion `Φ (a, b) = (Φ a, star (Φ b))` turns
  one doubling product into the other, because `star` reverses the second product.
Consumer: the rank module of this directory.
Direct frozen dependencies: none beyond the doubling algebra of this directory.
-/

import D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra

/-!
# The two orders of factors in the doubling

The literature uses the products `(a c + g d* b, d a + b c*)` and `(a c + g d b*, a* d + c b)`.
Iterating either one gives algebras on the same vector space.  This module compares them.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder

open DoublingAlgebra

variable {F : Type*} [Field F]

/-- The product of the other doubling: `(a, b)(c, d) = (a c + g n • d b*, a* d + c b)`. -/
def altMul (g : ℕ → F) : ∀ n, CD g n →ₗ[F] CD g n →ₗ[F] CD g n
  | 0 => LinearMap.mul F F
  | n + 1 => (LinearMap.mk₂ F
      (fun x y => (altMul g n x.1 y.1 + g n • altMul g n y.2 (conj g n x.2),
          altMul g n (conj g n x.1) y.2 + altMul g n y.1 x.2))
      (fun x x' y => by ext <;> simp <;> abel)
      (fun c x y => by ext <;> simp [smul_comm c])
      (fun x y y' => by ext <;> simp <;> abel)
      (fun c x y => by ext <;> simp [smul_comm c]) :
      (CD g n × CD g n) →ₗ[F] (CD g n × CD g n) →ₗ[F] (CD g n × CD g n))

variable {g : ℕ → F}

private theorem alt_pair {n : ℕ} (a b c d : CD g n) :
    altMul g (n + 1) (pair a b) (pair c d) =
      pair (altMul g n a c + g n • altMul g n d (star b))
        (altMul g n (star a) d + altMul g n c b) := rfl

private theorem star_smul' {n : ℕ} (c : F) (a : CD g n) : star (c • a) = c • star a :=
  map_smul (conj g n) c a

private theorem star_alt (n : ℕ) (x y : CD g n) :
    star (altMul g n x y) = altMul g n (star y) (star x) := by
  induction n with
  | zero => exact mul_comm (G := F) x y
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ : ∃ a b : CD g n, x = pair a b := ⟨x.1, x.2, rfl⟩
    obtain ⟨c, d, rfl⟩ : ∃ a b : CD g n, y = pair a b := ⟨y.1, y.2, rfl⟩
    rw [alt_pair, (pair_operations _ _).2, (pair_operations _ _).2, (pair_operations _ _).2,
      alt_pair, star_add, star_smul', ih, ih, star_star, star_neg, star_star]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, neg_add]
    rw [add_comm (-altMul g n (star a) d)]

/-- For every sequence of parameters there is a linear bijection from the algebra with product
`(a c + g d* b, d a + b c*)` to the algebra with product `(a c + g d b*, a* d + c b)`.  It is
multiplicative, commutes with conjugation, fixes `1` and maps every basis vector to itself or to its
negative. -/
theorem exists_doubling_equiv (g : ℕ → F) (n : ℕ) : ∃ Φ : CD g n ≃ₗ[F] CD g n,
    (∀ x y, Φ (x * y) = altMul g n (Φ x) (Φ y)) ∧ (∀ x, Φ (star x) = star (Φ x)) ∧ Φ 1 = 1 ∧
    ∀ a < 2 ^ n, Φ (e g n a) = e g n a ∨ Φ (e g n a) = - e g n a := by
  induction n with
  | zero => exact ⟨LinearEquiv.refl F _, fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ => .inl rfl⟩
  | succ n ih =>
    obtain ⟨Φ, hmul, hstar, hone, he⟩ := ih
    let C : CD g n ≃ₗ[F] CD g n := LinearEquiv.ofInvolutive (conj g n) (star_star (R := CD g n))
    let Ψ : CD g (n + 1) ≃ₗ[F] CD g (n + 1) :=
      (Φ.prodCongr (Φ.trans C) : (CD g n × CD g n) ≃ₗ[F] (CD g n × CD g n))
    have hΨ : ∀ a b : CD g n, Ψ (pair a b) = pair (Φ a) (star (Φ b)) := fun _ _ => rfl
    have hlow : ∀ p < 2 ^ n, e g (n + 1) p = pair (e g n p) 0 := fun p hp => by simp [e, hp]
    have hhigh : ∀ p, e g (n + 1) (2 ^ n + p) = pair 0 (e g n p) := fun p => by simp [e]
    have hzero : Ψ (pair 1 0) = pair 1 0 := by rw [hΨ, hone, map_zero, star_zero]
    refine ⟨Ψ, fun x y => ?_, fun x => ?_, ?_, fun a ha => ?_⟩
    · obtain ⟨a, b, rfl⟩ : ∃ a b : CD g n, x = pair a b := ⟨x.1, x.2, rfl⟩
      obtain ⟨c, d, rfl⟩ : ∃ a b : CD g n, y = pair a b := ⟨y.1, y.2, rfl⟩
      rw [(pair_operations _ _).1, hΨ, hΨ, hΨ, alt_pair, map_add, map_add, map_smul, hmul, hmul,
        hmul, hmul, star_add, star_alt, star_alt, hstar, hstar, star_star, star_star]
    · obtain ⟨a, b, rfl⟩ : ∃ a b : CD g n, x = pair a b := ⟨x.1, x.2, rfl⟩
      rw [(pair_operations _ _).2, hΨ, hΨ, (pair_operations _ _).2, hstar, map_neg, star_neg]
    · have h1 : (1 : CD g (n + 1)) = pair 1 0 := hlow 0 (by positivity)
      rw [h1, hzero]
    · by_cases h : a < 2 ^ n
      · rw [hlow a h, hΨ, map_zero, star_zero]
        rcases he a h with h | h
        · exact .inl (by rw [h])
        · exact .inr (by rw [h]; exact Prod.ext rfl neg_zero.symm)
      · obtain ⟨i, rfl⟩ : ∃ i, a = 2 ^ n + i := ⟨a - 2 ^ n, by omega⟩
        have hi : i < 2 ^ n := by rw [pow_succ] at ha; omega
        have hs := (star_basis (g := g) hi).1
        rw [hhigh, hΨ, map_zero]
        rcases he i hi with h | h <;> rw [h] <;> by_cases h0 : i = 0
        · exact .inl (by rw [hs, ite_eq_left h0, one_smul])
        · exact .inr (by rw [hs, ite_eq_right h0, neg_one_smul]; exact Prod.ext neg_zero.symm rfl)
        · exact .inr (by
            rw [star_neg, hs, ite_eq_left h0, one_smul]; exact Prod.ext neg_zero.symm rfl)
        · exact .inl (by rw [star_neg, hs, ite_eq_right h0, neg_one_smul, neg_neg])

end D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
