/- GID: D5/S3/Analysis/NormPreservingRationalStep
   generality: G
   mirror-B: D5/B/S3/Analysis/NormPreservingRationalStep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two real polynomials have equal modulus at infinitely many points of the imaginary axis exactly when P = G(X)S(X) and Q = G(X)S(-X) or -G(X)S(-X); for coprime polynomials this says P(X) = Q(-X) or -Q(-X). -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

set_option autoImplicit false

namespace D5.S3.Analysis.NormPreservingRationalStep

open Polynomial

/-- On the imaginary axis the squared modulus of a real polynomial is the value of `P(X) P(-X)`. -/
private theorem norm_sq_eq_aeval (P : ℝ[X]) (y : ℝ) :
    ((‖aeval (Complex.I * y) P‖ : ℂ)) ^ 2 = aeval (Complex.I * y) (P * P.comp (-X)) := by
  have hconj : (starRingEnd ℂ) (Complex.I * y) = -(Complex.I * y) := by simp
  rw [← Complex.mul_conj', ← aeval_conj, hconj, map_mul, aeval_comp, map_neg, aeval_X]

private theorem norm_eq_iff_aeval_eq (P Q : ℝ[X]) (y : ℝ) :
    ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖ ↔
      aeval (Complex.I * y) (P * P.comp (-X)) = aeval (Complex.I * y) (Q * Q.comp (-X)) := by
  rw [← norm_sq_eq_aeval, ← norm_sq_eq_aeval, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  norm_cast

private theorem natDegree_mul_reflect_le (P : ℝ[X]) :
    (P * P.comp (-X)).natDegree ≤ 2 * P.natDegree := by
  have h := natDegree_comp_le (p := P) (q := (-X : ℝ[X]))
  rw [natDegree_neg, natDegree_X, mul_one] at h
  exact natDegree_mul_le.trans (by omega)

/-- More coincidences than twice the larger degree force the reflected products to agree. -/
private theorem reflected_product_eq_of_card (P Q : ℝ[X]) (s : Finset ℝ)
    (hcard : 2 * max P.natDegree Q.natDegree < s.card)
    (hs : ∀ y ∈ s, ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖) :
    P * P.comp (-X) = Q * Q.comp (-X) := by
  have hinj : Function.Injective fun y : ℝ => Complex.I * (y : ℂ) := fun a b h => by
    simpa using h
  apply map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (s.map ⟨_, hinj⟩) ?_ ?_
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    simp only [eval_map_algebraMap]
    exact (norm_eq_iff_aeval_eq P Q y).mp (hs y hy)
  · rw [Finset.card_map, natDegree_map, natDegree_map]
    have hP := natDegree_mul_reflect_le P
    have hQ := natDegree_mul_reflect_le Q
    omega

/-- The coincidence set is symmetric, so one more nonnegative point than the larger degree suffices. -/
private theorem reflected_product_eq_of_nonneg (P Q : ℝ[X]) (s : Finset ℝ)
    (hcard : max P.natDegree Q.natDegree < s.card)
    (hs : ∀ y ∈ s, 0 ≤ y ∧ ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖) :
    P * P.comp (-X) = Q * Q.comp (-X) := by
  classical
  have hsymm (R : ℝ[X]) (y : ℝ) :
      ‖aeval (Complex.I * ((-y : ℝ) : ℂ)) R‖ = ‖aeval (Complex.I * y) R‖ := by
    rw [← Complex.norm_conj, ← aeval_conj]
    simp
  refine reflected_product_eq_of_card P Q (s ∪ s.image (-·)) ?_ fun y hy => ?_
  · have hinter : (s ∩ s.image (-·)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hzero : ∀ c ∈ s ∩ s.image (-·), c = 0 := fun c hc => by
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h₂
        linarith [(hs _ h₁).1, (hs _ hd).1]
      rw [hzero a ha, hzero b hb]
    have hunion := Finset.card_union_add_card_inter s (s.image (-·))
    rw [Finset.card_image_of_injective s neg_injective] at hunion
    omega
  · rcases Finset.mem_union.mp hy with h | h
    · exact (hs y h).2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      rw [hsymm, hsymm]
      exact (hs d hd).2

private theorem reflected_product_eq_of_infinite (P Q : ℝ[X])
    (h : {y : ℝ | ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖}.Infinite) :
    P * P.comp (-X) = Q * Q.comp (-X) := by
  obtain ⟨s, hs, hcard⟩ := h.exists_subset_card_eq (2 * max P.natDegree Q.natDegree + 1)
  exact reflected_product_eq_of_card P Q s (by omega) fun y hy => hs hy

/-- For coprime factors the identity `P(X) P(-X) = Q(X) Q(-X)` leaves only a sign. -/
private theorem eq_reflect_or_neg (P Q : ℝ[X]) (hPQ : IsCoprime P Q)
    (h : P * P.comp (-X) = Q * Q.comp (-X)) :
    P = Q.comp (-X) ∨ P = -Q.comp (-X) := by
  have hreflect : IsCoprime (Q.comp (-X)) (P.comp (-X)) := by
    simpa only [coe_compRingHom_apply] using (hPQ.map (compRingHom (-X))).symm
  have h₁ : P ∣ Q.comp (-X) := hPQ.dvd_of_dvd_mul_left ⟨_, h.symm⟩
  have h₂ : Q.comp (-X) ∣ P :=
    hreflect.dvd_of_dvd_mul_right ⟨Q, by rw [h, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h₂ h₁
  obtain ⟨k, -, hk⟩ := isUnit_iff.mp u.isUnit
  rw [← hk] at hu
  rcases eq_or_ne Q 0 with rfl | hQ
  · left
    rw [← hu, zero_comp, zero_mul]
  · have hQ' : Q.comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr hQ
    have hsq : (C (k ^ 2 - 1) : ℝ[X]) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hQ hQ')
      rw [← hu, mul_comp, C_comp, comp_neg_X_comp_neg_X] at h
      simp only [C_sub, C_pow, C_1]
      linear_combination h
    have hk1 : (k - 1) * (k + 1) = 0 := by
      have := C_eq_zero.mp hsq
      linear_combination this
    rcases mul_eq_zero.mp hk1 with h1 | h1
    · left
      rw [← hu, sub_eq_zero.mp h1, C_1, mul_one]
    · right
      rw [← hu, eq_neg_of_add_eq_zero_left h1, C_neg, C_1, mul_neg, mul_one]

/-- Coprime real polynomials `P` and `Q` have equal modulus at infinitely many points `iy` of the
imaginary axis if and only if they do so at every such point, if and only if
`P(X) P(-X) = Q(X) Q(-X)`, if and only if `P(X) = Q(-X)` or `P(X) = -Q(-X)`. -/
theorem norm_eq_on_imaginary_axis_tfae_of_isCoprime (P Q : ℝ[X]) (hPQ : IsCoprime P Q) :
    List.TFAE
      [{y : ℝ | ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖}.Infinite,
        P * P.comp (-X) = Q * Q.comp (-X),
        P = Q.comp (-X) ∨ P = -Q.comp (-X),
        ∀ y : ℝ, ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖] := by
  tfae_have 1 → 2 := reflected_product_eq_of_infinite P Q
  tfae_have 2 → 3 := eq_reflect_or_neg P Q hPQ
  tfae_have 3 → 4 := by
    rintro (rfl | rfl) y <;> rw [norm_eq_iff_aeval_eq] <;> congr 1
    · rw [comp_neg_X_comp_neg_X, mul_comm]
    · rw [neg_comp, comp_neg_X_comp_neg_X, neg_mul_neg, mul_comm]
  tfae_have 4 → 1 := fun h => by simp only [h, Set.ofPred_true, Set.infinite_univ]
  tfae_finish

/-- Without any hypothesis on the real polynomials `P` and `Q`, equal modulus at more
points `iy` with `0 ≤ y` than the larger degree already gives equal modulus at every real `y`. This
happens exactly when `P = G(X) S(X)` and `Q = G(X) S(-X)` or `Q = -G(X) S(-X)` for real polynomials
`G` and `S`. -/
theorem norm_eq_on_imaginary_axis_tfae (P Q : ℝ[X]) :
    List.TFAE
      [∃ s : Finset ℝ, max P.natDegree Q.natDegree < s.card ∧
          ∀ y ∈ s, 0 ≤ y ∧ ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖,
        P * P.comp (-X) = Q * Q.comp (-X),
        ∃ G S : ℝ[X], P = G * S ∧ (Q = G * S.comp (-X) ∨ Q = -(G * S.comp (-X))),
        ∀ y : ℝ, ‖aeval (Complex.I * y) P‖ = ‖aeval (Complex.I * y) Q‖] := by
  tfae_have 1 → 2 := fun ⟨s, hcard, hs⟩ => reflected_product_eq_of_nonneg P Q s hcard hs
  tfae_have 2 → 3 := by
    intro h
    rcases eq_or_ne Q 0 with rfl | hQ
    · refine ⟨0, 0, ?_, Or.inl (by simp)⟩
      rw [zero_mul, mul_eq_zero] at h
      rcases h with h | h
      · rw [h, zero_mul]
      · rw [comp_neg_X_eq_zero_iff.mp h, zero_mul]
    · classical
      let _ := EuclideanDomain.gcdMonoid ℝ[X]
      have hG : gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
      have hG' : (gcd P Q).comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr hG
      have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
      have hP' := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left P Q)
      have hQ' := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right P Q)
      generalize gcd P Q = G at *
      generalize P / G = S at *
      generalize Q / G = T at *
      subst hP' hQ'
      have hST : S * S.comp (-X) = T * T.comp (-X) := by
        apply mul_left_cancel₀ (mul_ne_zero hG hG')
        simp only [mul_comp] at h
        linear_combination h
      refine ⟨G, S, rfl, ?_⟩
      rcases eq_reflect_or_neg S T hcop hST with hS | hS
      · left
        rw [hS, comp_neg_X_comp_neg_X]
      · right
        rw [hS, neg_comp, comp_neg_X_comp_neg_X, mul_neg, neg_neg]
  tfae_have 3 → 4 := by
    rintro ⟨G, S, rfl, rfl | rfl⟩ y <;> rw [norm_eq_iff_aeval_eq] <;> congr 1 <;>
      simp only [neg_comp, mul_comp, comp_neg_X_comp_neg_X] <;> ring
  tfae_have 4 → 1 := fun h => by
    obtain ⟨s, hs, hcard⟩ :=
      (Set.Ici_infinite (0 : ℝ)).exists_subset_card_eq (max P.natDegree Q.natDegree + 1)
    exact ⟨s, by omega, fun y hy => ⟨hs hy, h y⟩⟩
  tfae_finish

end D5.S3.Analysis.NormPreservingRationalStep
