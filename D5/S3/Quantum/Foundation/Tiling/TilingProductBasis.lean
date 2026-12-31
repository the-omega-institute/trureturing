/- GID: D5/S3/Quantum/Foundation/Tiling/TilingProductBasis
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/Tiling/TilingProductBasis
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite translational tilings transfer character restrictions to orthonormal product bases with a nonspectral local obstruction. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Foundation.Tiling.TilingProductBasis
variable {G I A B : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype A] [Fintype B]

def scale (T : Type*) [Fintype T] : ℂ := ↑((Real.sqrt (Fintype.card T : ℝ))⁻¹)
def restriction {T : Type*} [Fintype T] (f : T → G) (χ : AddChar G ℂ) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 (fun x => scale T * χ (f x))

def productVector (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B) : EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 (fun x => u x.1 * v x.2)

theorem inner_restriction {T : Type*} [Fintype T] (f : T → G) (χ ψ : AddChar G ℂ) :
    inner ℂ (restriction f χ) (restriction f ψ) =
      (scale T * scale T) * ∑ x, (χ⁻¹ * ψ) (f x) := by
  rw [restriction, restriction, EuclideanSpace.inner_toLp_toLp, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.star_apply, star_mul, Complex.star_def, scale, Complex.conj_ofReal, AddChar.mul_apply,
    AddChar.inv_apply', AddChar.inv_apply_eq_conj]
  ring

theorem scale_sq {T : Type*} [Fintype T] [Nonempty T] :
    scale T * scale T = (Fintype.card T : ℂ)⁻¹ := by
  have hn : 0 ≤ (Fintype.card T : ℝ) := by positivity
  unfold scale
  rw [← Complex.ofReal_mul, ← mul_inv_rev, ← pow_two, Real.sq_sqrt hn, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem restriction_unit {T : Type*} [Fintype T] [Nonempty T] (f : T → G) (χ : AddChar G ℂ) :
    inner ℂ (restriction f χ) (restriction f χ) = 1 := by
  rw [inner_restriction, scale_sq, inv_mul_cancel]
  simp

theorem inner_productVector (u u' : EuclideanSpace ℂ A) (v v' : EuclideanSpace ℂ B) :
    inner ℂ (productVector u v) (productVector u' v') =
      inner ℂ u u' * inner ℂ v v' := by
  rw [productVector, productVector, EuclideanSpace.inner_toLp_toLp]
  change (∑ x : A × B, u' x.1 * v' x.2 * star (u x.1 * v x.2)) = _
  rw [Fintype.sum_prod_type, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [star_mul, Pi.star_apply]
  ring

def joint (f : A → G) (g : B → G) (χ : AddChar G ℂ) :=
  productVector (restriction f χ) (restriction g χ)

theorem inner_joint (f : A → G) (g : B → G) (e : A × B ≃ G)
    (he : ∀ x, e x = f x.1 + g x.2) (χ ψ : AddChar G ℂ) :
    inner ℂ (joint f g χ) (joint f g ψ) =
      (scale A * scale A) * (scale B * scale B) * ∑ x : G, (χ⁻¹ * ψ) x := by
  rw [joint, joint, inner_productVector, inner_restriction, inner_restriction]
  rw [← e.sum_comp]
  have hs : (∑ x : A × B, (χ⁻¹ * ψ) (e x)) =
      (∑ a : A, (χ⁻¹ * ψ) (f a)) * ∑ b : B, (χ⁻¹ * ψ) (g b) := by
    simp only [he, AddChar.map_add_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  rw [hs]
  ring

omit [Fintype I] in
theorem joint_orthonormal [Nonempty A] [Nonempty B]
    (f : A → G) (g : B → G) (e : A × B ≃ G)
    (he : ∀ x, e x = f x.1 + g x.2)
    (c : I → AddChar G ℂ) (hc : Function.Injective c) :
    Orthonormal ℂ (fun i => joint f g (c i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, joint, inner_productVector, restriction_unit, restriction_unit, one_mul]
  · rw [ite_eq_right h, inner_joint f g e he, AddChar.sum_eq_ite]
    have hn : (c i)⁻¹ * c j ≠ (0 : AddChar G ℂ) := by
      intro hh
      rw [← AddChar.one_eq_zero] at hh
      have hh' := congrArg (fun z => c i * z) hh
      simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at hh'
      exact h (hc hh'.symm)
    rw [ite_eq_right hn, mul_zero]

/-- A finite labelled carrier is spectral if a full local set of pairwise
orthogonal character restrictions exists. The condition uses actual additive characters. -/
def Spectral {T : Type*} [Fintype T] (f : T → G) : Prop :=
  ∃ c : T → AddChar G ℂ, Function.Injective c ∧
    ∀ i j, i ≠ j → (∑ x, ((c i)⁻¹ * c j) (f x)) = 0

theorem restriction_orthonormal_iff {T : Type*} [Fintype T] [Nonempty T]
    (f : T → G) (c : T → AddChar G ℂ) :
    Orthonormal ℂ (fun i => restriction f (c i)) ↔
      Function.Injective c ∧
      ∀ i j, i ≠ j → (∑ x, ((c i)⁻¹ * c j) (f x)) = 0 := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact h.linearIndependent.injective (congrArg (restriction f) hij)
    · intro i j hij
      have hzero := (orthonormal_iff_ite.mp h) i j
      rw [ite_eq_right hij, inner_restriction, scale_sq] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  · rintro ⟨_, h⟩
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, restriction_unit]
    · rw [ite_eq_right hij, inner_restriction, h i j hij, mul_zero]

theorem joint_basis [Nonempty A] [Nonempty B]
    (f : A → G) (g : B → G) (e : A × B ≃ G)
    (he : ∀ x, e x = f x.1 + g x.2)
    (c : I → AddChar G ℂ) (hc : Function.Injective c)
    (hcard : Fintype.card I = Fintype.card G) :
    ∃ b : OrthonormalBasis I ℂ (EuclideanSpace ℂ (A × B)),
      ∀ i, b i = joint f g (c i) := by
  classical
  have hon := joint_orthonormal f g e he c hc
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (A × B)) = Fintype.card I := by
    rw [finrank_euclideanSpace, hcard, Fintype.card_congr e]
  have hrestr : Orthonormal ℂ (Set.univ.domRestrict (fun i => joint f g (c i))) :=
    hon.comp Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := hrestr.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩

/-- A nonspectral tile gives an actual orthonormal product basis with no subset
of its left factors forming a complete local orthonormal basis. -/
theorem nonspectral_tile_product_basis [Nonempty A] [Nonempty B]
    (f : A → G) (g : B → G) (e : A × B ≃ G)
    (he : ∀ x, e x = f x.1 + g x.2)
    (c : I → AddChar G ℂ) (hc : Function.Injective c)
    (hcard : Fintype.card I = Fintype.card G) (hn : ¬ Spectral f) :
    (∃ b : OrthonormalBasis I ℂ (EuclideanSpace ℂ (A × B)),
        ∀ i, b i = productVector (restriction f (c i)) (restriction g (c i))) ∧
    ¬ ∃ σ : A → I, Orthonormal ℂ (fun a => restriction f (c (σ a))) := by
  refine ⟨joint_basis f g e he c hc hcard, ?_⟩
  rintro ⟨σ, hσ⟩
  exact hn ⟨c ∘ σ, (restriction_orthonormal_iff f (c ∘ σ)).mp hσ⟩

/-- If the frequency labels form an additive copy of the dual, forbidden
nonzero Fourier differences force a spectrum to be a translational complement
of a carrier of complementary cardinality. This is the finite packing step
in the two-layer nonspectral tile argument. -/
theorem spectrum_forces_complement {K : Type*} [Fintype K]
    (f : A → G) (k : K → G) (hk : Function.Injective k)
    (c : G ≃ AddChar G ℂ)
    (hadd : ∀ x y : G, c (x + y) = c x * c y)
    (hcard : Fintype.card A * Fintype.card K = Fintype.card G)
    (hforbidden : ∀ i j : K, i ≠ j → (∑ x : A, c (k i - k j) (f x)) ≠ 0)
    (hs : Spectral f) :
    ∃ t : A → G, Function.Bijective (fun x : A × K => t x.1 + k x.2) := by
  classical
  obtain ⟨s, hs, hsz⟩ := hs
  let t : A → G := fun i => c.symm (s i)
  have ht : Function.Injective t := c.symm.injective.comp hs
  have hcs : ∀ i, c (t i) = s i := fun i => c.apply_symm_apply _
  refine ⟨t, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    change t a + k i = t b + k j at h
    have hdiff : t b - t a = k i - k j := by
      calc
        t b - t a = (t b + k j) - t a - k j := by abel
        _ = (t a + k i) - t a - k j := by rw [h]
        _ = k i - k j := by abel
    have hab : a = b := by
      by_contra hn
      have hij : i ≠ j := by
        intro hij
        subst j
        exact hn (ht (add_right_cancel h))
      have he : (s a)⁻¹ * s b = c (k i - k j) := by
        rw [← hdiff, ← hcs a, ← hcs b, sub_eq_add_neg, hadd]
        have h0 : c 0 = 1 := by
          have h := hadd 0 0
          simp only [zero_add] at h
          exact (mul_left_cancel ((mul_one (c 0)).trans h)).symm
        have hneg : c (-t a) = (c (t a))⁻¹ := by
          apply mul_left_cancel (a := c (t a))
          rw [← hadd, add_neg_cancel, h0, mul_inv_cancel]
        rw [hneg, mul_comm]
      exact hforbidden i j hij (he ▸ hsz a b hn)
    subst b
    exact Prod.ext rfl (hk (add_left_cancel h))
  · simpa only [Fintype.card_prod] using hcard

/-- A finite no-complement certificate and forbidden Fourier differences
are sufficient for the actual quantum local obstruction. -/
theorem nonspectral_of_no_complement {K : Type*} [Fintype K]
    (f : A → G) (k : K → G) (hk : Function.Injective k)
    (c : G ≃ AddChar G ℂ)
    (hadd : ∀ x y : G, c (x + y) = c x * c y)
    (hcard : Fintype.card A * Fintype.card K = Fintype.card G)
    (hforbidden : ∀ i j : K, i ≠ j → (∑ x : A, c (k i - k j) (f x)) ≠ 0)
    (hn : ¬ ∃ t : A → G, Function.Bijective (fun x : A × K => t x.1 + k x.2)) :
    ¬ Spectral f := by
  intro hs
  exact hn (spectrum_forces_complement f k hk c hadd hcard hforbidden hs)

end D5.S3.Quantum.Foundation.Tiling.TilingProductBasis
