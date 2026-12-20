/- GID: D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesSpecialFiber
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesSpecialFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The degree Rees special fiber is the degree-initial quotient. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The degree Rees presentation of a univariate quotient and its special fiber.

The source variables with indices 0 and 1 are X and t respectively.
The univariate variable in the target over S[X] / I is t.
-/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber

open Polynomial
open scoped BigOperators

set_option autoImplicit false

variable {S : Type*} [CommRing S]

local notation "P" => MvPolynomial (Fin 2) S

/-- Evaluate the two variables at the original univariate variable and zero. -/
@[expose] noncomputable def specializeZero : P →ₐ[S] S[X] :=
  MvPolynomial.aeval ![X, 0]

/-- Dehomogenize at the second variable equal to one. -/
private noncomputable def specializeOne : P →ₐ[S] S[X] :=
  MvPolynomial.aeval ![X, 1]

/-- The map to the quotient-coefficient polynomial ring defining the degree Rees algebra.
The second variable is the Rees parameter. -/
@[expose] noncomputable def presentation (I : Ideal S[X]) : P →+* (S[X] ⧸ I)[X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp ((Ideal.Quotient.mk I).comp Polynomial.C))
    ![Polynomial.C (Ideal.Quotient.mk I X) * X, X]

private lemma presentation_X_zero (I : Ideal S[X]) :
    presentation I (MvPolynomial.X 0) = C (Ideal.Quotient.mk I X) * X := by
  simp [presentation]

private lemma presentation_C (I : Ideal S[X]) (a : S) :
    presentation I (MvPolynomial.C a) = C (Ideal.Quotient.mk I (C a)) := by
  simp [presentation]

private lemma specializeOne_monomial (d : Fin 2 →₀ ℕ) (a : S) :
    specializeOne (MvPolynomial.monomial d a) = monomial (d 0) a := by
  simp [specializeOne, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_two, C_mul_X_pow_eq_monomial]

private lemma specializeOne_natDegree_le {q : P} {n : ℕ} (hq : q.IsHomogeneous n) :
    (specializeOne q).natDegree ≤ n := by
  classical
  rw [q.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [specializeOne_monomial]
  have hdeg := hq.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  exact (natDegree_monomial_le (q.coeff d)).trans (by omega)

private lemma specializeZero_homogenize (p : S[X]) (n : ℕ) :
    specializeZero (p.homogenize n) = monomial n (p.coeff n) := by
  classical
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [specializeZero, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
      Fin.prod_univ_two, C_mul_X_pow_eq_monomial]
  · intro b hb hne
    have hsum := Finset.mem_antidiagonal.mp hb
    have hpos : b.2 ≠ 0 := by
      intro hz
      apply hne
      exact Prod.ext (by omega) hz
    simp [specializeZero, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
      Fin.prod_univ_two, zero_pow hpos]
  · simp

private lemma presentation_monomial (I : Ideal S[X]) (d : Fin 2 →₀ ℕ) (a : S) :
    presentation I (MvPolynomial.monomial d a) =
      C (Ideal.Quotient.mk I (monomial (d 0) a)) * X ^ (d 0 + d 1) := by
  rw [MvPolynomial.monomial_eq, map_mul, presentation_C, Finsupp.prod_fintype, map_prod]
  · have hparameter : presentation I (MvPolynomial.X 1) = X := by simp [presentation]
    simp [Fin.prod_univ_two, presentation_X_zero, hparameter, pow_add, mul_assoc,
      ← C_mul_X_pow_eq_monomial,
      mul_pow (C (Ideal.Quotient.mk I (X : S[X]))) (X : (S[X] ⧸ I)[X]) (d 0)]
  · exact fun _ => pow_zero _

private lemma presentation_homogeneous (I : Ideal S[X]) {q : P} {n : ℕ}
    (hq : q.IsHomogeneous n) :
    presentation I q = monomial n (Ideal.Quotient.mk I (specializeOne q)) := by
  classical
  rw [q.as_sum, map_sum, map_sum, map_sum]
  simp only [← C_mul_X_pow_eq_monomial, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg := hq.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  rw [presentation_monomial, ← hdeg, specializeOne_monomial]

/-- Homogenizing a polynomial of degree at most n gives a relation in the presentation
exactly when the polynomial belongs to I. -/
private lemma homogenize_mem_ker_iff (I : Ideal S[X]) (f : S[X]) {n : ℕ}
    (hn : f.natDegree ≤ n) :
    f.homogenize n ∈ RingHom.ker (presentation I) ↔ f ∈ I := by
  rw [RingHom.mem_ker, presentation_homogeneous I (isHomogeneous_homogenize f)]
  change monomial n (Ideal.Quotient.mk I (MvPolynomial.aeval ![X, 1] (f.homogenize n))) =
    0 ↔ f ∈ I
  rw [aeval_homogenize_X_one f hn, monomial_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma presentation_eq_sum (I : Ideal S[X]) (q : P) :
    presentation I q =
      ∑ n ∈ Finset.range (q.totalDegree + 1),
        monomial n (Ideal.Quotient.mk I
          (specializeOne (MvPolynomial.homogeneousComponent n q))) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact presentation_homogeneous I (MvPolynomial.homogeneousComponent_isHomogeneous n q)

/-- The degree-n coefficient of the presentation is the class of the dehomogenized
degree-n homogeneous component. -/
private lemma coeff_presentation (I : Ideal S[X]) (q : P) (n : ℕ) :
    (presentation I q).coeff n =
      Ideal.Quotient.mk I (specializeOne (MvPolynomial.homogeneousComponent n q)) := by
  classical
  rw [presentation_eq_sum, finsetSum_coeff]
  by_cases hn : n ∈ Finset.range (q.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro b _ hne
      simp [coeff_monomial, hne]
  · have hlt : q.totalDegree < n := by
      simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using hn
    rw [MvPolynomial.homogeneousComponent_eq_zero n q hlt, map_zero, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ n := fun h => hn (h ▸ hb)
    simp [coeff_monomial, hne]

/-- Every homogeneous component of a relation dehomogenizes to an element of I. -/
private lemma dehomogeneous_mem_of_ker (I : Ideal S[X]) {q : P}
    (hq : q ∈ RingHom.ker (presentation I)) (n : ℕ) :
    specializeOne (MvPolynomial.homogeneousComponent n q) ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_presentation, RingHom.mem_ker.mp hq, coeff_zero]

open D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle

private lemma monomial_mem_degreeInitialIdeal_of_natDegree_le (I : Ideal S[X])
    {f : S[X]} (hf : f ∈ I) {n : ℕ} (hdeg : f.natDegree ≤ n) :
    monomial n (f.coeff n) ∈ degreeInitialIdeal I := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · simp [coeff_eq_zero_of_natDegree_lt hlt]
  · rw [← heq, coeff_natDegree]
    exact Ideal.subset_span ⟨f, hf, rfl⟩

private lemma specializeZero_mem_degreeInitialIdeal (I : Ideal S[X]) {q : P}
    (hq : q ∈ RingHom.ker (presentation I)) :
    specializeZero q ∈ degreeInitialIdeal I := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent q, map_sum]
  refine (degreeInitialIdeal I).sum_mem fun n _ => ?_
  have hhom := MvPolynomial.homogeneousComponent_isHomogeneous n q
  have hre : (specializeOne (MvPolynomial.homogeneousComponent n q)).homogenize n =
      MvPolynomial.homogeneousComponent n q :=
    Polynomial.homogenize_eq_of_isHomogeneous hhom rfl
  rw [← hre, specializeZero_homogenize]
  exact monomial_mem_degreeInitialIdeal_of_natDegree_le I
    (dehomogeneous_mem_of_ker I hq n) (specializeOne_natDegree_le hhom)

/-- The specialization at t=0 of the kernel of the degree Rees presentation
is exactly the highest-degree initial ideal. -/
private theorem map_ker_presentation (I : Ideal S[X]) :
    (RingHom.ker (presentation I)).map specializeZero.toRingHom = degreeInitialIdeal I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun q hq => specializeZero_mem_degreeInitialIdeal I hq
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    have hker : f.homogenize f.natDegree ∈ RingHom.ker (presentation I) :=
      (homogenize_mem_ker_iff I f le_rfl).mpr hf
    have himage := Ideal.mem_map_of_mem specializeZero.toRingHom hker
    change specializeZero (f.homogenize f.natDegree) ∈ _ at himage
    change monomial f.natDegree f.leadingCoeff ∈
      (RingHom.ker (presentation I)).map specializeZero.toRingHom
    simpa only [specializeZero_homogenize, coeff_natDegree] using himage

/-- Include the univariate polynomials as polynomials independent of t. -/
private noncomputable def includeX : S[X] →ₐ[S] P :=
  Polynomial.aeval (MvPolynomial.X 0)

private lemma specializeZero_comp_includeX :
    (specializeZero : P →ₐ[S] S[X]).comp includeX = AlgHom.id S S[X] := by
  apply Polynomial.algHom_ext
  simp [includeX, specializeZero]

private lemma specializeZero_surjective : Function.Surjective (specializeZero : P →ₐ[S] S[X]) := by
  intro f
  exact ⟨includeX f, DFunLike.congr_fun specializeZero_comp_includeX f⟩

/-- An element of the degree-initial ideal is the specialization of an actual
relation in the presentation. -/
private theorem mem_degreeInitialIdeal_iff (I : Ideal S[X]) (g : S[X]) :
    g ∈ degreeInitialIdeal I ↔
      ∃ q ∈ RingHom.ker (presentation I), specializeZero q = g := by
  rw [← map_ker_presentation]
  exact Ideal.mem_map_iff_of_surjective specializeZero.toRingHom specializeZero_surjective

private lemma ker_specializeZero :
    RingHom.ker (specializeZero : P →ₐ[S] S[X]).toRingHom =
      Ideal.span ({MvPolynomial.X 1} : Set P) := by
  let J : Ideal P := Ideal.span {MvPolynomial.X 1}
  have hvar : MvPolynomial.X 1 ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have hmap : ((Ideal.Quotient.mkₐ S J).comp includeX).comp specializeZero =
      Ideal.Quotient.mkₐ S J := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [specializeZero, includeX]
    · simpa [specializeZero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hvar).symm
  apply le_antisymm
  · intro q hq
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := DFunLike.congr_fun hmap q
    change (Ideal.Quotient.mkₐ S J) (includeX (specializeZero q)) =
      (Ideal.Quotient.mkₐ S J) q at h
    have hz : specializeZero q = 0 := hq
    simpa [hz, Ideal.Quotient.mkₐ_eq_mk] using h.symm
  · apply Ideal.span_le.mpr
    rintro _ rfl
    change specializeZero (MvPolynomial.X 1) = 0
    simp [specializeZero]

/-- The degree Rees presentation ring, as a subring of (S[X]/I)[t]. -/
noncomputable abbrev degreeRees (I : Ideal S[X]) := (presentation I).range

/-- The actual element t in the degree Rees ring. -/
@[expose] noncomputable def parameter (I : Ideal S[X]) : degreeRees I :=
  (presentation I).rangeRestrict (MvPolynomial.X 1)

@[simp]
private lemma coe_parameter (I : Ideal S[X]) :
    (parameter I : (S[X] ⧸ I)[X]) = X := by
  change presentation I (MvPolynomial.X 1) = X
  simp [presentation]

/-- The principal ideal generated by t in the degree Rees ring. -/
@[expose] noncomputable def fiberIdeal (I : Ideal S[X]) : Ideal (degreeRees I) :=
  Ideal.span {parameter I}

private noncomputable def fiberPresentation (I : Ideal S[X]) :
    P →+* (degreeRees I ⧸ fiberIdeal I) :=
  (Ideal.Quotient.mk (fiberIdeal I)).comp (presentation I).rangeRestrict

private noncomputable def initialPresentation (I : Ideal S[X]) :
    P →+* (S[X] ⧸ degreeInitialIdeal I) :=
  (Ideal.Quotient.mk (degreeInitialIdeal I)).comp specializeZero.toRingHom

private lemma fiberPresentation_surjective (I : Ideal S[X]) :
    Function.Surjective (fiberPresentation I) :=
  Ideal.Quotient.mk_surjective.comp (presentation I).rangeRestrict_surjective

private lemma initialPresentation_surjective (I : Ideal S[X]) :
    Function.Surjective (initialPresentation I) :=
  Ideal.Quotient.mk_surjective.comp specializeZero_surjective

private lemma ker_fiberPresentation (I : Ideal S[X]) :
    RingHom.ker (fiberPresentation I) =
      Ideal.span {MvPolynomial.X 1} ⊔ RingHom.ker (presentation I) := by
  rw [fiberPresentation, ← RingHom.comap_ker, Ideal.mk_ker]
  have h : fiberIdeal I =
      (Ideal.span ({MvPolynomial.X 1} : Set P)).map (presentation I).rangeRestrict := by
    have hparameter : parameter I = (presentation I).rangeRestrict (MvPolynomial.X 1) := by
      apply Subtype.ext
      change (parameter I : (S[X] ⧸ I)[X]) = presentation I (MvPolynomial.X 1)
      rw [coe_parameter]
      simp [presentation]
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {parameter I} = Ideal.span {(presentation I).rangeRestrict (MvPolynomial.X 1)}
    rw [hparameter]
  rw [h, Ideal.comap_map_of_surjective _ (presentation I).rangeRestrict_surjective,
    ← RingHom.ker_eq_comap_bot, RingHom.ker_rangeRestrict]

private lemma ker_initialPresentation (I : Ideal S[X]) :
    RingHom.ker (initialPresentation I) =
      Ideal.span {MvPolynomial.X 1} ⊔ RingHom.ker (presentation I) := by
  rw [initialPresentation, ← RingHom.comap_ker, Ideal.mk_ker, ← ker_specializeZero]
  apply le_antisymm
  · intro q hq
    obtain ⟨r, hr, heq⟩ := (mem_degreeInitialIdeal_iff I (specializeZero q)).mp hq
    refine Submodule.mem_sup.mpr ⟨q - r, ?_, r, hr, sub_add_cancel _ _⟩
    change specializeZero (q - r) = 0
    rw [map_sub, heq, sub_self]
  · rw [sup_le_iff]
    constructor
    · intro q hq
      change specializeZero q ∈ degreeInitialIdeal I
      rw [show specializeZero q = 0 from hq]
      exact (degreeInitialIdeal I).zero_mem
    · exact fun q hq => specializeZero_mem_degreeInitialIdeal I hq

/-- The special fiber of the degree Rees presentation, obtained by quotienting by
the actual class of t in the range, is the degree-initial quotient. -/
noncomputable def specialFiberEquiv (I : Ideal S[X]) :
    (degreeRees I ⧸ fiberIdeal I) ≃+* (S[X] ⧸ degreeInitialIdeal I) :=
  (RingHom.quotientKerEquivOfSurjective (f := fiberPresentation I)
    (fiberPresentation_surjective I)).symm.trans
    ((Ideal.quotEquivOfEq ((ker_fiberPresentation I).trans (ker_initialPresentation I).symm)).trans
      (RingHom.quotientKerEquivOfSurjective (f := initialPresentation I)
        (initialPresentation_surjective I)))

/-- The equivalence is induced by substitution t=0 on the presentation ring. -/
lemma specialFiberEquiv_mk (I : Ideal S[X]) (q : P) :
    specialFiberEquiv I (Ideal.Quotient.mk (fiberIdeal I) ((presentation I).rangeRestrict q)) =
      Ideal.Quotient.mk (degreeInitialIdeal I) (specializeZero q) := by
  change specialFiberEquiv I (fiberPresentation I q) = initialPresentation I q
  unfold specialFiberEquiv
  rw [RingEquiv.trans_apply,
    RingHom.quotientKerEquivOfSurjective_symm_apply
      (f := fiberPresentation I) (fiberPresentation_surjective I) q,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk (initialPresentation_surjective I)]

/-- The coefficient algebra structure on the presentation range, induced by the
constant polynomials in the source. -/
noncomputable instance degreeReesAlgebra (I : Ideal S[X]) : Algebra S (degreeRees I) :=
  ((presentation I).rangeRestrict.comp MvPolynomial.C).toAlgebra

/-- The special-fiber equivalence respects the coefficient ring S. -/
@[expose] noncomputable def specialFiberAlgEquiv (I : Ideal S[X]) :
    (degreeRees I ⧸ fiberIdeal I) ≃ₐ[S] (S[X] ⧸ degreeInitialIdeal I) := by
  refine AlgEquiv.ofRingEquiv (f := specialFiberEquiv I) ?_
  intro a
  change specialFiberEquiv I
      (Ideal.Quotient.mk (fiberIdeal I) ((presentation I).rangeRestrict (MvPolynomial.C a))) =
    Ideal.Quotient.mk (degreeInitialIdeal I) (C a)
  rw [specialFiberEquiv_mk]
  simp [specializeZero]

end D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
