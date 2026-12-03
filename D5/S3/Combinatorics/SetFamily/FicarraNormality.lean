/- GID: D5/S3/Combinatorics/SetFamily/FicarraNormality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/FicarraNormality
   mirror-E: none(waiver:theorem-has-no-separate-numeric-evidence)
   anchors: []
   utility: none
   digest: Integral monomial holes obstruct normality of three componentwise discrete polymatroid algebras. -/

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.ReesAlgebra

/-! # Normality in Ficarra's Question 4.3

The downward closure of four bivariate points gives a componentwise discrete
polymatroid whose full monomial algebra, base ring and Rees algebra each have
an integral element in their own fraction field outside that ring.
-/

open MvPolynomial
open scoped Pointwise

set_option autoImplicit false

namespace D5.S3.Combinatorics.SetFamily.FicarraNormality

section Support
variable {σ K : Type*} [CommRing K]

/-- The polynomials supported in an additive submonoid of the exponent monoid. -/
noncomputable def supportedAlgebra (M : AddSubmonoid (σ →₀ ℕ)) :
    Subalgebra K (MvPolynomial σ K) where
  carrier := {p | ∀ m ∈ p.support, m ∈ M}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro p q hp hq m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp _ h
    · exact hq _ h
  one_mem' := by
    classical
    change ∀ m ∈ (1 : MvPolynomial σ K).support, m ∈ M
    rw [one_def, support_monomial]
    split_ifs <;> simp
  mul_mem' := by
    classical
    intro p q hp hq m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
    exact M.add_mem (hp _ ha) (hq _ hb)
  algebraMap_mem' := by
    classical
    intro c
    change ∀ m ∈ (algebraMap K (MvPolynomial σ K) c).support, m ∈ M
    rw [MvPolynomial.algebraMap_eq, C_apply, support_monomial]
    split_ifs <;> simp

private theorem monomial_mem_supportedAlgebra [Nontrivial K] (M : AddSubmonoid (σ →₀ ℕ))
    (m : σ →₀ ℕ) :
    monomial m (1 : K) ∈ supportedAlgebra M ↔ m ∈ M := by
  classical
  change (∀ a ∈ (monomial m (1 : K)).support, a ∈ M) ↔ _
  simp [support_monomial]

/-- The semigroup-ring support characterization of a monomial-generated subalgebra. -/
private theorem adjoin_monomials_eq (E : Set (σ →₀ ℕ)) :
    Algebra.adjoin K ((fun a => monomial a (1 : K)) '' E) =
      supportedAlgebra (AddSubmonoid.closure E) := by
  classical
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩ b hb
    by_cases h : (1 : K) = 0
    · simp [h] at hb
    · have : b = a := by simpa [support_monomial, h] using hb
      exact this ▸ AddSubmonoid.subset_closure ha
  · let A := Algebra.adjoin K ((fun a => monomial a (1 : K)) '' E)
    have hmono (a : σ →₀ ℕ) (ha : a ∈ AddSubmonoid.closure E) :
        monomial a (1 : K) ∈ A := by
      induction ha using AddSubmonoid.closure_induction with
      | mem a ha => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ ha)
      | zero => rw [← one_def]; exact A.one_mem
      | add a b _ _ ha hb =>
        simpa [monomial_mul_monomial] using A.mul_mem ha hb
    intro p hp
    change p ∈ A
    have hsum : (∑ a ∈ p.support, monomial a (p.coeff a)) ∈ A := by
      apply A.sum_mem
      intro a ha
      have ha' := hmono a (hp a ha)
      simpa [MvPolynomial.algebraMap_eq, C_mul_monomial] using
        A.mul_mem (A.algebraMap_mem (p.coeff a)) ha'
    rwa [← p.as_sum] at hsum

/-- The height-one slice of an additive monoid generated at height one. -/
private theorem degree_one_closure {M : Type*} [AddCommMonoid M] (degree : M →+ ℕ)
    (E : Set M) (hE : ∀ a ∈ E, degree a = 1) (a : M) (ha : degree a = 1) :
    a ∈ AddSubmonoid.closure E ↔ a ∈ E := by
  refine ⟨fun h => ?_, fun h => AddSubmonoid.subset_closure h⟩
  have hslice (b : M) (hb : b ∈ AddSubmonoid.closure E) :
      (degree b = 0 → b = 0) ∧ (degree b = 1 → b ∈ E) := by
    induction hb using AddSubmonoid.closure_induction with
    | mem b hb => exact ⟨by simp [hE b hb], fun _ => hb⟩
    | zero => simp
    | add b c _ _ hb hc =>
      rw [map_add]
      constructor
      · intro h
        rw [hb.1 (by omega), hc.1 (by omega), add_zero]
      · intro h
        by_cases hz : degree b = 0
        · rw [hb.1 hz, zero_add]
          exact hc.2 (by omega)
        · rw [hc.1 (by omega), add_zero]
          exact hb.2 (by omega)
  exact (hslice a h).2 ha

end Support

section Fraction
variable {K P : Type*} [CommRing K] [CommRing P] [IsDomain P] [Algebra K P]

/-- Embed the fraction field of a subalgebra in the ambient fraction field. -/
noncomputable def fractionInclusion (A : Subalgebra K P) :
    FractionRing A →+* FractionRing P :=
  IsFractionRing.lift (g := (algebraMap P (FractionRing P)).comp A.val.toRingHom)
    ((IsFractionRing.injective P (FractionRing P)).comp Subtype.val_injective)

@[simp] private theorem fractionInclusion_algebraMap (A : Subalgebra K P) (a : A) :
    fractionInclusion A (algebraMap A (FractionRing A) a) =
      algebraMap P (FractionRing P) (a : P) :=
  IsFractionRing.lift_algebraMap _ _

/-- A cross-multiplied monomial identity and a positive power give an integral
element of the smaller fraction field. -/
private theorem fraction_integral (A : Subalgebra K P) (r : P) (a b c : A) (n : ℕ)
    (hn : 0 < n) (hb : (b : P) ≠ 0)
    (hdiv : r * b = a) (hpow : r ^ n = c) :
    let z := algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b
    fractionInclusion A z = algebraMap P (FractionRing P) r ∧ IsIntegral A z := by
  intro z
  have hmap : fractionInclusion A z = algebraMap P (FractionRing P) r := by
    have hb' : algebraMap P (FractionRing P) (b : P) ≠ 0 :=
      fun h => hb ((IsFractionRing.injective P (FractionRing P)) (by simpa using h))
    simp only [z, map_div₀, fractionInclusion_algebraMap]
    apply (div_eq_iff hb').2
    rw [← map_mul, hdiv]
  have hp : z ^ n = algebraMap A (FractionRing A) c := by
    apply (fractionInclusion A).injective
    rw [map_pow, hmap, ← map_pow, hpow, fractionInclusion_algebraMap]
  refine ⟨hmap, IsIntegral.of_pow hn ?_⟩
  rw [hp]
  exact isIntegral_algebraMap

/-- A polynomial missing from the subalgebra whose image in the ambient
fraction field comes from an integral element of the subalgebra's fraction field. -/
def HasIntegralHole (A : Subalgebra K P) (r : P) : Prop :=
  r ∉ A ∧ ∃ z : FractionRing A,
    fractionInclusion A z = algebraMap P (FractionRing P) r ∧ IsIntegral A z

private theorem not_integrallyClosed_of_integralHole {A : Subalgebra K P} {r : P}
    (hole : HasIntegralHole A r) : ¬ IsIntegrallyClosed A := by
  intro h
  obtain ⟨hr, z, hz, hi⟩ := hole
  obtain ⟨d, hd⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp h hi
  rw [← hd, fractionInclusion_algebraMap] at hz
  have he := IsFractionRing.injective P (FractionRing P) hz
  exact hr (he ▸ d.property)

end Fraction

abbrev Point := ℕ × ℕ

def facets : Set Point := {(3, 0), (2, 2), (1, 6), (0, 7)}

def faces : Set Point := {p | ∃ f ∈ facets, p ≤ f}

def maximalFaces (M : Set Point) : Set Point :=
  {p | p ∈ M ∧ ∀ q ∈ M, p ≤ q → q = p}

def coord (p : Point) (i : Fin 2) : ℕ := if i = 0 then p.1 else p.2

noncomputable def pointExponent (p : Point) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2

@[simp] private theorem pointExponent_apply (p : Point) (i : Fin 2) :
    pointExponent p i = coord p i := by
  fin_cases i <;> simp [pointExponent, coord]

private theorem pointExponent_le_iff {p q : Point} : pointExponent p ≤ pointExponent q ↔ p ≤ q := by
  constructor
  · intro h
    exact ⟨by simpa [coord] using h 0, by simpa [coord] using h 1⟩
  · intro h i
    fin_cases i
    · simpa [coord] using h.1
    · simpa [coord] using h.2

private theorem faces_finite : faces.Finite := by
  classical
  refine ((Finset.range 4).product (Finset.range 8)).finite_toSet.subset ?_
  rintro ⟨a,b⟩ ⟨⟨c,d⟩, hf, ha, hb⟩
  simp only [facets, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hf
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
  all_goals rcases hf with h | h | h | h <;> simp_all <;> omega

private theorem faces_downward {p q : Point} (hp : p ∈ faces) (hq : q ≤ p) : q ∈ faces := by
  obtain ⟨f, hf, hpf⟩ := hp
  exact ⟨f, hf, hq.trans hpf⟩

private theorem faces_units : (1, 0) ∈ faces ∧ (0, 1) ∈ faces := by
  exact ⟨⟨(3,0), by simp [facets], by decide⟩, ⟨(0,7), by simp [facets], by decide⟩⟩

private theorem maximalFaces_eq_facets : maximalFaces faces = facets := by
  ext p
  constructor
  · rintro ⟨⟨f, hf, hpf⟩, hmax⟩
    have h := hmax f ⟨f, hf, le_rfl⟩ hpf
    rwa [← h]
  · intro hp
    refine ⟨⟨p, hp, le_rfl⟩, ?_⟩
    rintro q ⟨f, hf, hqf⟩ hpq
    have hpf := hpq.trans hqf
    have hef : p = f := by
      simp only [facets, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hf
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hf with rfl | rfl | rfl | rfl <;>
        first | rfl | exfalso; exact (by decide : ¬ (_ : Point) ≤ _) hpf
    exact le_antisymm (hef ▸ hqf) hpq

abbrev Bivariate (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

noncomputable def xy (K : Type*) [CommRing K] (p : Point) : Bivariate K :=
  monomial (pointExponent p) 1

noncomputable def facetIdeal (K : Type*) [CommRing K] [IsDomain K] : Ideal (Bivariate K) :=
  Ideal.span (xy K '' maximalFaces faces)

private theorem xy_mem_span_iff (K : Type*) [CommRing K] [IsDomain K] (M : Set Point) (p : Point) :
    xy K p ∈ Ideal.span (xy K '' M) ↔ ∃ f ∈ M, f ≤ p := by
  classical
  have he : xy K '' M =
      (fun a => monomial a (1 : K)) '' (pointExponent '' M) := by
    rw [Set.image_image]
    rfl
  rw [he, mem_ideal_span_monomial_image]
  simp [xy, support_monomial, pointExponent_le_iff]

private theorem xy_mem_facetIdeal (K : Type*) [CommRing K] [IsDomain K] (p : Point) :
    xy K p ∈ facetIdeal K ↔ ∃ f ∈ facets, f ≤ p :=
  by rw [facetIdeal, maximalFaces_eq_facets]; exact xy_mem_span_iff K facets p

private theorem facetIdeal_eq_span_maximalFaces (K : Type*) [CommRing K] [IsDomain K] :
    facetIdeal K = Ideal.span (xy K '' maximalFaces faces) := by
  rfl

def degree (p : Point) : ℕ := p.1 + p.2

def degreeMonomials (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) : Set Point :=
  {p | (xy K p).IsHomogeneous d ∧ xy K p ∈ facetIdeal K}

private theorem pointExponent_degree (p : Point) : (pointExponent p).degree = degree p := by
  simp [pointExponent, degree, map_add]

private theorem xy_isHomogeneous_iff (K : Type*) [CommRing K] [IsDomain K] (p : Point) (d : ℕ) :
    (xy K p).IsHomogeneous d ↔ degree p = d := by
  constructor
  · intro h
    have hc : (xy K p).coeff (pointExponent p) ≠ 0 := by simp [xy]
    have hw := h hc
    change Finsupp.weight (fun _ : Fin 2 => (1 : ℕ)) (pointExponent p) = d at hw
    rwa [← Finsupp.degree_eq_weight_one, pointExponent_degree] at hw
  · intro hd
    exact isHomogeneous_monomial 1 ((pointExponent_degree p).trans hd)

private theorem degreeMonomials_homogeneous_iff (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) (p : Point) :
    p ∈ degreeMonomials K d ↔ (xy K p).IsHomogeneous d ∧ xy K p ∈ facetIdeal K := by
  rfl

/-- The complete list of degree components, including the empty components. -/
private theorem degreeMonomials_iff (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) (p : Point) :
    p ∈ degreeMonomials K d ↔
      degree p = d ∧
        ((d = 3 ∧ p.1 = 3) ∨ (4 ≤ d ∧ d ≤ 6 ∧ 2 ≤ p.1) ∨ 7 ≤ d) := by
  rcases p with ⟨a,b⟩
  rw [degreeMonomials_homogeneous_iff, xy_isHomogeneous_iff]
  change (a + b = d ∧ xy K (a,b) ∈ facetIdeal K) ↔ _
  rw [xy_mem_facetIdeal]
  have h : (∃ f ∈ facets, f ≤ (a,b)) ↔
      3 ≤ a ∨ (2 ≤ a ∧ 2 ≤ b) ∨ (1 ≤ a ∧ 6 ≤ b) ∨ 7 ≤ b := by
    simp [facets, Prod.le_def]
  rw [h]
  change (a + b = d ∧ _) ↔ (a + b = d ∧ _)
  simp only
  omega

/-- The polymatroid exchange axiom on the degree-d monomial set. -/
def HasExchange (B : Set Point) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ i : Fin 2, coord b i < coord a i →
    ∃ j : Fin 2, coord a j < coord b j ∧
      ∃ c ∈ B, pointExponent c =
        pointExponent a - Finsupp.single i 1 + Finsupp.single j 1

private theorem componentwise_exchange (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) :
    HasExchange (degreeMonomials K d) := by
  rintro ⟨a₁,a₂⟩ ha ⟨b₁,b₂⟩ hb i hi
  rw [degreeMonomials_iff] at ha hb
  change a₁ + a₂ = d ∧ _ at ha
  change b₁ + b₂ = d ∧ _ at hb
  fin_cases i
  · change b₁ < a₁ at hi
    refine ⟨1, by change a₂ < b₂; omega, (a₁-1, a₂+1), ?_, ?_⟩
    · rw [degreeMonomials_iff]
      change (a₁ - 1) + (a₂ + 1) = d ∧
        ((d = 3 ∧ a₁ - 1 = 3) ∨ (4 ≤ d ∧ d ≤ 6 ∧ 2 ≤ a₁ - 1) ∨ 7 ≤ d)
      omega
    · ext j
      fin_cases j <;> simp [coord]
  · change b₂ < a₂ at hi
    refine ⟨0, by change a₁ < b₁; omega, (a₁+1, a₂-1), ?_, ?_⟩
    · rw [degreeMonomials_iff]
      change (a₁ + 1) + (a₂ - 1) = d ∧
        ((d = 3 ∧ a₁ + 1 = 3) ∨ (4 ≤ d ∧ d ≤ 6 ∧ 2 ≤ a₁ + 1) ∨ 7 ≤ d)
      omega
    · ext j
      fin_cases j <;> simp [coord]

/-- The ideal generated by the degree-d monomials of the facet ideal. -/
noncomputable def degreeIdeal (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) : Ideal (Bivariate K) :=
  Ideal.span (xy K '' degreeMonomials K d)

/-- Exponents of the minimal monomial generators of a monomial ideal. -/
def minimalMonomialExponents (K : Type*) [CommRing K] [IsDomain K] (I : Ideal (Bivariate K)) : Set Point :=
  {p | xy K p ∈ I ∧ ∀ q, xy K q ∈ I → q ≤ p → q = p}

private theorem minimalMonomialExponents_degreeIdeal (K : Type*) [CommRing K] [IsDomain K] (d : ℕ) :
    minimalMonomialExponents K (degreeIdeal K d) = degreeMonomials K d := by
  ext p
  constructor
  · rintro ⟨hp, hmin⟩
    obtain ⟨q, hq, hqp⟩ := (xy_mem_span_iff K _ p).mp hp
    have hq' : xy K q ∈ degreeIdeal K d := Ideal.subset_span ⟨q, hq, rfl⟩
    exact hmin q hq' hqp ▸ hq
  · intro hp
    refine ⟨Ideal.subset_span ⟨p, hp, rfl⟩, ?_⟩
    intro q hq hqp
    obtain ⟨r, hr, hrq⟩ := (xy_mem_span_iff K _ q).mp hq
    have hrp : r = p := by
      have hle := hrq.trans hqp
      have hpd : p.1 + p.2 = d := (xy_isHomogeneous_iff K p d).mp hp.1
      have hrd : r.1 + r.2 = d := (xy_isHomogeneous_iff K r d).mp hr.1
      exact Prod.ext (by have := hle.1; have := hle.2; omega)
        (by have := hle.1; have := hle.2; omega)
    exact le_antisymm hqp (hrp ▸ hrq)

private theorem componentwise_polymatroidal (K : Type*) [CommRing K] [IsDomain K] :
    ∀ d, HasExchange (minimalMonomialExponents K (degreeIdeal K d)) := by
  intro d
  rw [minimalMonomialExponents_degreeIdeal]
  exact componentwise_exchange K d

/-- Ficarra's componentwise condition in two variables, with the actual facet
ideal and the minimal monomial generators of each component ideal. -/
def IsComponentwiseDiscretePolymatroid (K : Type*) [CommRing K] [IsDomain K] (M : Set Point) : Prop :=
  M.Finite ∧ (∀ p ∈ M, ∀ q ≤ p, q ∈ M) ∧ (1, 0) ∈ M ∧ (0, 1) ∈ M ∧
    ∀ d, HasExchange (minimalMonomialExponents K
      (Ideal.span (xy K '' {p | (xy K p).IsHomogeneous d ∧
        xy K p ∈ Ideal.span (xy K '' maximalFaces M)})))

private theorem faces_componentwiseDiscretePolymatroid (K : Type*) [CommRing K] [IsDomain K] :
    IsComponentwiseDiscretePolymatroid K faces := by
  refine ⟨faces_finite, fun _ hp _ hq => faces_downward hp hq, faces_units.1, faces_units.2, ?_⟩
  intro d
  rw [← facetIdeal_eq_span_maximalFaces]
  exact componentwise_polymatroidal K d

abbrev Ambient (K : Type*) [CommRing K] := Polynomial (Bivariate K)

/-- The literal monomial x^a y^b t^k in K[x,y][t]. -/
noncomputable def xyt (K : Type*) [CommRing K] (p : Point) (k : ℕ) : Ambient K :=
  Polynomial.monomial k (xy K p)

noncomputable def faceAlgebra (K : Type*) [CommRing K] [IsDomain K] : Subalgebra K (Ambient K) :=
  Algebra.adjoin K ((fun p => xyt K p 1) '' faces)

noncomputable def baseAlgebra (K : Type*) [CommRing K] [IsDomain K] : Subalgebra K (Ambient K) :=
  Algebra.adjoin K ((fun p => xyt K p 1) '' maximalFaces faces)

/-- The literal Mathlib Rees algebra, with the scalars restricted to K. -/
noncomputable def reesKAlgebra (K : Type*) [CommRing K] [IsDomain K] : Subalgebra K (Ambient K) :=
  (reesAlgebra (facetIdeal K)).restrictScalars K

private theorem xy_eq_X_pow (K : Type*) [CommRing K] [IsDomain K] (p : Point) :
    xy K p = X (0 : Fin 2) ^ p.1 * X (1 : Fin 2) ^ p.2 := by
  unfold xy pointExponent
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private theorem xyt_eq_C_mul_X_pow (K : Type*) [CommRing K] [IsDomain K] (p : Point) (k : ℕ) :
    xyt K p k = Polynomial.C (X (0 : Fin 2) ^ p.1 * X (1 : Fin 2) ^ p.2) *
      Polynomial.X ^ k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, ← xy_eq_X_pow]
  rfl

private theorem xyt_mul (K : Type*) [CommRing K] [IsDomain K] (p q : Point) (k l : ℕ) :
    xyt K p k * xyt K q l = xyt K (p.1 + q.1, p.2 + q.2) (k + l) := by
  unfold xyt xy
  rw [Polynomial.monomial_mul_monomial, monomial_mul_monomial, one_mul]
  have he : pointExponent p + pointExponent q = pointExponent (p.1 + q.1, p.2 + q.2) := by
    ext i
    fin_cases i <;> simp [coord]
  rw [he]

private theorem xyt_ne_zero (K : Type*) [CommRing K] [IsDomain K] (p : Point) (k : ℕ) : xyt K p k ≠ 0 := by
  rw [xyt_eq_C_mul_X_pow]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)))) (pow_ne_zero _ Polynomial.X_ne_zero)

private noncomputable def exponent (p : Point) (k : ℕ) : Option (Fin 2) →₀ ℕ :=
  Finsupp.single none k + Finsupp.single (some 0) p.1 + Finsupp.single (some 1) p.2

@[simp] private theorem exponent_none (p : Point) (k : ℕ) : exponent p k none = k := by
  simp [exponent]

@[simp] private theorem exponent_some (p : Point) (k : ℕ) :
    (exponent p k).some = pointExponent p := by
  ext i
  simp [exponent, pointExponent, Finsupp.single_apply]

private theorem exponent_injective (k : ℕ) :
    Function.Injective (fun p : Point => exponent p k) := by
  intro p q h
  change exponent p k = exponent q k at h
  apply le_antisymm
  · apply pointExponent_le_iff.mp
    rw [← exponent_some p k, ← exponent_some q k, h]
  · apply pointExponent_le_iff.mp
    rw [← exponent_some p k, ← exponent_some q k, h]

private def height : (Option (Fin 2) →₀ ℕ) →+ ℕ where
  toFun a := a none
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem optionEquiv_monomial (K : Type*) [CommRing K] [IsDomain K] (p : Point) (k : ℕ) :
    optionEquivLeft K (Fin 2) (monomial (exponent p k) 1) = xyt K p k := by
  simp [optionEquivLeft_monomial, xyt, xy]

/-- Height-one support in the literal polynomial algebra remembers exactly the
points used to generate that algebra. -/
private theorem xyt_one_mem_adjoin_iff (K : Type*) [CommRing K] [IsDomain K] (M : Set Point) (p : Point) :
    xyt K p 1 ∈ Algebra.adjoin K ((fun q => xyt K q 1) '' M) ↔ p ∈ M := by
  let e := optionEquivLeft K (Fin 2)
  let E : Set (Option (Fin 2) →₀ ℕ) := (fun q => exponent q 1) '' M
  let T := (fun a => monomial a (1 : K)) '' E
  have himage : e.toAlgHom '' T = (fun q => xyt K q 1) '' M := by
    change e.toAlgHom '' ((fun a => monomial a (1 : K)) '' ((fun q => exponent q 1) '' M)) = _
    rw [Set.image_image, Set.image_image]
    apply congrArg (fun f : Point → Ambient K => f '' M)
    funext q
    exact optionEquiv_monomial K q 1
  rw [← himage, ← AlgHom.map_adjoin, ← optionEquiv_monomial]
  have hm : e (monomial (exponent p 1) 1) ∈ (Algebra.adjoin K T).map e.toAlgHom ↔
      monomial (exponent p 1) (1 : K) ∈ Algebra.adjoin K T := by
    constructor
    · rintro ⟨q, hq, hqeq⟩
      have he := e.injective hqeq
      exact he ▸ hq
    · intro h
      exact ⟨_, h, rfl⟩
  rw [hm]
  change monomial (exponent p 1) (1 : K) ∈
    Algebra.adjoin K ((fun a => monomial a (1 : K)) '' E) ↔ _
  rw [adjoin_monomials_eq, monomial_mem_supportedAlgebra, degree_one_closure height E]
  · constructor
    · rintro ⟨q, hq, he⟩
      have := exponent_injective 1 he
      exact this ▸ hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  · rintro _ ⟨q, _, rfl⟩
    exact exponent_none q 1
  · exact exponent_none p 1

private theorem base_le_face (K : Type*) [CommRing K] [IsDomain K] : baseAlgebra K ≤ faceAlgebra K := by
  apply Algebra.adjoin_mono
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

private theorem full_and_base_hole (K : Type*) [CommRing K] [IsDomain K] :
    xyt K (2,3) 1 ∉ faceAlgebra K := by
  rw [faceAlgebra, xyt_one_mem_adjoin_iff]
  rintro ⟨⟨a,b⟩, h, hpa, hpb⟩
  simp only [facets, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h <;> simp_all

private theorem facet_xyt_mem_base (K : Type*) [CommRing K] [IsDomain K] {p : Point} (hp : p ∈ facets) :
    xyt K p 1 ∈ baseAlgebra K := by
  rw [baseAlgebra, maximalFaces_eq_facets]
  exact Algebra.subset_adjoin ⟨p, hp, rfl⟩

/-- The identities r v² = u² z and r² = u w for the hole in the full and base algebras. -/
private theorem face_base_identities (K : Type*) [CommRing K] [IsDomain K] :
    xyt K (2,3) 1 * (xyt K (2,2) 1)^2 = (xyt K (3,0) 1)^2 * xyt K (0,7) 1 ∧
    (xyt K (2,3) 1)^2 = xyt K (3,0) 1 * xyt K (1,6) 1 := by
  constructor <;> simp only [pow_two, xyt_mul]

theorem face_base_integral_holes (K : Type*) [CommRing K] [IsDomain K] :
    HasIntegralHole (faceAlgebra K) (xyt K (2,3) 1) ∧
    HasIntegralHole (baseAlgebra K) (xyt K (2,3) 1) := by
  have prove (A : Subalgebra K (Ambient K)) (hA : baseAlgebra K ≤ A)
      (hr : xyt K (2,3) 1 ∉ A) : HasIntegralHole A (xyt K (2,3) 1) := by
    have hu := hA (facet_xyt_mem_base K (p := (3,0)) (by simp [facets]))
    have hv := hA (facet_xyt_mem_base K (p := (2,2)) (by simp [facets]))
    have hw := hA (facet_xyt_mem_base K (p := (1,6)) (by simp [facets]))
    have hz := hA (facet_xyt_mem_base K (p := (0,7)) (by simp [facets]))
    refine ⟨hr, _, fraction_integral A (xyt K (2,3) 1)
      ⟨_, A.mul_mem (A.pow_mem hu 2) hz⟩ ⟨_, A.pow_mem hv 2⟩ ⟨_, A.mul_mem hu hw⟩
      2 (by decide) (pow_ne_zero 2 (xyt_ne_zero K (2,2) 1))
      (face_base_identities K).1 (face_base_identities K).2⟩
  exact ⟨prove _ (base_le_face K) (full_and_base_hole K),
    prove _ le_rfl (fun h => full_and_base_hole K (base_le_face K h))⟩

private theorem face_base_nonnormal (K : Type*) [CommRing K] [IsDomain K] :
    ¬ IsIntegrallyClosed (faceAlgebra K) ∧ ¬ IsIntegrallyClosed (baseAlgebra K) :=
  ⟨not_integrallyClosed_of_integralHole (face_base_integral_holes K).1,
    not_integrallyClosed_of_integralHole (face_base_integral_holes K).2⟩

/-- Ficarra's two presentations of the Rees ring agree as K-subalgebras of S[t]. -/
private theorem reesKAlgebra_eq_adjoin (K : Type*) [CommRing K] [IsDomain K] :
    reesKAlgebra K =
      Algebra.adjoin K (Set.range (fun i : Fin 2 => Polynomial.C (X i : Bivariate K)) ∪
        ((fun p => xyt K p 1) '' maximalFaces faces)) := by
  rw [reesKAlgebra, ← adjoin_monomial_eq_reesAlgebra, facetIdeal_eq_span_maximalFaces]
  change (Algebra.adjoin (Bivariate K)
    (Submodule.map (Polynomial.monomial 1 : Bivariate K →ₗ[Bivariate K] Ambient K)
      (Submodule.span (Bivariate K) (xy K '' maximalFaces faces)) : Set (Ambient K))
    ).restrictScalars K = _
  rw [Submodule.map_span, Algebra.adjoin_span,
    Algebra.adjoin_eq_adjoin_union K (Set.range (X : Fin 2 → Bivariate K)) _
      MvPolynomial.adjoin_range_X]
  congr 1
  rw [← Set.range_comp', Set.image_image]
  rfl

private theorem xyt_mem_rees_iff (K : Type*) [CommRing K] [IsDomain K] (p : Point) (k : ℕ) :
    xyt K p k ∈ reesKAlgebra K ↔ xy K p ∈ facetIdeal K ^ k :=
  reesAlgebra.monomial_mem

private theorem facet_xyt_mem_rees (K : Type*) [CommRing K] [IsDomain K] {p : Point} (hp : p ∈ facets) :
    xyt K p 1 ∈ reesKAlgebra K := by
  rw [reesKAlgebra_eq_adjoin, maximalFaces_eq_facets]
  exact Algebra.subset_adjoin (Or.inr ⟨p, hp, rfl⟩)

/-- The identities s x = y³ v and s² = y v z for the Rees algebra hole. -/
private theorem rees_identities (K : Type*) [CommRing K] [IsDomain K] :
    xyt K (1,5) 1 * xyt K (1,0) 0 = xyt K (0,3) 0 * xyt K (2,2) 1 ∧
    (xyt K (1,5) 1)^2 = xyt K (0,1) 0 * xyt K (2,2) 1 * xyt K (0,7) 1 := by
  constructor <;> simp only [pow_two, xyt_mul]

private theorem rees_hole (K : Type*) [CommRing K] [IsDomain K] : xyt K (1,5) 1 ∉ reesKAlgebra K := by
  rw [xyt_mem_rees_iff, pow_one, xy_mem_facetIdeal]
  rintro ⟨⟨a,b⟩, h, hpa, hpb⟩
  simp only [facets, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h <;> simp_all

theorem rees_integral_hole (K : Type*) [CommRing K] [IsDomain K] :
    HasIntegralHole (reesKAlgebra K) (xyt K (1,5) 1) := by
  let A := reesKAlgebra K
  have h0 (p : Point) : xyt K p 0 ∈ A := by
    rw [xyt_mem_rees_iff, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hv := facet_xyt_mem_rees K (p := (2,2)) (by simp [facets])
  have hz := facet_xyt_mem_rees K (p := (0,7)) (by simp [facets])
  refine ⟨rees_hole K, _, fraction_integral A (xyt K (1,5) 1)
    ⟨_, A.mul_mem (h0 (0,3)) hv⟩ ⟨_, h0 (1,0)⟩ ⟨_, A.mul_mem (A.mul_mem (h0 (0,1)) hv) hz⟩
    2 (by decide) (xyt_ne_zero K (1,0) 0) (rees_identities K).1 (rees_identities K).2⟩

private theorem rees_nonnormal (K : Type*) [CommRing K] [IsDomain K] : ¬ IsIntegrallyClosed (reesKAlgebra K) :=
  not_integrallyClosed_of_integralHole (rees_integral_hole K)

private theorem question43 (K : Type*) [CommRing K] [IsDomain K] :
    (¬ IsIntegrallyClosed (faceAlgebra K)) ∧ (¬ IsIntegrallyClosed (baseAlgebra K)) ∧
      ¬ IsIntegrallyClosed (reesKAlgebra K) :=
  ⟨(face_base_nonnormal K).1, (face_base_nonnormal K).2, rees_nonnormal K⟩

/-- One fixed componentwise discrete polymatroid refutes all three normality
clauses of Ficarra's Question 4.3 over every commutative integral domain. -/
theorem question43_counterexample (K : Type*) [CommRing K] [IsDomain K] :
    IsComponentwiseDiscretePolymatroid K faces ∧ maximalFaces faces = facets ∧
      (¬ IsIntegrallyClosed (faceAlgebra K)) ∧ (¬ IsIntegrallyClosed (baseAlgebra K)) ∧
      ¬ IsIntegrallyClosed (reesKAlgebra K) :=
  ⟨faces_componentwiseDiscretePolymatroid K, maximalFaces_eq_facets, question43 K⟩

end D5.S3.Combinatorics.SetFamily.FicarraNormality
