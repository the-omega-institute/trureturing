/- GID: D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218
   generality: I
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal-radical coefficient ideals in the modified substitution recursion coincide. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition.Recursion
public import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalInjectiveDescent
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! Equal-radical coefficient ideals in the modified substitution recursion coincide. -/

public section

namespace CummingsDaSilva

open D5.S3.Algebra.CommutativeAlgebra PolynomialDegreeInitialSocle Polynomial

set_option autoImplicit false
set_option warningAsError true

universe u v

/-- Every set of pure variable powers generates the ideal of the least
selected exponent at each variable having a generator. -/
private theorem span_variablePowers_eq_family {k : Type u} [Field k] {ι : Type v}
    (S : Set (ι × ℕ)) :
    ∃ e : ι → Option ℕ, Ideal.span {f : MvPolynomial ι k |
      ∃ i n, (i, n) ∈ S ∧ MvPolynomial.X i ^ n = f} = powerIdealFamily e := by
  classical
  let e (i : ι) : Option ℕ :=
    if h : ∃ n : ℕ, (i, n) ∈ S then some (Nat.find h) else none
  refine ⟨e, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i, n, hn, rfl⟩
    let h : ∃ m : ℕ, (i, m) ∈ S := ⟨n, hn⟩
    have hmem : MvPolynomial.X i ^ Nat.find h ∈ powerIdealFamily (k := k) e :=
      Ideal.subset_span ⟨i, Nat.find h, dite_eq_left h, rfl⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h hn)
    rw [hj, pow_add]
    exact Ideal.mul_mem_right _ _ hmem
  · rintro _ ⟨i, n, hn, rfl⟩
    by_cases h : ∃ m : ℕ, (i, m) ∈ S
    · have he : Nat.find h = n := Option.some.inj ((dite_eq_left h).symm.trans hn)
      exact Ideal.subset_span ⟨i, n, he ▸ Nat.find_spec h, rfl⟩
    · have he : e i = none := dite_eq_right h
      rw [he] at hn
      cases hn

/-- Contraction of extended radicals along the coefficient embedding. -/
private theorem radical_map_C_eq_iff {A : Type*} [CommRing A] (H N : Ideal A) :
    (H.map (C : A →+* A[X])).radical = (N.map C).radical ↔ H.radical = N.radical := by
  constructor
  · intro h
    have hc := congrArg (Ideal.comap (C : A →+* A[X])) h
    simpa only [Ideal.comap_radical, InitialBranches.comap_map_C] using hc
  · intro h
    apply le_antisymm
    · rw [Ideal.radical_le_radical_iff, Ideal.map_le_iff_le_comap, Ideal.comap_radical,
        InitialBranches.comap_map_C, ← h]
      exact Ideal.le_radical
    · rw [Ideal.radical_le_radical_iff, Ideal.map_le_iff_le_comap, Ideal.comap_radical,
        InitialBranches.comap_map_C, h]
      exact Ideal.le_radical

/-- The coefficient ideals specified by the two subsets of the chosen basis
in Definition 2.7, written after separating the distinguished variable. -/
@[expose] noncomputable def leadingCoefficients {A : Type*} [CommRing A] (G : Set A[X]) : Ideal A :=
  Ideal.span (leadingCoeff '' G)

@[expose] noncomputable def constantLeadingCoefficients {A : Type*} [CommRing A]
    (G : Set A[X]) : Ideal A :=
  Ideal.span (leadingCoeff '' {g ∈ G | g.natDegree = 0})

private theorem constantLeadingCoefficients_le {A : Type*} [CommRing A] (G : Set A[X]) :
    constantLeadingCoefficients G ≤ leadingCoefficients G :=
  Ideal.span_mono (Set.image_mono (fun _ h => h.1))

/-- The inclusion of the remaining-variable polynomial ring. -/
@[expose] noncomputable def remainingRename (k : Type u) [Field k] {ι : Type v} (y : ι) :
    MvPolynomial (Remaining y) k →+* MvPolynomial ι k :=
  (MvPolynomial.rename (fun x : Remaining y => x.val)).toRingHom

private theorem split_comp_remainingRename {k : Type u} [Field k] {ι : Type v} (y : ι) :
    (split k y).toRingHom.comp (remainingRename k y) = Polynomial.C := by
  classical
  have h : ∀ p : MvPolynomial (Remaining y) k, split k y (remainingRename k y p) = C p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [remainingRename, split, MvPolynomial.optionEquivLeft_C]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      have hi : remainingRename k y (MvPolynomial.X i) = MvPolynomial.X i.val :=
        MvPolynomial.rename_X _ _
      simp only [map_mul, hi, hf, split_X_other]
  exact RingHom.ext h

/-- The highest-degree part as an ideal generator in the source ring. -/
@[expose] noncomputable def sourceInitialForm {k : Type u} [Field k] {ι : Type v} (y : ι)
    (f : MvPolynomial ι k) : MvPolynomial ι k := by
  classical
  exact MvPolynomial.X y ^ MvPolynomial.degreeOf y f *
    remainingRename k y (split k y f).leadingCoeff

private theorem split_sourceInitialForm {k : Type u} [Field k] {ι : Type v} (y : ι)
    (f : MvPolynomial ι k) :
    split k y (sourceInitialForm y f) =
      monomial (split k y f).natDegree (split k y f).leadingCoeff := by
  classical
  have hdeg : MvPolynomial.degreeOf y f = (split k y f).natDegree :=
    MvPolynomial.degreeOf_eq_natDegree y f
  have hC (a : MvPolynomial (Remaining y) k) :
      split k y (remainingRename k y a) = C a :=
    DFunLike.congr_fun (split_comp_remainingRename (k := k) y) a
  rw [sourceInitialForm, map_mul, map_pow, split_X_self, hC, hdeg,
    mul_comm, C_mul_X_pow_eq_monomial]

@[expose] noncomputable def sourceInitialIdeal {k : Type u} [Field k] {ι : Type v} (y : ι)
    (I : Ideal (MvPolynomial ι k)) : Ideal (MvPolynomial ι k) :=
  Ideal.span (sourceInitialForm y '' (I : Set (MvPolynomial ι k)))

private theorem map_sourceInitialIdeal {k : Type u} [Field k] {ι : Type v} (y : ι)
    (I : Ideal (MvPolynomial ι k)) :
    (sourceInitialIdeal y I).map (split k y).toRingHom =
      degreeInitialIdeal (I.map (split k y).toRingHom) := by
  rw [sourceInitialIdeal, Ideal.map_span, degreeInitialIdeal]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨split k y f, Ideal.mem_map_of_mem _ hf, (split_sourceInitialForm y f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨g, hg, he⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (split k y).surjective).mp hf
    cases he
    exact ⟨sourceInitialForm y g, ⟨g, hg, rfl⟩, split_sourceInitialForm y g⟩

/-- The decomposition data used by the source after splitting off one variable. -/
private structure SourceDecomposition {k : Type u} [Field k] {ι : Type v}
    (I : Ideal (MvPolynomial ι k)) (y : ι) where
  generators : Set (MvPolynomial (Remaining y) k)[X]
  exponent : ℕ
  positive : 0 < exponent
  initial : degreeInitialIdeal (I.map (split k y).toRingHom) =
    (leadingCoefficients generators).map C ⊓
      ((constantLeadingCoefficients generators).map C ⊔ Ideal.span {Polynomial.X ^ exponent})

/-- Definition 2.13 with condition (ii) removed, in the split presentation
of Definition 2.7 and with recursive children on the remaining variables. -/
private inductive SourceRecursion (k : Type u) [Field k] :
    {ι : Type v} → Ideal (MvPolynomial ι k) → Prop
  | zero {ι : Type v} : SourceRecursion k (ι := ι) ⊥
  | unit {ι : Type v} : SourceRecursion k (ι := ι) ⊤
  | powers {ι : Type v} (S : Set (ι × ℕ))
      (hunmixed : Unmixed (Ideal.span {f : MvPolynomial ι k |
        ∃ i n, (i, n) ∈ S ∧ MvPolynomial.X i ^ n = f})) :
      SourceRecursion k (Ideal.span {f : MvPolynomial ι k |
        ∃ i n, (i, n) ∈ S ∧ MvPolynomial.X i ^ n = f})
  | decompose {ι : Type v} (I : Ideal (MvPolynomial ι k)) (y : ι)
      (D : SourceDecomposition I y) (hunmixed : Unmixed I)
      (hH : SourceRecursion k (leadingCoefficients D.generators))
      (hN : SourceRecursion k (constantLeadingCoefficients D.generators)) :
      SourceRecursion k I

private theorem SourceRecursion.toModified {k : Type u} [Field k] {ι : Type v}
    {I : Ideal (MvPolynomial ι k)} (hI : SourceRecursion k I) :
    ModifiedRecursion k I := by
  induction hI with
  | zero => exact .zero
  | unit => exact .unit
  | powers S hm =>
    obtain ⟨e, he⟩ := span_variablePowers_eq_family (k := k) S
    rw [he] at hm ⊢
    exact .powers e hm
  | decompose I y D hm _ _ ihH ihN =>
    exact .split I y _ _ D.exponent D.positive
      (constantLeadingCoefficients_le D.generators) hm D.initial ihH ihN

private theorem SourceRecursion.injective_atMinimalPrimes {k : Type u} [Field k]
    {ι : Type v} [Finite ι] {I : Ideal (MvPolynomial ι k)} (hI : SourceRecursion k I) :
    InitialBranches.InjectiveAtMinimalPrimes (MvPolynomial ι k ⧸ I) :=
  hI.toModified.injective_atMinimalPrimes

/-- Source coefficient ideals in the original variable ring. The set `G`
is the chosen basis. The required decomposition equation is supplied separately. -/
@[expose] noncomputable def sourceCoefficientIdeal {k : Type u} [Field k] {ι : Type v}
    (y : ι) (G : Set (MvPolynomial ι k)) : Ideal (MvPolynomial ι k) :=
  (leadingCoefficients (split k y '' G)).map (remainingRename k y)

@[expose] noncomputable def sourceConstantIdeal {k : Type u} [Field k] {ι : Type v}
    (y : ι) (G : Set (MvPolynomial ι k)) : Ideal (MvPolynomial ι k) :=
  (constantLeadingCoefficients (split k y '' G)).map (remainingRename k y)

private noncomputable def sourceDecomposition_of_original_ring {k : Type u} [Field k]
    {ι : Type v} (I : Ideal (MvPolynomial ι k)) (y : ι)
    (G : Set (MvPolynomial ι k)) {d : ℕ} (hd : 0 < d)
    (hini : sourceInitialIdeal y I =
      sourceCoefficientIdeal y G ⊓
        (sourceConstantIdeal y G ⊔ Ideal.span {MvPolynomial.X y ^ d})) :
    SourceDecomposition I y where
  generators := split k y '' G
  exponent := d
  positive := hd
  initial := by
    let e := split k y
    have map_inf (A B : Ideal (MvPolynomial ι k)) :
        (A ⊓ B).map e.toRingHom = A.map e.toRingHom ⊓ B.map e.toRingHom := by
      have h (C : Ideal (MvPolynomial ι k)) : C.map e.toRingHom = C.comap e.symm :=
        Ideal.map_comap_of_equiv e
      rw [h, h, h, Ideal.comap_inf]
    have h := congrArg (Ideal.map e.toRingHom) hini
    change (sourceInitialIdeal y I).map e.toRingHom = _ at h
    rw [map_sourceInitialIdeal, map_inf, Ideal.map_sup, sourceCoefficientIdeal,
      sourceConstantIdeal, Ideal.map_map, Ideal.map_map, split_comp_remainingRename,
      Ideal.map_span, Set.image_singleton] at h
    have hX : e.toRingHom (MvPolynomial.X y) = X := split_X_self y
    simpa only [map_pow, hX] using h

private theorem question_2_18_of_recursive_contractions {k : Type u} [Field k]
    {ι : Type v} [Finite ι] (I : Ideal (MvPolynomial ι k)) (y : ι)
    (G : Set (MvPolynomial ι k)) {d : ℕ} (hd : 0 < d) (hI : Unmixed I)
    (hini : sourceInitialIdeal y I =
      sourceCoefficientIdeal y G ⊓
        (sourceConstantIdeal y G ⊔ Ideal.span {MvPolynomial.X y ^ d}))
    (hrad : (sourceCoefficientIdeal y G).radical = (sourceConstantIdeal y G).radical)
    (hN : SourceRecursion k (constantLeadingCoefficients (split k y '' G))) :
    sourceCoefficientIdeal y G = sourceConstantIdeal y G := by
  have he (J : Ideal (MvPolynomial (Remaining y) k)) :
      (J.map (remainingRename k y)).map (split k y).toRingHom = J.map C := by
    rw [Ideal.map_map, split_comp_remainingRename]
  have hsplit : ((leadingCoefficients (split k y '' G)).map C).radical =
      ((constantLeadingCoefficients (split k y '' G)).map C).radical := by
    rw [← he, ← he]
    let e := split k y
    have hm (J : Ideal (MvPolynomial ι k)) :
        (J.map e.toRingHom).radical = J.radical.comap e.symm := by
      have hc : J.map e.toRingHom = J.comap e.symm := Ideal.map_comap_of_equiv e
      rw [hc, Ideal.comap_radical]
    rw [hm, hm]
    exact congrArg (Ideal.comap e.symm.toRingHom) hrad
  exact congrArg (Ideal.map (remainingRename k y))
    (coefficient_eq_of_modifiedRecursion I y _ _ hd hI
      (constantLeadingCoefficients_le _) ((radical_map_C_eq_iff _ _).mp hsplit)
      (sourceDecomposition_of_original_ring I y G hd hini).initial hN.toModified)



end CummingsDaSilva

namespace CummingsDaSilva

open InitialBranches D5.S3.Algebra.CommutativeAlgebra PolynomialDegreeInitialSocle Polynomial

set_option autoImplicit false
set_option warningAsError true

attribute [local instance] Polynomial.algebra

section PolynomialDescent

variable {R : Type*} [CommRing R]

private theorem minimal_map_C {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    p.map C ∈ minimalPrimes R[X] := by
  refine ⟨⟨(Ideal.isPrime_map_C_iff_isPrime _).mpr hp.isPrime, bot_le⟩, ?_⟩
  intro q hq hqp
  have he : q.comap (C : R →+* R[X]) ≤ p := by
    simpa only [comap_map_C] using Ideal.comap_mono (f := (C : R →+* R[X])) hqp
  exact Ideal.map_le_iff_le_comap.mpr (hp.2 ⟨hq.1.comap _, bot_le⟩ he)

private theorem injective_of_polynomial_injective [IsNoetherianRing R]
    (h : InjectiveAtMinimalPrimes R[X]) : InjectiveAtMinimalPrimes R := by
  intro p hp
  let : p.IsPrime := hp.isPrime
  let B := Localization.AtPrime p
  let m := IsLocalRing.maximalIdeal B
  let M := m.map (C : B →+* B[X])
  let : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let L := Localization.AtPrime M
  let : (p.map C).IsPrime := (minimal_map_C hp).isPrime
  have hP := minimal_map_C hp
  obtain ⟨e⟩ := polynomial_coeff_localization p
  let : IsArtinianRing (Localization.AtPrime (p.map C)) := artinian_at_minimal _ hP
  let : IsArtinianRing L := e.isArtinianRing
  let : Module.Flat B[X] L := IsLocalization.flat L M.primeCompl
  let : Module.Flat B L := Module.Flat.trans B B[X] L
  have hcomp : (algebraMap B[X] L).comp (C : B →+* B[X]) = algebraMap B L :=
    IsScalarTower.algebraMap_eq B B[X] L |>.symm
  have hmax : m.map (algebraMap B L) = IsLocalRing.maximalIdeal L := by
    rw [← hcomp, ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal M L]
  let : IsLocalHom (algebraMap B L) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap B L)).out 3 1).mp hmax.le
  let : Module.FaithfullyFlat B L := by
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom (A := B) (B := L)
  exact ArtinianLocalInjectiveDescent.injective_of_faithfullyFlat hmax
    (transport_injective (A := Localization.AtPrime (p.map C)) (B := L) e (h _ hP))

private theorem height_map_polynomial_C [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] :
    (p.map (C : R →+* R[X])).height = p.height := by
  let B := Localization.AtPrime p
  let m := IsLocalRing.maximalIdeal B
  let M := m.map (C : B →+* B[X])
  let : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let : (p.map (C : R →+* R[X])).IsPrime :=
    (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing p.primeCompl B inferInstance
  obtain ⟨e⟩ := polynomial_coeff_localization p
  apply WithBot.coe_eq_coe.mp
  calc
    ((p.map (C : R →+* R[X])).height : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime (p.map C)) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height (p.map C) _).symm
    _ = ringKrullDim (Localization.AtPrime M) := ringKrullDim_eq_of_ringEquiv e
    _ = (M.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)
    _ = (m.height : WithBot ℕ∞) := by rw [Polynomial.height_map_C m]
    _ = ringKrullDim B := IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    _ = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p B

private theorem unmixed_of_polynomial_unmixed [IsNoetherianRing R] {I : Ideal R}
    (hI : Unmixed (I.map (C : R →+* R[X]))) : Unmixed I := by
  have assoc (p : Ideal R) (hp : IsAssociatedPrime p (R ⧸ I)) :
      IsAssociatedPrime (p.map (C : R →+* R[X])) (R[X] ⧸ I.map C) := by
    obtain ⟨hprime, a, ha⟩ := associated_quotient_iff.mp hp
    refine associated_quotient_iff.mpr
      ⟨(Ideal.isPrime_map_C_iff_isPrime _).mpr hprime, C a, fun f => ?_⟩
    simp only [Ideal.mem_map_C_iff, coeff_mul_C, ha]
  intro p q hp hq
  let : p.IsPrime := hp.isPrime
  let : q.IsPrime := hq.isPrime
  rw [← height_map_polynomial_C p, ← height_map_polynomial_C q]
  exact hI _ _ (assoc p hp) (assoc q hq)

end PolynomialDescent

/-- The wording of Question 2.18(b) with recursion on the ambient ideals.
The polynomial extension of each coefficient quotient descends at its minimal
primes, so this presentation needs no extra recursion on the contractions. -/
private theorem question_2_18_of_recursive_ambient_ideals {k ι : Type*} [Field k] [Finite ι]
    (I : Ideal (MvPolynomial ι k)) (y : ι) (G : Set (MvPolynomial ι k))
    {d : ℕ} (hd : 0 < d) (hI : Unmixed I)
    (hini : sourceInitialIdeal y I =
      sourceCoefficientIdeal y G ⊓
        (sourceConstantIdeal y G ⊔ Ideal.span {MvPolynomial.X y ^ d}))
    (hrad : (sourceCoefficientIdeal y G).radical = (sourceConstantIdeal y G).radical)
    (hN : SourceRecursion k (sourceConstantIdeal y G)) :
    sourceCoefficientIdeal y G = sourceConstantIdeal y G := by
  let e := split k y
  let H := leadingCoefficients (e '' G)
  let N := constantLeadingCoefficients (e '' G)
  have he (J : Ideal (MvPolynomial (Remaining y) k)) :
      (J.map (remainingRename k y)).map e.toRingHom = J.map C := by
    rw [Ideal.map_map, split_comp_remainingRename]
  have hmapN : (sourceConstantIdeal y G).map e.toRingHom = N.map C := he N
  have hNu : Unmixed N :=
    unmixed_of_polynomial_unmixed (hmapN ▸ unmixed_map_equiv e hN.toModified.unmixed)
  have hNp : InjectiveAtMinimalPrimes (MvPolynomial (Remaining y) k ⧸ N) := by
    apply injective_of_polynomial_injective
    apply injective_atMinimalPrimes_of_equiv (polynomial_quotient_equiv N).symm
    exact injective_atMinimalPrimes_of_equiv
      (Ideal.quotientEquiv (sourceConstantIdeal y G) (N.map C) e hmapN.symm).symm
      hN.injective_atMinimalPrimes
  have hr : H.radical = N.radical := by
    apply (radical_map_C_eq_iff H N).mp
    rw [← he, ← he]
    have hm (J : Ideal (MvPolynomial ι k)) :
        (J.map e.toRingHom).radical = J.radical.comap e.symm := by
      have hc : J.map e.toRingHom = J.comap e.symm := Ideal.map_comap_of_equiv e
      rw [hc, Ideal.comap_radical]
    rw [hm, hm]
    exact congrArg (Ideal.comap e.symm.toRingHom) hrad
  have hHN : H = N := by
    apply coefficientIdeal_eq_of_simple_socle_at_minimalPrimes hd
      (constantLeadingCoefficients_le _) (hr ▸ Ideal.le_radical (I := H))
      (sourceDecomposition_of_original_ring I y G hd hini).initial
      (unmixed_map_equiv e hI) hNu
    intro P _ hP
    let : IsArtinianRing (Localization.AtPrime P) := artinian_at_minimal P hP
    exact ArtinianLocalSocle.injective_iff_socle_generated.mp (hNp P hP)
  exact congrArg (Ideal.map (remainingRename k y)) hHN


end CummingsDaSilva

namespace CummingsDaSilva

open D5.S3.Algebra.CommutativeAlgebra PolynomialDegreeInitialSocle Polynomial

set_option autoImplicit false
set_option warningAsError true

universe u v w

/-- A Gröbner basis in the sense of Definition 2.7, together with the
compatibility of initial terms and initial forms from Section 2.1. -/
@[expose] def CompatibleGroebnerBasis {k : Type u} [Field k] {ι : Type v}
    (I : Ideal (MvPolynomial ι k)) (y : ι) (G : Set (MvPolynomial ι k)) : Prop :=
  G ⊆ (I : Set (MvPolynomial ι k)) ∧
    ∃ m : MonomialOrder.{v, w} ι,
      (∀ f : MvPolynomial ι k, m.leadingTerm (sourceInitialForm y f) = m.leadingTerm f) ∧
      Ideal.span (m.leadingTerm '' G) = Ideal.span (m.leadingTerm '' (I : Set _))

private theorem contract_remaining_extension {k : Type u} [Field k] {ι : Type v} (y : ι)
    (J : Ideal (MvPolynomial (Remaining y) k)) :
    (J.map (remainingRename k y)).comap (remainingRename k y) = J := by
  ext x
  let e := split k y
  let I := J.map (remainingRename k y)
  change remainingRename k y x ∈ I ↔ x ∈ J
  have h : e (remainingRename k y x) ∈ I.map (e : MvPolynomial ι k →+* _) ↔
      remainingRename k y x ∈ I := Ideal.apply_mem_of_equiv_iff (f := e)
  have he : I.map (e : MvPolynomial ι k →+* _) = J.map C := by
    change (J.map (remainingRename k y)).map e.toRingHom = J.map C
    rw [Ideal.map_map, split_comp_remainingRename]
  have hx : e (remainingRename k y x) = C x :=
    DFunLike.congr_fun (split_comp_remainingRename (k := k) y) x
  rw [← h, he, hx]
  exact SetLike.ext_iff.mp (InitialBranches.comap_map_C J) x

/-- Definition 2.13 with (ii) deleted, using its original-ring equation
and the two explicit contractions in (i). -/
inductive PaperRecursion (k : Type u) [Field k] :
    {ι : Type v} → Ideal (MvPolynomial ι k) → Prop
  | zero {ι : Type v} : PaperRecursion k (ι := ι) ⊥
  | unit {ι : Type v} : PaperRecursion k (ι := ι) ⊤
  | powers {ι : Type v} (S : Set (ι × ℕ))
      (hunmixed : Unmixed (Ideal.span {f : MvPolynomial ι k |
        ∃ i n, (i, n) ∈ S ∧ MvPolynomial.X i ^ n = f})) :
      PaperRecursion k (Ideal.span {f : MvPolynomial ι k |
        ∃ i n, (i, n) ∈ S ∧ MvPolynomial.X i ^ n = f})
  | decompose {ι : Type v} (I : Ideal (MvPolynomial ι k)) (y : ι)
      (G : Set (MvPolynomial ι k)) (d : ℕ) (hd : 0 < d)
      (hunmixed : Unmixed I) (hG : CompatibleGroebnerBasis.{u, v, w} I y G)
      (hini : sourceInitialIdeal y I =
        sourceCoefficientIdeal y G ⊓
          (sourceConstantIdeal y G ⊔ Ideal.span {MvPolynomial.X y ^ d}))
      (hH : PaperRecursion k ((sourceCoefficientIdeal y G).comap (remainingRename k y)))
      (hN : PaperRecursion k ((sourceConstantIdeal y G).comap (remainingRename k y))) :
      PaperRecursion k I

private theorem PaperRecursion.toSource {k : Type u} [Field k] {ι : Type v}
    {I : Ideal (MvPolynomial ι k)} (hI : PaperRecursion.{u, v, w} k I) :
    SourceRecursion k I := by
  induction hI with
  | zero => exact .zero
  | unit => exact .unit
  | powers S hu => exact .powers S hu
  | decompose I y G d hd hu _ hini _ _ ihH ihN =>
    change SourceRecursion k
      (((leadingCoefficients (split k y '' G)).map (remainingRename k y)).comap
        (remainingRename k y)) at ihH
    change SourceRecursion k
      (((constantLeadingCoefficients (split k y '' G)).map (remainingRename k y)).comap
        (remainingRename k y)) at ihN
    rw [contract_remaining_extension] at ihH ihN
    exact .decompose I y (sourceDecomposition_of_original_ring I y G hd hini) hu ihH ihN

/-- Question 2.18 holds when clause (b) is read in the original ring or
on contraction to the ring of the remaining variables. -/
theorem result {k : Type u} [Field k] {ι : Type v} [Finite ι]
    (I : Ideal (MvPolynomial ι k)) (y : ι) (G : Set (MvPolynomial ι k))
    {d : ℕ} (hd : 0 < d) (hI : Unmixed I) (_hG : CompatibleGroebnerBasis.{u, v, w} I y G)
    (hini : sourceInitialIdeal y I =
      sourceCoefficientIdeal y G ⊓
        (sourceConstantIdeal y G ⊔ Ideal.span {MvPolynomial.X y ^ d}))
    (hrad : (sourceCoefficientIdeal y G).radical = (sourceConstantIdeal y G).radical)
    (hrec :
      (PaperRecursion.{u, v, w} k (sourceCoefficientIdeal y G) ∧
        PaperRecursion.{u, v, w} k (sourceConstantIdeal y G)) ∨
      (PaperRecursion.{u, v, w} k ((sourceCoefficientIdeal y G).comap (remainingRename k y)) ∧
        PaperRecursion.{u, v, w} k ((sourceConstantIdeal y G).comap (remainingRename k y)))) :
    sourceCoefficientIdeal y G = sourceConstantIdeal y G := by
  rcases hrec with ⟨_, hN⟩ | ⟨_, hN⟩
  · exact question_2_18_of_recursive_ambient_ideals I y G hd hI hini hrad hN.toSource
  · have hn := hN.toSource
    unfold sourceConstantIdeal at hn
    rw [contract_remaining_extension] at hn
    exact question_2_18_of_recursive_contractions I y G hd hI hini hrad hn

end CummingsDaSilva
