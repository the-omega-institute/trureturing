/- GID: D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-injectivity at minimal primes for recursive degree-initial decompositions. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition.AffinePrimeDimension
public import D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition.InitialBranches
public import D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition.DegreeReesTransfer

/-! Self-injectivity at minimal primes for recursive degree-initial decompositions. -/

public section

namespace CummingsDaSilva

open InitialBranches Polynomial D5.S3.Algebra.CommutativeAlgebra PolynomialDegreeInitialSocle

set_option autoImplicit false
set_option warningAsError true

/-- The polynomial and truncated branches supply self-injectivity of the
initial quotient at its minimal primes. -/
private theorem injective_original_of_initial_branches {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A[X]) (C₀ N : Ideal A)
    {d : ℕ} (hd : 0 < d) (r : ℕ)
    (hini : degreeInitialIdeal I =
      (C₀.map C) ⊓ (N.map C ⊔ Ideal.span ({X ^ d} : Set A[X])))
    (hr : ∀ b ∈ minimalPrimes (A[X] ⧸ I), ringKrullDim ((A[X] ⧸ I) ⧸ b) = r)
    (hC : InjectiveAtMinimalPrimes (A ⧸ C₀))
    (hN : InjectiveAtMinimalPrimes (A ⧸ N)) :
    InjectiveAtMinimalPrimes (A[X] ⧸ I) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have h₀ : InjectiveAtMinimalPrimes (A[X] ⧸ degreeInitialIdeal I) :=
    injective_atMinimalPrimes_of_equiv (Ideal.quotEquivOfEq hini)
      (initial_quotient_injective C₀ N hd hC hN)
  exact ReesTransfer.injective_at_minimalPrime (k := k) I r hr h₀


end CummingsDaSilva

namespace CummingsDaSilva

open D5.S3.Algebra.CommutativeAlgebra Polynomial PolynomialDegreeInitialSocle
open InitialBranches

set_option autoImplicit false
set_option warningAsError true

/-- On the actual polynomial presentation, common associated-prime height
supplies the common finite dimension required by the degree Rees transfer. -/
private theorem injective_original_of_unmixed_initial_branches {k : Type*} [Field k]
    {ι : Type*} [Finite ι] (I : Ideal (MvPolynomial ι k)[X])
    (C₀ N : Ideal (MvPolynomial ι k)) {d : ℕ} (hd : 0 < d) (h : ℕ∞)
    (hunmixed : ∀ P : Ideal (MvPolynomial ι k)[X],
      IsAssociatedPrime P ((MvPolynomial ι k)[X] ⧸ I) → P.height = h)
    (hini : degreeInitialIdeal I =
      (C₀.map C) ⊓ (N.map C ⊔ Ideal.span ({X ^ d} : Set (MvPolynomial ι k)[X])))
    (hC : InjectiveAtMinimalPrimes (MvPolynomial ι k ⧸ C₀))
    (hN : InjectiveAtMinimalPrimes (MvPolynomial ι k ⧸ N)) :
    InjectiveAtMinimalPrimes ((MvPolynomial ι k)[X] ⧸ I) := by
  obtain ⟨r, hr⟩ :=
    common_component_dimension_of_associated_height k (MvPolynomial ι k)[X] I h hunmixed
  exact injective_original_of_initial_branches (k := k) I C₀ N hd r hini hr hC hN


end CummingsDaSilva

namespace CummingsDaSilva

open D5.S3.Algebra.CommutativeAlgebra PolynomialDegreeInitialSocle
open InitialBranches Polynomial

set_option autoImplicit false
set_option warningAsError true

universe u v

abbrev Remaining {ι : Type v} (y : ι) := {x : ι // x ≠ y}

@[expose] noncomputable def split (k : Type u) [Field k] {ι : Type v} (y : ι) :
    MvPolynomial ι k ≃+* (MvPolynomial (Remaining y) k)[X] := by
  classical
  exact ((MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe y).symm).trans
    (MvPolynomial.optionEquivLeft k (Remaining y))).toRingEquiv

@[simp] theorem split_X_self {k : Type u} [Field k] {ι : Type v} (y : ι) :
    split k y (MvPolynomial.X y) = Polynomial.X := by
  classical
  simp [split, MvPolynomial.optionEquivLeft_X_none]

@[simp] theorem split_X_other {k : Type u} [Field k] {ι : Type v} {y : ι}
    (x : Remaining y) :
    split k y (MvPolynomial.X x.val) = Polynomial.C (MvPolynomial.X x) := by
  classical
  simp [split, Equiv.optionSubtypeNe_symm_of_ne x.property,
    MvPolynomial.optionEquivLeft_X_some]

@[expose] def Unmixed {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ P Q : Ideal R, IsAssociatedPrime P (R ⧸ I) →
    IsAssociatedPrime Q (R ⧸ I) → P.height = Q.height

theorem associated_quotient_iff {R : Type*} [CommRing R] [IsNoetherianRing R] {I P : Ideal R} :
    IsAssociatedPrime P (R ⧸ I) ↔
      P.IsPrime ∧ ∃ x : R, ∀ a : R, a ∈ P ↔ a * x ∈ I := by
  have hx (a x : R) :
      a ∈ (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I x} ↔ a * x ∈ I := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I x = 0 ↔ _
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  rw [isAssociatedPrime_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, fun a => hz ▸ hx a x⟩
  · rintro ⟨x, h⟩
    exact ⟨Ideal.Quotient.mk I x, Ideal.ext fun a => (h a).trans (hx a x).symm⟩

theorem unmixed_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (e : R ≃+* S) {I : Ideal R} (hI : Unmixed I) :
    Unmixed (I.map e.toRingHom) := by
  have transfer (P : Ideal S) (hP : IsAssociatedPrime P (S ⧸ I.map e.toRingHom)) :
      IsAssociatedPrime (P.comap e.toRingHom) (R ⧸ I) := by
    obtain ⟨hp, z, hz⟩ := associated_quotient_iff.mp hP
    obtain ⟨x, rfl⟩ := e.surjective z
    refine associated_quotient_iff.mpr ⟨hp.comap _, x, fun a => ?_⟩
    change e a ∈ P ↔ a * x ∈ I
    rw [hz, ← map_mul]
    change e (a * x) ∈ I.map (e : R →+* S) ↔ a * x ∈ I
    exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective (I := I)
      (y := e (a * x))).trans
      ⟨fun ⟨a', ha', he⟩ => (e.injective he) ▸ ha', fun ha => ⟨_, ha, rfl⟩⟩
  intro P Q hP hQ
  rw [← e.height_comap P, ← e.height_comap Q]
  exact hI _ _ (transfer P hP) (transfer Q hQ)

private theorem injective_quotient_top {R : Type*} [CommRing R] :
    InjectiveAtMinimalPrimes (R ⧸ (⊤ : Ideal R)) := by
  intro P hP
  exact (hP.isPrime.ne_top (Subsingleton.elim P ⊤)).elim

private theorem injective_quotient_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] :
    InjectiveAtMinimalPrimes (R ⧸ (⊥ : Ideal R)) := by
  apply injective_atMinimalPrimes_of_equiv (RingEquiv.quotientBot R)
  intro P hP
  let : P.IsPrime := hP.isPrime
  let L := Localization.AtPrime P
  let : IsArtinianRing L := artinian_at_minimal P hP
  have hfield : IsField L := IsArtinianRing.isField_of_isDomain L
  apply ArtinianLocalSocle.injective_iff_socle_generated.mpr
  intro x hx _ z _
  obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx
  exact ⟨z * y, by rw [mul_assoc, mul_comm y x, hy, mul_one]⟩

/-- An absent exponent means that no power of that variable is imposed. -/
@[expose] noncomputable def powerIdealFamily {k : Type u} [Field k] {ι : Type v}
    (exponents : ι → Option ℕ) :
    Ideal (MvPolynomial ι k) :=
  Ideal.span {f | ∃ i n, exponents i = some n ∧ MvPolynomial.X i ^ n = f}

private theorem powerIdealFamily_split {k : Type u} [Field k] {ι : Type v}
    (exponents : ι → Option ℕ) (y : ι) :
    (powerIdealFamily (k := k) exponents).map (split k y).toRingHom =
      (powerIdealFamily (k := k) (fun x : Remaining y => exponents x.val)).map Polynomial.C ⊔
        (match exponents y with
          | none => ⊥
          | some d => Ideal.span ({Polynomial.X ^ d} :
              Set (MvPolynomial (Remaining y) k)[X])) := by
  classical
  rw [powerIdealFamily, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, n, hi, rfl⟩, rfl⟩
    change split k y (MvPolynomial.X i ^ n) ∈ _
    rw [map_pow]
    by_cases h : i = y
    · subst i
      rw [split_X_self, hi]
      exact (le_sup_right : Ideal.span {Polynomial.X ^ n} ≤ _)
        (Ideal.subset_span (Set.mem_singleton _))
    · let x : Remaining y := ⟨i, h⟩
      rw [show i = x.val from rfl, split_X_other, ← map_pow]
      refine (le_sup_left : (powerIdealFamily (k := k) (fun x : Remaining y =>
          exponents x.val)).map Polynomial.C ≤ _) ?_
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x, n, hi, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [powerIdealFamily, Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨x, n, hx, rfl⟩, rfl⟩
      apply Ideal.subset_span
      refine ⟨MvPolynomial.X x.val ^ n, ⟨x.val, n, hx, rfl⟩, ?_⟩
      change split k y (MvPolynomial.X x.val ^ n) = _
      rw [map_pow, split_X_other, map_pow]
    · cases hy : exponents y with
      | none => exact bot_le
      | some n =>
        apply Ideal.span_le.mpr
        rintro _ (rfl : _ = _)
        apply Ideal.subset_span
        refine ⟨MvPolynomial.X y ^ n, ⟨y, n, hy, rfl⟩, ?_⟩
        change split k y (MvPolynomial.X y ^ n) = _
        rw [map_pow, split_X_self]

set_option maxHeartbeats 800000 in
-- The variable-power induction repeatedly infers quotient and localization structures.
/-- The proof removes one variable at a time, using the polynomial branch when
it has no generator and the truncation branch for a positive power. -/
private theorem injective_powerIdealFamily {k : Type u} [Field k] {ι : Type v} [Finite ι]
    (exponents : ι → Option ℕ) :
    InjectiveAtMinimalPrimes (MvPolynomial ι k ⧸ powerIdealFamily exponents) := by
  classical
  suffices aux : ∀ (n : ℕ) (σ : Type v) [Fintype σ], Fintype.card σ = n →
      ∀ e : σ → Option ℕ,
        InjectiveAtMinimalPrimes (MvPolynomial σ k ⧸ powerIdealFamily e) by
    let := Fintype.ofFinite ι
    exact aux _ ι rfl exponents
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro σ _ hn e
    cases isEmpty_or_nonempty σ with
    | inl hs =>
      let := hs
      have he : powerIdealFamily (k := k) e = ⊥ := by
        apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
        rintro _ ⟨i, _, _, _⟩
        exact isEmptyElim i
      rw [he]
      exact injective_quotient_bot
    | inr hs =>
      let y : σ := Classical.choice hs
      let J : Ideal (MvPolynomial (Remaining y) k) :=
        powerIdealFamily (fun x : Remaining y => e x.val)
      have hCard : Fintype.card (Remaining y) < n :=
        hn ▸ Fintype.card_subtype_lt (x := y) (not_not_intro rfl)
      have hJ : InjectiveAtMinimalPrimes (MvPolynomial (Remaining y) k ⧸ J) :=
        ih _ hCard _ rfl _
      let K : Ideal (MvPolynomial (Remaining y) k)[X] :=
        J.map Polynomial.C ⊔ match e y with
          | none => ⊥
          | some d => Ideal.span {Polynomial.X ^ d}
      refine injective_atMinimalPrimes_of_equiv (B := (MvPolynomial (Remaining y) k)[X] ⧸ K)
        (Ideal.quotientEquiv _ K (split k y) (powerIdealFamily_split e y).symm) ?_
      cases hy : e y with
      | none =>
        change InjectiveAtMinimalPrimes
          ((MvPolynomial (Remaining y) k)[X] ⧸
            (J.map Polynomial.C ⊔ match e y with
              | none => ⊥
              | some d => Ideal.span {Polynomial.X ^ d}))
        rw [hy, sup_bot_eq]
        exact injective_atMinimalPrimes_of_equiv (polynomial_quotient_equiv J)
          (polynomial_injective hJ)
      | some d =>
        change InjectiveAtMinimalPrimes
          ((MvPolynomial (Remaining y) k)[X] ⧸
            (J.map Polynomial.C ⊔ match e y with
              | none => ⊥
              | some d => Ideal.span {Polynomial.X ^ d}))
        rw [hy]
        cases d with
        | zero =>
          change InjectiveAtMinimalPrimes
            ((MvPolynomial (Remaining y) k)[X] ⧸
              (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ (0 : ℕ)}))
          rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
          exact injective_quotient_top
        | succ d =>
          exact injective_atMinimalPrimes_of_equiv (truncation_quotient_equiv J (d + 1))
            (truncation_injective (Nat.zero_lt_succ d) hJ)

/-- The degree-initial presentation of the modified recursion. Unmixedness
belongs to the original ideal at each node. -/
inductive ModifiedRecursion (k : Type u) [Field k] :
    {ι : Type v} → Ideal (MvPolynomial ι k) → Prop
  | zero {ι : Type v} : ModifiedRecursion k (ι := ι) ⊥
  | unit {ι : Type v} : ModifiedRecursion k (ι := ι) ⊤
  | powers {ι : Type v} (exponents : ι → Option ℕ)
      (hunmixed : Unmixed (powerIdealFamily (k := k) exponents)) :
      ModifiedRecursion k (powerIdealFamily exponents)
  | split {ι : Type v} (I : Ideal (MvPolynomial ι k)) (y : ι)
      (H N : Ideal (MvPolynomial (Remaining y) k)) (d : ℕ) (hd : 0 < d)
      (hle : N ≤ H)
      (hunmixed : Unmixed I)
      (hini : degreeInitialIdeal (I.map (CummingsDaSilva.split k y).toRingHom) =
        H.map Polynomial.C ⊓ (N.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ d}))
      (hH : ModifiedRecursion k H) (hN : ModifiedRecursion k N) :
      ModifiedRecursion k I

theorem ModifiedRecursion.unmixed {k : Type u} [Field k] {ι : Type v} [Finite ι]
    {I : Ideal (MvPolynomial ι k)} (hI : ModifiedRecursion k I) :
    Unmixed I := by
  cases hI with
  | zero =>
    have eqBot (P : Ideal (MvPolynomial ι k))
        (hP : IsAssociatedPrime P (MvPolynomial ι k ⧸ (⊥ : Ideal (MvPolynomial ι k)))) :
        P = ⊥ := by
      obtain ⟨hp, z, hz⟩ := associated_quotient_iff.mp hP
      have hne : z ≠ 0 := by
        intro he
        have hm := (hz 1).mpr (by simp [he])
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hm isUnit_one)
      refine le_antisymm ?_ bot_le
      intro x hx
      exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp ((hz x).mp hx))).resolve_right hne)
    intro P Q hP hQ
    rw [eqBot P hP, eqBot Q hQ]
  | unit =>
    intro P _ hP _
    obtain ⟨hp, z, hz⟩ := associated_quotient_iff.mp hP
    exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem P ((hz 1).mpr (by simp)) isUnit_one)).elim
  | powers _ hunmixed => exact hunmixed
  | split _ _ _ _ _ _ _ hunmixed _ _ _ => exact hunmixed

theorem ModifiedRecursion.injective_atMinimalPrimes {k : Type u} [Field k]
    {ι : Type v} [Finite ι] {I : Ideal (MvPolynomial ι k)} (hI : ModifiedRecursion k I) :
    InjectiveAtMinimalPrimes (MvPolynomial ι k ⧸ I) := by
  revert ‹Finite ι›
  induction hI with
  | zero =>
    intro
    exact injective_quotient_bot
  | unit =>
    intro
    exact injective_quotient_top
  | powers e _ =>
    intro
    exact injective_powerIdealFamily e
  | split I y H N d hd _ hI hini _ _ ihH ihN =>
    intro
    let e := CummingsDaSilva.split k y
    let J := I.map e.toRingHom
    have hJ : Unmixed J := unmixed_map_equiv e hI
    classical
    have hheight : ∃ ht : ℕ∞, ∀ P : Ideal (MvPolynomial (Remaining y) k)[X],
        IsAssociatedPrime P ((MvPolynomial (Remaining y) k)[X] ⧸ J) → P.height = ht := by
      by_cases h : ∃ P : Ideal (MvPolynomial (Remaining y) k)[X],
          IsAssociatedPrime P ((MvPolynomial (Remaining y) k)[X] ⧸ J)
      · obtain ⟨P, hP⟩ := h
        exact ⟨P.height, fun Q hQ => hJ Q P hQ hP⟩
      · exact ⟨0, fun P hP => (h ⟨P, hP⟩).elim⟩
    obtain ⟨ht, hht⟩ := hheight
    exact injective_atMinimalPrimes_of_equiv (Ideal.quotientEquiv I J e rfl)
      (injective_original_of_unmixed_initial_branches J H N hd ht hht hini ihH ihN)

theorem coefficient_eq_of_modifiedRecursion {k : Type u} [Field k]
    {ι : Type v} [Finite ι] (I : Ideal (MvPolynomial ι k)) (y : ι)
    (H N : Ideal (MvPolynomial (Remaining y) k)) {d : ℕ} (hd : 0 < d)
    (hI : Unmixed I) (hle : N ≤ H) (hrad : H.radical = N.radical)
    (hini : degreeInitialIdeal (I.map (split k y).toRingHom) =
      H.map Polynomial.C ⊓ (N.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ d}))
    (hN : ModifiedRecursion k N) :
    H = N := by
  apply coefficientIdeal_eq_of_simple_socle_at_minimalPrimes hd hle
    (hrad ▸ Ideal.le_radical (I := H)) hini (unmixed_map_equiv (split k y) hI) hN.unmixed
  intro P _ hP
  let : IsArtinianRing (Localization.AtPrime P) := artinian_at_minimal P hP
  exact ArtinianLocalSocle.injective_iff_socle_generated.mp (hN.injective_atMinimalPrimes P hP)


end CummingsDaSilva
