/- GID: D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers
   generality: I
   mirror-B: D5/B/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.RingTheory.MvPolynomial.Ideal, mathlib/module/Mathlib.RingTheory.Regular.Flat, mathlib/module/Mathlib.RingTheory.KrullDimension.Regular, mathlib/module/Mathlib.Algebra.MvPolynomial.Monad]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.claim; result=D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.result; claim=D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.claim
   digest: Symbolic and ordinary squares agree but cubes differ in a local Veronese ring. -/

/-
result
  proof_shape: content
  escape_witness: The all-exponent symbolic-power contraction in the local Veronese ring
    gives equality at exponent two and membership of the degree-six witness at exponent three.
  admission_basis: open-problem-resolution
  Direct frozen dependencies: none
-/

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.MvPolynomial.Monad

/-! A radical ideal in a local cubic Veronese ring has equal squares and unequal cubes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Factorization.IdealPowers.NambiSelvarajaSymbolicPowers

noncomputable section

open MvPolynomial RingTheory.Sequence
open scoped BigOperators Pointwise
private abbrev P := MvPolynomial (Fin 2) ℚ
private abbrev Exponent := Fin 2 →₀ ℕ
private def exponents (i j : ℕ) : Exponent := Finsupp.single 0 i + Finsupp.single 1 j
@[simp] private theorem exponents_zero (i j : ℕ) : exponents i j 0 = i := by
  simp [exponents]

@[simp] private theorem exponents_one (i j : ℕ) : exponents i j 1 = j := by
  simp [exponents]
private theorem exponents_eta (d : Exponent) : exponents (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp
private theorem exponents_add (i j k l : ℕ) :
    exponents i j + exponents k l = exponents (i + k) (j + l) := by
  ext p
  fin_cases p <;> simp
private def weight : Exponent →+ ZMod 3 := Finsupp.weight (fun _ : Fin 2 => (1 : ZMod 3))
@[simp] private theorem weight_exponents (i j : ℕ) : weight (exponents i j) = (i : ZMod 3) + j := by
  simp [weight, exponents, Finsupp.weight_single]
private theorem weight_eq_zero (d : Exponent) : weight d = 0 ↔ (d 0 + d 1) % 3 = 0 := by
  conv_lhs => rw [← exponents_eta d, weight_exponents, ← Nat.cast_add]
  exact ZMod.natCast_eq_zero_iff _ _ |>.trans (Nat.dvd_iff_mod_eq_zero)
private def veronese : Subring P where
  carrier := {f | IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ZMod 3)) f 0}
  zero_mem' := isWeightedHomogeneous_zero ℚ _ _
  one_mem' := isWeightedHomogeneous_one ℚ _
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg
  mul_mem' hf hg := by simpa using hf.mul hg

private abbrev A := ↥veronese
private def includeA : A →+* P := veronese.subtype
private theorem weight_support (f : A) {d : Exponent} (hd : d ∈ f.1.support) : weight d = 0 :=
  f.2 (mem_support_iff.mp hd)
private def term (d : Exponent) (hd : weight d = 0) (c : ℚ) : A :=
  ⟨monomial d c, isWeightedHomogeneous_monomial _ _ _ hd⟩
@[simp] private theorem coe_term (d : Exponent) (hd : weight d = 0) (c : ℚ) :
    includeA (term d hd c) = monomial d c := rfl
private def mono (i j : ℕ) (h : (i + j) % 3 = 0) : A :=
  term (exponents i j) ((weight_eq_zero _).mpr (by simpa)) 1
@[simp] private theorem includeA_mono (i j : ℕ) (h : (i + j) % 3 = 0) :
    includeA (mono i j h) = monomial (exponents i j) 1 := rfl
private theorem mono_mul (i j k l : ℕ) (hij : (i + j) % 3 = 0) (hkl : (k + l) % 3 = 0)
    (h : ((i + k) + (j + l)) % 3 = 0) :
    mono i j hij * mono k l hkl = mono (i + k) (j + l) h := by
  apply veronese.subtype_injective
  change includeA _ = includeA _
  simp [map_mul, monomial_mul_monomial, exponents_add]

private theorem mono_pow (i j n : ℕ) (h : (i + j) % 3 = 0) (hn : ((n * i) + (n * j)) % 3 = 0) :
    mono i j h ^ n = mono (n * i) (n * j) hn := by
  induction n with
  | zero =>
    apply veronese.subtype_injective
    change includeA _ = includeA _
    simp [mono, term, includeA, exponents]
  | succ n ih =>
    have h' : (n * i + n * j) % 3 = 0 := by
      rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
    rw [pow_succ, ih h', mono_mul _ _ _ _ _ _ (by simpa [Nat.succ_mul] using hn)]
    simp only [Nat.succ_mul]
private theorem sum_terms (f : A) :
    ∑ d ∈ f.1.support.attach, term d.1 (weight_support f d.2) (f.1.coeff d.1) = f := by
  classical
  apply veronese.subtype_injective
  change includeA _ = includeA _
  rw [map_sum]
  exact (Finset.sum_attach f.1.support (fun d => monomial d (f.1.coeff d))).trans (as_sum _).symm

/-- Divisibility of exponents determines membership in every Veronese monomial ideal. -/
private theorem mem_span_terms_iff {S : Set A} (hS : ∀ g ∈ S, ∃ d : Exponent, includeA g = monomial d 1)
    (f : A) :
    f ∈ Ideal.span S ↔
      ∀ d ∈ f.1.support, ∃ g ∈ S, ∃ e : Exponent, includeA g = monomial e 1 ∧ e ≤ d := by
  classical
  constructor
  · intro hf d hd
    have hmap := Ideal.mem_map_of_mem includeA hf
    rw [Ideal.map_span] at hmap
    let T : Set Exponent := {e | ∃ g ∈ S, includeA g = monomial e 1}
    have hST : includeA '' S = (fun e => monomial e (1 : ℚ)) '' T := by
      ext p
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨e, he⟩ := hS g hg
        exact ⟨e, ⟨g, hg, he⟩, he.symm⟩
      · rintro ⟨e, ⟨g, hg, he⟩, rfl⟩
        exact ⟨g, hg, he⟩
    rw [hST, mem_ideal_span_monomial_image] at hmap
    obtain ⟨e, ⟨g, hg, he⟩, hed⟩ := hmap d hd
    exact ⟨g, hg, e, he, hed⟩
  · intro hf
    let summand (d : f.1.support) := term d.1 (weight_support f d.2) (f.1.coeff d.1)
    have sum_eq : ∑ d ∈ f.1.support.attach, summand d = f := sum_terms f
    rw [← sum_eq]
    apply Ideal.sum_mem _ _
    intro d _
    obtain ⟨g, hg, e, he, hed⟩ := hf d.1 d.2
    have hwe : weight e = 0 := by
      apply weight_support g
      change e ∈ (includeA g).support
      rw [he, mem_support_iff, coeff_monomial]
      simp
    have hadd : e + (d.1 - e) = d.1 := add_tsub_cancel_of_le hed
    have hdiff : weight (d.1-e) = 0 := by
      have h := congrArg weight hadd
      rwa [map_add, hwe, zero_add, weight_support f d.2] at h
    have hmul : g * term (d.1-e) hdiff (f.1.coeff d.1) = summand d := by
      apply veronese.subtype_injective
      change includeA _ = includeA _
      rw [map_mul, he, coe_term, monomial_mul_monomial, hadd, one_mul]
      rfl
    rw [← hmul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)

private def monP (i j : ℕ) : P := monomial (exponents i j) 1
private theorem monP_mul (i j k l : ℕ) : monP i j * monP k l = monP (i + k) (j + l) := by
  simp [monP, monomial_mul_monomial, exponents_add]
private theorem monP_pow (i j n : ℕ) : monP i j ^ n = monP (n * i) (n * j) := by
  induction n with
  | zero => simp [monP, exponents]
  | succ n ih => rw [pow_succ, ih, monP_mul, Nat.succ_mul, Nat.succ_mul]
private theorem exponents_le (i j : ℕ) (d : Exponent) :
    exponents i j ≤ d ↔ i ≤ d 0 ∧ j ≤ d 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨hi, hj⟩ p
    fin_cases p <;> simpa
private def rect (i j : ℕ) : Ideal A := (Ideal.span {monP i j}).comap includeA
private theorem mem_rect (f : A) (i j : ℕ) :
    f ∈ rect i j ↔ ∀ d ∈ f.1.support, i ≤ d 0 ∧ j ≤ d 1 := by
  change includeA f ∈ Ideal.span {monP i j} ↔ _
  have h := @mem_ideal_span_monomial_image (Fin 2) ℚ _ (includeA f) {exponents i j}
  rw [Set.image_singleton] at h
  simpa [monP, exponents_le, includeA] using h

private theorem mono_mem_rect (i j k l : ℕ) (h : (i + j) % 3 = 0) :
    mono i j h ∈ rect k l ↔ k ≤ i ∧ l ≤ j := by
  simp [mem_rect, mono, term, support_monomial]
private def firstMonomial : A := mono 2 1 (by decide)
private def secondMonomial : A := mono 1 2 (by decide)
private def I : Ideal A := Ideal.span {firstMonomial, secondMonomial}

private theorem mem_I (f : A) : f ∈ I ↔
    ∀ d ∈ f.1.support, (2 ≤ d 0 ∧ 1 ≤ d 1) ∨ (1 ≤ d 0 ∧ 2 ≤ d 1) := by
  rw [I, mem_span_terms_iff]
  · apply forall₂_congr
    intro d _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    have h₁ : ∀ e : Exponent, includeA firstMonomial = monomial e 1 ↔ e = exponents 2 1 := by
      intro e
      simp [firstMonomial, eq_comm]
    have h₂ : ∀ e : Exponent, includeA secondMonomial = monomial e 1 ↔ e = exponents 1 2 := by
      intro e
      simp [secondMonomial, eq_comm]
    simp [h₁, h₂, exponents_le]
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨exponents 2 1, rfl⟩
    · exact ⟨exponents 1 2, rfl⟩

private theorem I_eq_rect : I = rect 1 1 := by
  ext f
  rw [mem_I, mem_rect]
  refine forall₂_congr fun d hd => ?_
  have hw := (weight_eq_zero d).mp (weight_support f hd)
  omega

private theorem rect_eq_inf (i j : ℕ) : rect i j = rect i 0 ⊓ rect 0 j := by
  ext f
  simp only [Ideal.mem_inf, mem_rect, Nat.zero_le, and_true, true_and]
  exact ⟨fun h => ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩,
    fun ⟨h, k⟩ d hd => ⟨h d hd, k d hd⟩⟩
private theorem I_square_generators : I ^ 2 = Ideal.span
    ({mono 4 2 (by decide), mono 3 3 (by decide), mono 2 4 (by decide)} : Set A) := by
  rw [pow_two, I, Ideal.span_pair_mul_span_pair]
  simp [firstMonomial, secondMonomial, mono_mul, Set.insert_comm]

private theorem I_sq_eq_rect : I ^ 2 = rect 2 2 := by
  rw [I_square_generators]
  ext f
  rw [mem_span_terms_iff]
  · rw [mem_rect]
    apply forall₂_congr
    intro d hd
    have hw := (weight_eq_zero d).mp (weight_support f hd)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    have H (i j : ℕ) (hij : (i + j) % 3 = 0) :
        (∃ e : Exponent, includeA (mono i j hij) = monomial e 1 ∧ e ≤ d) ↔
          i ≤ d 0 ∧ j ≤ d 1 := by
      simp [exponents_le]
    rw [H, H, H]
    omega
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨exponents 4 2, rfl⟩
    · exact ⟨exponents 3 3, rfl⟩
    · exact ⟨exponents 2 4, rfl⟩

private theorem I_pow_le_rect (n : ℕ) : I ^ n ≤ rect n n := by
  have hmap : I.map includeA ≤ Ideal.span {monP 1 1} :=
    Ideal.map_le_iff_le_comap.mpr I_eq_rect.le
  have hpow := pow_le_pow_left' hmap n
  rw [Ideal.span_singleton_pow, monP_pow, Nat.mul_one] at hpow
  exact Ideal.le_comap_map.trans (Ideal.comap_mono ((Ideal.map_pow _ _ _).trans_le hpow))
private def witness : A := mono 3 3 (by decide)
private theorem witness_mem_rect : witness ∈ rect 3 3 := by simp [witness, mono_mem_rect]

def symbolicPower {B : Type*} [CommRing B] (J : Ideal B) (n : ℕ) : Ideal B :=
  ⨅ q : {q : Ideal B // q ∈ J.minimalPrimes},
    letI := Ideal.IsMinimalPrime.isPrime q.2
    let f := algebraMap B (Localization.AtPrime q.1)
    ((J ^ n).map f).comap f
private theorem mem_symbolicPower {B : Type*} [CommRing B] (J : Ideal B) (n : ℕ) (z : B) :
    z ∈ symbolicPower J n ↔
      ∀ q ∈ J.minimalPrimes, ∃ r ∉ q, r * z ∈ J ^ n := by
  rw [symbolicPower, Ideal.mem_iInf]
  simp only [Subtype.forall]
  apply forall₂_congr
  intro q hq
  let _ := hq.isPrime
  let g := algebraMap B (Localization.AtPrime q)
  change g z ∈ (J ^ n).map g ↔ _
  exact IsLocalization.algebraMap_mem_map_algebraMap_iff (S := Localization.AtPrime q) q.primeCompl _ _

private def pU : Ideal A := rect 1 0
private def pV : Ideal A := rect 0 1
private theorem monP_1_0 : monP 1 0 = (X 0 : P) := by simp [monP, exponents, X]
private theorem monP_0_1 : monP 0 1 = (X 1 : P) := by simp [monP, exponents, X]
private theorem pU_prime : pU.IsPrime := by
  have h : monP 1 0 = (X 0 : P) := monP_1_0
  unfold pU rect
  rw [h]
  let _ := Ideal.isPrime_span_singleton_of_prime (X_prime (R := ℚ) (i := (0 : Fin 2)))
  infer_instance
private theorem pV_prime : pV.IsPrime := by
  unfold pV rect
  rw [monP_0_1]
  let _ := Ideal.isPrime_span_singleton_of_prime (X_prime (R := ℚ) (i := (1 : Fin 2)))
  infer_instance
private theorem I_eq_inf : I = pU ⊓ pV := by rw [I_eq_rect, rect_eq_inf]; rfl

private theorem I_radical : I.IsRadical := by
  rw [I_eq_inf]
  exact pU_prime.isRadical.inf pV_prime.isRadical
private theorem pU_not_le_pV : ¬ pU ≤ pV := by
  intro h
  have hp : mono 3 0 (by decide) ∈ pU := by simp [pU, mono_mem_rect]
  simpa [pV, mono_mem_rect] using h hp
private theorem pV_not_le_pU : ¬ pV ≤ pU := by
  intro h
  have hp : mono 0 3 (by decide) ∈ pV := by simp [pV, mono_mem_rect]
  simpa [pU, mono_mem_rect] using h hp

private theorem minimalPrimes_inf_pair {B : Type*} [CommRing B] (p q : Ideal B)
    (hp : p.IsPrime) (hq : q.IsPrime) (hpq : ¬p ≤ q) (hqp : ¬q ≤ p) :
    (p ⊓ q).minimalPrimes = {p, q} := by
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hk
    rcases hk.isPrime.inf_le.mp hk.le with h | h
    · exact Or.inl (le_antisymm (hk.2 ⟨hp, inf_le_left⟩ h) h)
    · exact Or.inr (le_antisymm (hk.2 ⟨hq, inf_le_right⟩ h) h)
  · rintro (rfl | rfl)
    · refine ⟨⟨hp, inf_le_left⟩, ?_⟩
      intro a ha hap
      exact (ha.1.inf_le.mp ha.2).resolve_right (fun h => hqp (h.trans hap))
    · refine ⟨⟨hq, inf_le_right⟩, ?_⟩
      intro a ha haq
      exact (ha.1.inf_le.mp ha.2).resolve_left (fun h => hpq (h.trans haq))

private theorem I_minimalPrimes : I.minimalPrimes = {pU, pV} :=
  I_eq_inf ▸ minimalPrimes_inf_pair pU pV pU_prime pV_prime pU_not_le_pV pV_not_le_pU

private theorem mul_mono_mem_rect_iff (f : A) (i j k l : ℕ) (h : (i + j) % 3 = 0) :
    mono i j h * f ∈ rect k l ↔
      ∀ d ∈ f.1.support, k ≤ i + d 0 ∧ l ≤ j + d 1 := by
  rw [mem_rect]
  change (∀ d ∈ (includeA (mono i j h * f)).support, _) ↔ _
  rw [map_mul, includeA_mono]
  constructor
  · intro hh e he
    have hd : exponents i j + e ∈ (monomial (exponents i j) 1 * includeA f).support := by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp he
    simpa using hh _ hd
  · intro hh d hd
    rw [mem_support_iff, coeff_monomial_mul', one_mul] at hd
    split at hd
    next hle =>
      have ht := hh (d - exponents i j) (mem_support_iff.mpr hd)
      have hadd := add_tsub_cancel_of_le hle
      have h0 := congrArg (fun e : Exponent => e 0) hadd
      have h1 := congrArg (fun e : Exponent => e 1) hadd
      simp only [Finsupp.add_apply, exponents_zero, exponents_one] at h0 h1
      exact ⟨h0 ▸ ht.1, h1 ▸ ht.2⟩
    next => exact (hd rfl).elim

private theorem invariant_mul_cancel {r f : A} {d : P} {n : ℕ} (hd : Prime d)
    (hr : r ∉ (Ideal.span {d}).comap includeA)
    (hf : r * f ∈ (Ideal.span {d ^ n}).comap includeA) :
    f ∈ (Ideal.span {d ^ n}).comap includeA := by
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul] at hr hf ⊢
  exact hd.pow_dvd_of_dvd_mul_left n hr hf
private theorem singleton_mono_mem (f : A) (i j : ℕ) (h : (i + j) % 3 = 0) :
    f ∈ Ideal.span {mono i j h} ↔ f ∈ rect i j := by
  have hterms : ∀ g ∈ ({mono i j h} : Set A), ∃ d : Exponent, includeA g = monomial d 1 := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    exact ⟨exponents i j, by simp [hg]⟩
  rw [mem_span_terms_iff hterms, mem_rect]
  simp [exponents_le]

private theorem symbolicPower_I (n : ℕ) : symbolicPower I n = rect n n := by
  ext f
  rw [mem_symbolicPower, I_minimalPrimes, rect_eq_inf, Ideal.mem_inf]
  constructor
  · intro h
    obtain ⟨r, hr, hf⟩ := h pU (by simp)
    obtain ⟨s, hs, hg⟩ := h pV (by simp)
    have hu : r * f ∈ rect n 0 := by
      have ht := I_pow_le_rect n hf
      rw [rect_eq_inf, Ideal.mem_inf] at ht
      exact ht.1
    have hv : s * f ∈ rect 0 n := by
      have ht := I_pow_le_rect n hg
      rw [rect_eq_inf, Ideal.mem_inf] at ht
      exact ht.2
    have hU : Prime (monP 1 0) := monP_1_0 ▸ (X_prime (R := ℚ) (i := (0 : Fin 2)))
    have hV : Prime (monP 0 1) := monP_0_1 ▸ (X_prime (R := ℚ) (i := (1 : Fin 2)))
    change r * f ∈ (Ideal.span {monP n 0}).comap includeA at hu
    change s * f ∈ (Ideal.span {monP 0 n}).comap includeA at hv
    have hUn : (monP 1 0) ^ n = monP n 0 := by simp [monP_pow]
    have hVn : (monP 0 1) ^ n = monP 0 n := by simp [monP_pow]
    change f ∈ (Ideal.span {monP n 0}).comap includeA ∧
      f ∈ (Ideal.span {monP 0 n}).comap includeA
    exact ⟨hUn ▸ invariant_mul_cancel hU hr (hUn.symm ▸ hu),
      hVn ▸ invariant_mul_cancel hV hs (hVn.symm ▸ hv)⟩
  · rintro ⟨hu, hv⟩ q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · refine ⟨mono 0 (n * 3) (by simp), by simp [pU, mono_mem_rect], ?_⟩
      have hspan : (Ideal.span {secondMonomial}) ^ n ≤ I ^ n :=
        pow_le_pow_left' (Ideal.span_mono (by simp)) n
      apply hspan
      rw [Ideal.span_singleton_pow, secondMonomial, mono_pow _ _ _ _ (by omega)]
      rw [singleton_mono_mem, mul_mono_mem_rect_iff]
      intro d hd
      have ht := (mem_rect f n 0).mp hu d hd
      omega
    · refine ⟨mono (n * 3) 0 (by simp), by simp [pV, mono_mem_rect], ?_⟩
      have hspan : (Ideal.span {firstMonomial}) ^ n ≤ I ^ n :=
        pow_le_pow_left' (Ideal.span_mono (by simp)) n
      apply hspan
      rw [Ideal.span_singleton_pow, firstMonomial, mono_pow _ _ _ _ (by omega)]
      rw [singleton_mono_mem, mul_mono_mem_rect_iff]
      intro d hd
      have ht := (mem_rect f 0 n).mp hv d hd
      omega

private theorem symbolicPower_map {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    (S : Submonoid B) [IsLocalization S L] (J : Ideal B)
    (hdisj : ∀ p ∈ J.minimalPrimes, Disjoint (S : Set B) (p : Set B)) (n : ℕ) :
    symbolicPower (J.map (algebraMap B L)) n = (symbolicPower J n).map (algebraMap B L) := by
  ext z
  obtain ⟨f, t, rfl⟩ := IsLocalization.exists_mk'_eq S z
  rw [IsLocalization.mk'_mem_map_algebraMap_iff S, mem_symbolicPower, ← Ideal.map_pow]
  constructor
  · intro hz
    refine ⟨1, S.one_mem, ?_⟩
    rw [one_mul, mem_symbolicPower]
    intro p hp
    let q := p.map (algebraMap B L)
    have hunder : q.under B = p :=
      IsLocalization.under_map_of_isPrime_disjoint S L hp.isPrime (hdisj p hp)
    have hq : q ∈ (J.map (algebraMap B L)).minimalPrimes := by
      rw [IsLocalization.minimalPrimes_map S L, Set.mem_preimage, hunder]
      exact hp
    obtain ⟨r, hr, hrf⟩ := hz q hq
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S r
    have ha : a ∉ p := by
      rwa [IsLocalization.mk'_mem_iff, ← Ideal.mem_comap, ← Ideal.under, hunder] at hr
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff S] at hrf
    obtain ⟨u, hu, h⟩ := hrf
    refine ⟨u * a, ?_, by simpa only [mul_assoc] using h⟩
    exact fun hp' => ha (hp.isPrime.mem_or_mem hp' |>.resolve_left
      (fun hup => Set.disjoint_left.mp (hdisj p hp) hu hup))
  · rintro ⟨u, hu, hf⟩ q hq
    rw [IsLocalization.minimalPrimes_map S L, Set.mem_preimage] at hq
    obtain ⟨r, hr, hrf⟩ := (mem_symbolicPower J n (u * f)).mp hf (q.under B) hq
    refine ⟨algebraMap B L r, hr, ?_⟩
    rw [← IsLocalization.mk'_one (M := S) L r, ← IsLocalization.mk'_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff S]
    exact ⟨u, hu, by simpa only [mul_left_comm] using hrf⟩

private def constA : A →+* ℚ := constantCoeff.comp includeA
private def m : Ideal A := RingHom.ker constA
private theorem constA_surjective : Function.Surjective constA := by
  intro c
  exact ⟨⟨C c, isWeightedHomogeneous_C _ _⟩, constantCoeff_C (Fin 2) c⟩
private theorem m_maximal : m.IsMaximal := RingHom.ker_isMaximal_of_surjective constA constA_surjective

private instance m_isPrime : m.IsPrime := m_maximal.isPrime
private abbrev R := Localization.AtPrime m
private def localMap : A →+* R := algebraMap A R
private def IR : Ideal R := I.map localMap
private theorem rect_le_m (i j : ℕ) (hij : 0 < i + j) : rect i j ≤ m := by
  intro f hf
  change f.1.coeff 0 = 0
  by_contra h
  have ⟨hi, hj⟩ := (mem_rect f i j).mp hf 0 (mem_support_iff.mpr h)
  change i ≤ 0 at hi
  change j ≤ 0 at hj
  omega

private theorem minima_disjoint_m : ∀ p ∈ I.minimalPrimes, Disjoint (m.primeCompl : Set A) (p : Set A) := by
  intro p hp
  rw [I_minimalPrimes] at hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [Set.disjoint_left]
  rintro f hf hf'
  rcases hp with rfl | rfl
  · exact hf (rect_le_m 1 0 (by decide) hf')
  · exact hf (rect_le_m 0 1 (by decide) hf')
private theorem IR_radical : IR.IsRadical := by
  rw [← Ideal.radical_eq_iff, IR, localMap, ← IsLocalization.map_radical m.primeCompl,
    Ideal.radical_eq_iff.mpr I_radical]
private theorem symbolicPower_IR (n : ℕ) :
    symbolicPower IR n = (rect n n).map localMap := by
  rw [IR, localMap, symbolicPower_map m.primeCompl I minima_disjoint_m, symbolicPower_I]
private theorem IR_square : symbolicPower IR 2 = IR ^ 2 := by
  rw [symbolicPower_IR, ← I_sq_eq_rect, Ideal.map_pow, IR]

private theorem cube_coeff_zero (f : A) (hf : f ∈ I ^ 3) :
    f.1.coeff (exponents 3 3) = 0 := by
  have hus : I ^ 3 = Ideal.span ({mono 6 3 (by decide), mono 5 4 (by decide),
      mono 4 5 (by decide), mono 3 6 (by decide)} : Set A) := by
    rw [pow_succ, I_square_generators, I, Ideal.span_mul_span]
    congr 1
    simp only [Set.insert_eq, Set.union_mul, Set.mul_union, Set.singleton_mul_singleton,
      firstMonomial, secondMonomial, mono_mul]
    ext g
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [hus] at hf
  rw [mem_span_terms_iff] at hf
  · by_contra hn
    obtain ⟨g, hg, e, he, hed⟩ := hf _ (mem_support_iff.mpr hn)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      simp at he <;>
      subst e <;> simp [exponents_le] at hed
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨exponents 6 3, rfl⟩
    · exact ⟨exponents 5 4, rfl⟩
    · exact ⟨exponents 4 5, rfl⟩
    · exact ⟨exponents 3 6, rfl⟩

private theorem witness_in_symbolic_cube : localMap witness ∈ symbolicPower IR 3 := by
  rw [symbolicPower_IR]
  exact Ideal.mem_map_of_mem _ witness_mem_rect

private theorem witness_not_in_cube : localMap witness ∉ IR ^ 3 := by
  intro hw
  rw [IR, ← Ideal.map_pow] at hw
  change algebraMap A R witness ∈ _ at hw
  obtain ⟨s, hs, hsw⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (S := R) m.primeCompl _ _).mp hw
  have hz := cube_coeff_zero _ hsw
  change (includeA (s * witness)).coeff (exponents 3 3) = 0 at hz
  rw [map_mul, witness, includeA_mono] at hz
  have he := coeff_mul_monomial 0 (exponents 3 3) 1 (includeA s)
  rw [zero_add, mul_one] at he
  apply hs
  change (includeA s).coeff 0 = 0
  exact he.symm.trans hz
private theorem IR_cube : symbolicPower IR 3 ≠ IR ^ 3 := by
  intro h
  exact witness_not_in_cube (h ▸ witness_in_symbolic_cube)
private def constEmbed : ℚ →+* A :=
  C.codRestrict veronese (fun a => isWeightedHomogeneous_C _ a)
private instance : Algebra ℚ A := constEmbed.toAlgebra

private theorem const_mul_mono (i j : ℕ) (h : (i + j) % 3 = 0) (c : ℚ) :
    constEmbed c * mono i j h = term (exponents i j) ((weight_eq_zero _).mpr (by simpa)) c := by
  apply veronese.subtype_injective
  change C c * monomial (exponents i j) 1 = monomial (exponents i j) c
  rw [C_mul_monomial, mul_one]
private def U3 : A := mono 3 0 (by decide)
private def V3 : A := mono 0 3 (by decide)
private def generators : Finset A := {U3, firstMonomial, secondMonomial, V3}

private theorem generator_of_degree (k l : ℕ) (hkl : k + l = 3) :
    mono k l (by omega) ∈ generators := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · have hl : l = 3 := by omega
    subst l
    simp [generators, V3]
  · have hl : l = 2 := by omega
    subst l
    simp [generators, secondMonomial]
  · have hl : l = 1 := by omega
    subst l
    simp [generators, firstMonomial]
  · have hl : l = 0 := by omega
    subst l
    simp [generators, U3]

private theorem mono_mem_adjoin (i j : ℕ) (h : (i + j) % 3 = 0) :
    mono i j h ∈ Algebra.adjoin ℚ (generators : Set A) := by
  suffices go : ∀ s i j, i + j = s → ∀ h : (i + j) % 3 = 0,
      mono i j h ∈ Algebra.adjoin ℚ (generators : Set A) by
    exact go (i + j) i j rfl h
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j hsum h
    by_cases h0 : s = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i j
      have hm : mono 0 0 (by decide) = 1 := by
        apply veronese.subtype_injective
        simp [mono, term, exponents]
      rw [hm]
      exact (Algebra.adjoin ℚ (generators : Set A)).one_mem
    · have h3 : 3 ≤ i + j := by omega
      let k := min i 3
      let l := 3-k
      have hk : k ≤ i := Nat.min_le_left _ _
      have hl : l ≤ j := by dsimp [l,k]; omega
      have hkl : k + l = 3 := by dsimp [l,k]; omega
      have hrest : (i-k + (j-l)) % 3 = 0 := by omega
      have hm := (Algebra.adjoin ℚ (generators : Set A)).mul_mem
        (Algebra.subset_adjoin (show mono k l (by omega) ∈ (generators : Set A)
          from generator_of_degree k l hkl))
        (ih (i-k + (j-l)) (by omega) (i-k) (j-l) rfl hrest)
      have heq : mono k l (by omega) * mono (i-k) (j-l) hrest = mono i j h := by
        apply veronese.subtype_injective
        change includeA _ = includeA _
        simp [monomial_mul_monomial, exponents_add, Nat.add_sub_of_le hk, Nat.add_sub_of_le hl]
      exact heq ▸ hm

private theorem generators_adjoin : Algebra.adjoin ℚ (generators : Set A) = ⊤ := by
  apply top_unique
  intro f _
  classical
  let summand (d : f.1.support) := term d.1 (weight_support f d.2) (f.1.coeff d.1)
  have sum_eq : ∑ d ∈ f.1.support.attach, summand d = f := sum_terms f
  rw [← sum_eq]
  refine (Algebra.adjoin ℚ (generators : Set A)).sum_mem ?_
  intro d _
  have he := (weight_eq_zero d.1).mp (weight_support f d.2)
  have hm := (Algebra.adjoin ℚ (generators : Set A)).mul_mem
    ((Algebra.adjoin ℚ (generators : Set A)).algebraMap_mem (f.1.coeff d.1))
    (mono_mem_adjoin (d.1 0) (d.1 1) he)
  change constEmbed _ * mono _ _ _ ∈ _ at hm
  rw [const_mul_mono] at hm
  have heq : term (exponents (d.1 0) (d.1 1)) ((weight_eq_zero _).mpr (by simpa))
      (f.1.coeff d.1) = summand d := by
    apply veronese.subtype_injective
    change monomial (exponents (d.1 0) (d.1 1)) _ = monomial d.1 _
    rw [exponents_eta]
  exact heq ▸ hm

private instance A_noetherian : IsNoetherianRing A := by
  let _ : Algebra.FiniteType ℚ A := ⟨⟨generators, generators_adjoin⟩⟩
  exact Algebra.FiniteType.isNoetherianRing ℚ A
private instance R_noetherian : IsNoetherianRing R :=
  IsLocalization.isNoetherianRing m.primeCompl R inferInstance

private theorem A_parameters_weakRegular : IsWeaklyRegular A [U3, V3] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  constructor
  · apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro z hz
    have hu : U3 ≠ 0 := by
      intro e
      have h := congrArg includeA e
      simp [U3] at h
    exact (mul_eq_zero.mp hz).resolve_left hu
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    change f ∈ U3 • (⊤ : Ideal A)
    change V3 * f ∈ U3 • (⊤ : Ideal A) at hf
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hf
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [U3, singleton_mono_mem] at hf ⊢
    rw [V3, mul_mono_mem_rect_iff] at hf
    rw [mem_rect]
    intro d hd
    exact ⟨by simpa only [zero_add] using (hf d hd).1, Nat.zero_le (d 1)⟩

private def parameters : List R := [localMap U3, localMap V3]
private theorem U3_mem_m : U3 ∈ m := rect_le_m 3 0 (by decide) (by simp [U3, mono_mem_rect])
private theorem V3_mem_m : V3 ∈ m := rect_le_m 0 3 (by decide) (by simp [V3, mono_mem_rect])
private theorem parameters_regular : IsRegular R parameters := by
  change IsRegular R ([U3, V3].map (algebraMap A R))
  apply A_parameters_weakRegular.isRegular_of_isLocalization_of_mem R m
  simp [U3_mem_m, V3_mem_m]

private theorem parameters_radical_A :
    (Ideal.span ({U3, V3} : Set A)).radical = m := by
  let J := Ideal.span ({U3, V3} : Set A)
  have hU : U3 ∈ J := Ideal.subset_span (by simp)
  have hV : V3 ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · exact m_isPrime.radical_le_iff.mpr (Ideal.span_le.mpr (by
      intro z hz
      rcases (show z = U3 ∨ z = V3 by simpa using hz) with rfl | rfl
      · exact U3_mem_m
      · exact V3_mem_m))
  · intro f hf
    classical
    let piece (d : f.1.support) := term d.1 (weight_support f d.2) (f.1.coeff d.1)
    have he : ∑ d ∈ f.1.support.attach, piece d = f := sum_terms f
    rw [← he]
    apply Ideal.sum_mem
    intro d _
    have hw := (weight_eq_zero _).mp (weight_support f d.2)
    have hn : d.1 ≠ 0 := fun e => (mem_support_iff.mp d.2) (e.symm ▸ hf)
    have hm : piece d = constEmbed (f.1.coeff d.1) * mono (d.1 0) (d.1 1) hw := by
      rw [const_mul_mono]
      apply veronese.subtype_injective
      change monomial d.1 _ = monomial (exponents (d.1 0) (d.1 1)) _
      rw [exponents_eta]
    rw [hm]
    apply J.radical.mul_mem_left
    apply Ideal.mem_radical_iff.mpr
    refine ⟨3, ?_⟩
    have hpos : 1 ≤ d.1 0 ∨ 1 ≤ d.1 1 := by
      by_contra! h
      apply hn
      rw [← exponents_eta d.1, show d.1 0 = 0 by omega, show d.1 1 = 0 by omega]
      simp [exponents]
    rw [mono_pow _ _ _ _ (by omega)]
    rcases hpos with h | h
    · apply ((Ideal.span_singleton_le_iff_mem (I := J)).mpr hU)
      rw [U3, singleton_mono_mem, mono_mem_rect]
      omega
    · apply ((Ideal.span_singleton_le_iff_mem (I := J)).mpr hV)
      rw [V3, singleton_mono_mem, mono_mem_rect]
      omega

private theorem parameters_radical_R : (Ideal.ofList parameters).radical = IsLocalRing.maximalIdeal R := by
  have he : Ideal.ofList parameters = (Ideal.span ({U3, V3} : Set A)).map localMap := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    unfold Ideal.ofList parameters
    congr 1
    ext z
    simp
  rw [he, localMap, ← IsLocalization.map_radical m.primeCompl, parameters_radical_A,
    IsLocalization.AtPrime.map_eq_maximalIdeal m R]

private theorem local_dimension : ringKrullDim R = 2 := by
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular parameters parameters_regular
  have hmax : ∀ q ∈ (Ideal.ofList parameters).minimalPrimes, q.IsMaximal := by
    intro q hq
    have hle := hq.isPrime.radical_le_iff.mpr hq.le
    rw [parameters_radical_R] at hle
    have hq' : q = IsLocalRing.maximalIdeal R := le_antisymm
      (IsLocalRing.le_maximalIdeal hq.isPrime.ne_top) hle
    rw [hq']
    infer_instance
  let _ : Ring.KrullDimLE 0 (R ⧸ Ideal.ofList parameters) :=
    (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal).mpr hmax
  let _ : Nontrivial (R ⧸ Ideal.ofList parameters) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun he => by
      have hh := parameters_radical_R
      rw [he, Ideal.radical_top] at hh
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hh.symm)
  rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance] at h
  simpa [parameters] using h.symm

private def U : P := X 0
private def V : P := X 1
private def F : P := U * V
private def lin (c : ℚ) : P := C c * U - V
private def reflection (c : ℚ) : P →ₐ[ℚ] P :=
  bind₁ ![U, lin c]
@[simp] private theorem reflection_U (c : ℚ) : reflection c U = U := by
  simp [reflection, U]
@[simp] private theorem reflection_V (c : ℚ) : reflection c V = lin c := by
  simp [reflection, V]
@[simp] private theorem reflection_lin (c : ℚ) : reflection c (lin c) = V := by
  simp [lin, ← algebraMap_eq]

private theorem reflection_involutive (c : ℚ) : Function.Involutive (reflection c) := by
  have hh : (reflection c).comp (reflection c) = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change reflection c (reflection c U) = U
      simp
    · change reflection c (reflection c V) = V
      simp
  intro p
  exact DFunLike.congr_fun hh p
private def reflectionEquiv (c : ℚ) : P ≃ₐ[ℚ] P :=
  AlgEquiv.ofBijective (reflection c) (reflection_involutive c).bijective
private theorem lin_prime (c : ℚ) : Prime (lin c) := by
  rw [← reflection_V]
  exact (MulEquiv.prime_iff (reflectionEquiv c) (p := V)).mpr X_prime
private def ev (r s : ℚ) : P →+* ℚ := eval ![r,s]

@[simp] private theorem ev_U (r s : ℚ) : ev r s U = r := by simp [ev, U]
@[simp] private theorem ev_V (r s : ℚ) : ev r s V = s := by simp [ev, V]
@[simp] private theorem ev_lin (r s c : ℚ) : ev r s (lin c) = c * r-s := by
  rw [lin, map_sub, map_mul, ev_U, ev_V]
  simp [ev]
private theorem not_dvd_of_eval {p q : P} (e : P →+* ℚ) (hp : e p = 0) (hq : e q ≠ 0) : ¬p ∣ q := by
  intro h
  have hd := map_dvd e h
  exact hq (zero_dvd_iff.mp (hp ▸ hd))

private theorem x_squarefree : Squarefree (F * lin 2) := by
  have hu : Prime U := X_prime
  have hv : Prime V := X_prime
  have hl := lin_prime 2
  have huv : IsRelPrime U V := hu.irreducible.isRelPrime_iff_not_dvd.mpr (not_dvd_of_eval (ev 0 1) (by simp) (by simp))
  have hlu : IsRelPrime (lin 2) U := hl.irreducible.isRelPrime_iff_not_dvd.mpr
    (not_dvd_of_eval (ev 1 2) (by norm_num) (by simp))
  have hlv : IsRelPrime (lin 2) V := hl.irreducible.isRelPrime_iff_not_dvd.mpr
    (not_dvd_of_eval (ev 1 2) (by norm_num) (by norm_num))
  exact squarefree_mul_iff.mpr
    ⟨(hlu.mul_right hlv).symm, squarefree_mul_iff.mpr ⟨huv, hu.squarefree, hv.squarefree⟩, hl.squarefree⟩
private def xA : A := constEmbed 2 * firstMonomial - secondMonomial
private def aA : A := secondMonomial - firstMonomial
private theorem includeA_constEmbed (c : ℚ) : includeA (constEmbed c) = C c := rfl
private theorem includeA_first : includeA firstMonomial = F * U := by
  change monP 2 1 = _
  rw [F, U, V, ← monP_1_0, ← monP_0_1, monP_mul, monP_mul]

private theorem includeA_second : includeA secondMonomial = F * V := by
  change monP 1 2 = _
  rw [F, U, V, ← monP_1_0, ← monP_0_1, monP_mul, monP_mul]
private theorem includeA_x : includeA xA = F * lin 2 := by
  simp [xA, includeA_constEmbed, includeA_first, includeA_second, lin]
  ring
private theorem includeA_a : includeA aA = -(F * lin 1) := by
  simp [aA, includeA_first, includeA_second, lin]
  ring

private theorem I_span_xa : I = Ideal.span {xA, aA} := by
  apply le_antisymm
  · have hx : xA ∈ Ideal.span ({xA,aA} : Set A) := Ideal.subset_span (by simp)
    have ha : aA ∈ Ideal.span ({xA,aA} : Set A) := Ideal.subset_span (by simp)
    have h1 : xA+aA = firstMonomial := by
      have h : constEmbed 2 = 1 + 1 := by
        rw [← map_one constEmbed, ← map_add]
        norm_num
      unfold xA aA
      rw [h]
      ring
    have h2 : xA+aA+aA = secondMonomial := by
      rw [h1, aA]
      ring
    rw [I, Ideal.span_le]
    intro z hz
    rcases (show z = firstMonomial ∨ z = secondMonomial by simpa using hz) with rfl | rfl
    · rw [← h1]
      exact Ideal.add_mem _ hx ha
    · rw [← h2]
      exact Ideal.add_mem _ (Ideal.add_mem _ hx ha) ha
  · have h₁ : firstMonomial ∈ I := Ideal.subset_span (by simp)
    have h₂ : secondMonomial ∈ I := Ideal.subset_span (by simp)
    rw [Ideal.span_le]
    intro z hz
    rcases (show z = xA ∨ z = aA by simpa using hz) with rfl | rfl
    · exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h₁) h₂
    · exact Ideal.sub_mem _ h₂ h₁

private theorem invariant_quotient {p q : A} {g : P} (hp : includeA p ≠ 0)
    (he : includeA p * g = includeA q) :
    IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ZMod 3)) g 0 := by
  let w := fun _ : Fin 2 => (1 : ZMod 3)
  suffices heq : g = weightedHomogeneousComponent w 0 g by
    rw [heq]
    exact weightedHomogeneousComponent_isWeightedHomogeneous (w := w) 0 g
  let _ := weightedGradedAlgebra ℚ w
  have h := DirectSum.coe_decompose_mul_add_of_left_mem (weightedHomogeneousSubmodule ℚ w)
    (i := 0) (j := 0) (a := includeA p) (b := g) p.2
  change ((decompose' ℚ w (includeA p * g) 0 : weightedHomogeneousSubmodule ℚ w 0) : P) =
    includeA p * (decompose' ℚ w g 0 : weightedHomogeneousSubmodule ℚ w 0) at h
  have hq : IsWeightedHomogeneous w (includeA q) 0 := q.2
  rw [he, decompose'_apply, decompose'_apply, hq.weightedHomogeneousComponent_same, ← he] at h
  exact mul_left_cancel₀ hp h
private theorem principal_contract (p : A) (hp : includeA p ≠ 0) :
    Ideal.span {p} = (Ideal.span {includeA p}).comap includeA := by
  ext q
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · exact map_dvd includeA
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, invariant_quotient hp hg.symm⟩, veronese.subtype_injective hg⟩

private theorem xA_ne_zero : includeA xA ≠ 0 := by
  rw [includeA_x]
  exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (lin_prime 2).ne_zero
private theorem span_xA_radical : (Ideal.span {xA}).IsRadical := by
  rw [principal_contract xA xA_ne_zero, includeA_x]
  exact (isRadical_iff_span_singleton.mp x_squarefree.isRadical).comap _

private def x : R := localMap xA
private def a : R := localMap aA
private theorem IR_span_xa : IR = Ideal.span {x,a} := by
  rw [IR, I_span_xa, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rfl
private theorem span_x_radical : (Ideal.span {x}).IsRadical := by
  have h := IsLocalization.map_radical m.primeCompl R (Ideal.span {xA})
  rw [Ideal.radical_eq_iff.mpr span_xA_radical, Ideal.map_span, Set.image_singleton] at h
  exact Ideal.radical_eq_iff.mp h.symm

private theorem constantCoeff_lin (c : ℚ) : (lin c).constantCoeff = 0 := by
  simp [lin, U, V]
private theorem lin_not_dvd_of_denominator {f : A} (hf : f ∉ m) (c : ℚ) :
    ¬lin c ∣ includeA f := by
  exact not_dvd_of_eval constantCoeff (constantCoeff_lin c) hf
private theorem not_mem_local_span {p q : A} (c : ℚ) (hp : lin c ∣ includeA p)
    (hq : ¬lin c ∣ includeA q) :
    localMap q ∉ Ideal.span {localMap p} := by
  intro h
  rw [← Set.image_singleton, ← Ideal.map_span] at h
  obtain ⟨s, hs, hsq⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (S := R) m.primeCompl _ _).mp h
  rw [Ideal.mem_span_singleton] at hsq
  have hdiv := dvd_trans hp (map_dvd includeA hsq)
  rw [map_mul] at hdiv
  exact hq (((lin_prime c).dvd_or_dvd hdiv).resolve_left (lin_not_dvd_of_denominator hs c))

private theorem a_not_mem_span_x : a ∉ Ideal.span {x} := by
  apply not_mem_local_span 2
  · rw [includeA_x]
    exact dvd_mul_left _ _
  · rw [includeA_a]
    apply not_dvd_of_eval (ev 1 2)
    · norm_num
    · norm_num [F]
private theorem x_not_mem_span_a : x ∉ Ideal.span {a} := by
  apply not_mem_local_span 1
  · rw [includeA_a, dvd_neg]
    exact dvd_mul_left _ _
  · rw [includeA_x]
    apply not_dvd_of_eval (ev 1 1)
    · norm_num
    · norm_num [F]

private theorem x_ne_zero : x ≠ 0 := by
  intro hh
  exact xA_ne_zero (by rw [(IsLocalization.injective (S := R) (M := m.primeCompl)
    (fun _ h => mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => h (e ▸ m.zero_mem)))) (show
      algebraMap A R xA = algebraMap A R 0 by simpa [x, localMap] using hh), map_zero])
private theorem x_regular : IsRegular R [x] := by
  have hx : x ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R]
    apply Ideal.mem_map_of_mem
    change (includeA xA).constantCoeff = 0
    simp [includeA_x, constantCoeff_lin]
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (fun r hr => by simpa using (show r = x → r ∈ IsLocalRing.maximalIdeal R from fun he => he ▸ hx) (by simpa using hr))).mpr
  rw [isWeaklyRegular_singleton_iff, isSMulRegular_iff_right_eq_zero_of_smul]
  intro z hz
  exact (mul_eq_zero.mp hz).resolve_left x_ne_zero

private theorem colon_a_square_iff (z : R) : z * a^2 ∈ Ideal.span {x} ↔ z * a ∈ Ideal.span {x} := by
  constructor
  · intro h
    apply span_x_radical
    refine ⟨2, ?_⟩
    rw [mul_pow]
    have hm := (Ideal.span ({x} : Set R)).mul_mem_left z h
    simpa only [pow_two, mul_assoc] using hm
  · intro h
    rw [pow_two, ← mul_assoc, mul_comm (z * a)]
    exact (Ideal.span ({x} : Set R)).mul_mem_left a h

/-- Cohen–Macaulayness for a Noetherian ring, using regular sequences in its
maximal localizations. -/
def CohenMacaulay (B : Type*) [CommRing B] : Prop :=
  ∀ q : Ideal B, ∀ hq : q.IsMaximal,
    letI := hq.isPrime
    let L := Localization.AtPrime q
    ∃ rs : List L, IsRegular L rs ∧ ringKrullDim L = rs.length

/-- Definition 2.1, with zero-based indices and the initial ideal given by `take`. -/
def IsDSequence {B : Type*} [CommRing B] (rs : List B) : Prop :=
  (∀ i : Fin rs.length, rs[i] ∉ Ideal.ofList (rs.eraseIdx i.val)) ∧
  (∀ i j : Fin rs.length, i ≤ j → ∀ z : B,
    z * (rs[i] * rs[j]) ∈ Ideal.ofList (rs.take i.val) ↔
    z * rs[j] ∈ Ideal.ofList (rs.take i.val))

private theorem R_cohenMacaulay : CohenMacaulay R := by
  intro q hq
  have : q.IsPrime := hq.isPrime
  let L := Localization.AtPrime q
  have hEq := IsLocalRing.eq_maximalIdeal hq
  have hm : ∀ r ∈ parameters, r ∈ q := by
    intro r hr
    rw [hEq, ← IsLocalization.AtPrime.map_eq_maximalIdeal m R]
    change r ∈ [localMap U3, localMap V3] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Ideal.mem_map_of_mem _ U3_mem_m
    · exact Ideal.mem_map_of_mem _ V3_mem_m
  have hUnits : q.primeCompl ≤ IsUnit.submonoid R := by
    intro r hr
    change IsUnit r
    exact IsLocalRing.notMem_maximalIdeal.mp (by rw [← hEq]; exact Ideal.mem_primeCompl_iff.mp hr)
  let e := IsLocalization.atUnits R q.primeCompl (S := L) hUnits
  refine ⟨parameters.map (algebraMap R L),
    parameters_regular.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem L q hm, ?_⟩
  change ringKrullDim L = _
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, local_dimension, List.length_map]
  rfl

private theorem xa_dsequence : IsDSequence [x,a] := by
  constructor
  · intro i
    fin_cases i
    · simpa [Ideal.ofList_cons] using x_not_mem_span_a
    · simpa [Ideal.ofList_cons] using a_not_mem_span_x
  · intro i j hij z
    fin_cases i <;> fin_cases j
    · change z * (x * x) ∈ Ideal.ofList [] ↔ z * x ∈ Ideal.ofList []
      simp [mul_eq_zero, x_ne_zero]
    · change z * (x * a) ∈ Ideal.ofList [] ↔ z * a ∈ Ideal.ofList []
      simp [mul_eq_zero, x_ne_zero]
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |> False.elim
    · change z * (a * a) ∈ Ideal.ofList [x] ↔ z * a ∈ Ideal.ofList [x]
      simpa [Ideal.ofList_cons, pow_two] using colon_a_square_iff z

/-- The positive implication asked about in arXiv:2612.04627v1, Question 3.10.
A fixed small universe suffices to refute the unrestricted assertion. -/
def claim : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (J : Ideal B) (rs : List B),
    CohenMacaulay B → 2 ≤ rs.length → J = Ideal.ofList rs →
    J.IsRadical → IsDSequence rs → IsRegular B (rs.take (rs.length - 1)) →
    (∃ n : ℕ, 2 ≤ n ∧ symbolicPower J n = J ^ n) →
    ∀ n : ℕ, 1 ≤ n → symbolicPower J n = J ^ n

theorem result : ¬ claim := by
  intro h
  have hIR : IR = Ideal.ofList [x,a] := by
    rw [IR_span_xa]
    unfold Ideal.ofList
    congr 1
    ext z
    simp
  exact IR_cube (h R IR [x,a] R_cohenMacaulay (by decide) hIR IR_radical xa_dsequence
    x_regular ⟨2, by decide, IR_square⟩ 3 (by decide))

end
end D5.S3.Factorization.IdealPowers.NambiSelvarajaSymbolicPowers
