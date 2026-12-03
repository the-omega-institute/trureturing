/- GID: D5/S3/Factorization/DaoSubadditivity/Question23
   generality: G
   mirror-B: D5/B/S3/Factorization/DaoSubadditivity/Question23
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subadditivity of all three Dao numbers under finite nonempty products. -/

import D5.S3.Factorization.DaoSubadditivity.FullIdeals
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Subadditivity of Dao numbers -/

namespace DaoSubadditivity

open Ideal
open scoped BigOperators

variable {R : Type*} [CommRing R]

private theorem radical_mul_pow {m I : Ideal R} (hm : m.IsPrime) (hI : I.radical = m) (n : ℕ) :
    (I * m ^ n).radical = m := by
  cases n with
  | zero => simpa using hI
  | succ n => rw [Ideal.radical_mul, hI, Ideal.radical_pow m (Nat.succ_ne_zero n),
                  hm.radical, inf_idem]

private noncomputable def threshold {m : Ideal R} {P : Ideal R → Prop} {I : Ideal R}
    (h : ∃ a, Tail m P I a) : ℕ :=
  by classical exact Nat.find h

private theorem tail_iff_threshold_le {m : Ideal R} {P : Ideal R → Prop} {I : Ideal R}
    (h : ∃ a, Tail m P I a) (a : ℕ) : Tail m P I a ↔ threshold h ≤ a := by
  classical
  refine ⟨Nat.find_min' h, ?_⟩
  intro ha k hk
  exact Nat.find_spec h k (ha.trans hk)

/-- Put all excess on the first factor and combine the remaining factors inductively. -/
private theorem tail_product {m : Ideal R} (hm : m.IsPrime) {P : Ideal R → Prop}
    (hMul : ∀ I J : Ideal R, I.radical = m → J.radical = m → P I → P J → P (I * J))
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (I : ι → Ideal R) (a : ι → ℕ)
    (hI : ∀ i ∈ s, (I i).radical = m) (hTail : ∀ i ∈ s, Tail m P (I i) (a i)) :
    (∏ i ∈ s, I i).radical = m ∧ Tail m P (∏ i ∈ s, I i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨hr, ht⟩ := ih hs' (fun j hj => hI j (Finset.mem_insert_of_mem hj))
        (fun j hj => hTail j (Finset.mem_insert_of_mem hj))
      have hri := hI i (Finset.mem_insert_self i s)
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine ⟨by rw [Ideal.radical_mul, hri, hr, inf_idem], ?_⟩
      intro k hk
      let b := ∑ j ∈ s, a j
      have hkb : k - b + b = k := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hk)
      have ha : a i ≤ k - b := Nat.le_sub_of_add_le hk
      have hfactor := hTail i (Finset.mem_insert_self i s) (k - b) ha
      have hrest := ht b le_rfl
      have hp := hMul _ _ (radical_mul_pow hm hri _) (radical_mul_pow hm hr _) hfactor hrest
      convert hp using 1
      conv_lhs => rw [← hkb, pow_add]
      ac_rfl
    · have hse := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst s
      simpa using And.intro (hI i (Finset.mem_singleton_self i))
        (hTail i (Finset.mem_singleton_self i))

private noncomputable def linearPolynomial {K : Type*} [Field K]
    (g : (Fin 2 → K) →ₗ[K] K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C (g ![1, 0]) * MvPolynomial.X 0 +
    MvPolynomial.C (g ![0, 1]) * MvPolynomial.X 1

private theorem eval_linearPolynomial {K : Type*} [Field K]
    (g : (Fin 2 → K) →ₗ[K] K) (v : Fin 2 → K) :
    MvPolynomial.eval v (linearPolynomial g) = g v := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [linearPolynomial, mul_comm]

section Saturation

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

private theorem exists_stable_colon (J B : Ideal A) :
    ∃ (K : Ideal A) (c : ℕ), J ≤ K ∧ K.colon (B : Set A) = K ∧ B ^ c * K ≤ J := by
  let F : ℕ →o Ideal A :=
    ⟨fun n => J.colon (↑(B ^ n) : Set A),
     fun _ _ h => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)⟩
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) F
  refine ⟨F c, c, Ideal.le_colon, ?_, ?_⟩
  · apply le_antisymm ?_ Ideal.le_colon
    intro x hx
    change x ∈ F c
    rw [hc (c + 1) (Nat.le_succ c)]
    apply Submodule.mem_colon.mpr
    intro y hy
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have hxb := Submodule.mem_colon.mp hx b hb
      have := Submodule.mem_colon.mp hxb a ha
      simpa only [smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using this
    | add a ha b hb hxa hxb =>
      simpa only [smul_add] using J.add_mem hxa hxb
  · apply Ideal.mul_le.mpr
    intro b hb a ha
    simpa only [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp ha b hb

private theorem exists_avoidance_data (J B : Ideal A) :
    ∃ (K : Ideal A) (n : ℕ),
      J ≤ K ∧
      (∀ P ∈ associatedPrimes A (A ⧸ K), ¬ B ≤ P) ∧
      (∀ k ≥ n, B ^ k ⊓ K ≤ J) := by
  obtain ⟨K, c, hJK, hK, hc⟩ := exists_stable_colon J B
  obtain ⟨d, hd⟩ := B.exists_pow_inf_eq_pow_smul K
  refine ⟨K, c + d, hJK, ?_, ?_⟩
  · intro P hP hBP
    obtain ⟨hprime, u, hu⟩ := isAssociatedPrime_iff.mp hP
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have ha : a ∈ K := by
      rw [← hK]
      apply Submodule.mem_colon.mpr
      intro b hb
      have hmem : b ∈ (⊥ : Submodule A (A ⧸ K)).colon {Ideal.Quotient.mk K a} :=
        hu ▸ hBP hb
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.Quotient.algebraMap_eq,
        Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, mul_comm] using hmem
    have h0 : Ideal.Quotient.mk K a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    exact hprime.ne_top (by simp [hu, h0])
  · intro k hk
    have hdk : d ≤ k := by omega
    have h := hd k hdk
    simp only [smul_eq_mul, mul_top] at h
    rw [h]
    exact (Ideal.mul_mono (Ideal.pow_le_pow_right (by omega : c ≤ k - d)) inf_le_right).trans hc

end Saturation

section Rees

open Polynomial

variable (m : Ideal R)

private noncomputable def reesMonomial (n : ℕ) (a : R) (ha : a ∈ m ^ n) : reesAlgebra m :=
  ⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩

private theorem reesMonomial_add {n : ℕ} {a b : R} (ha : a ∈ m ^ n) (hb : b ∈ m ^ n) :
    reesMonomial m n (a + b) (Ideal.add_mem _ ha hb) =
      reesMonomial m n a ha + reesMonomial m n b hb :=
  Subtype.ext (map_add (monomial n) a b)

private theorem reesMonomial_mul {n k : ℕ} {a b : R} (ha : a ∈ m ^ n) (hb : b ∈ m ^ k) :
    reesMonomial m n a ha * reesMonomial m k b hb =
      reesMonomial m (n + k) (a * b) (by rw [pow_add]; exact Ideal.mul_mem_mul ha hb) :=
  Subtype.ext (monomial_mul_monomial n k a b)

private noncomputable def degreeOne (x : m) : reesAlgebra m :=
  reesMonomial m 1 x (by simp [x.property])

private noncomputable def reesPositive : Ideal (reesAlgebra m) :=
  span (Set.range (degreeOne m))

private theorem reesMonomial_mem_positive_pow (n : ℕ) (a : R) (ha : a ∈ m ^ n) :
    reesMonomial m n a ha ∈ reesPositive m ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha' : a ∈ m ^ n * m := by simpa only [pow_succ] using ha
    revert ha
    induction ha' using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      intro _
      rw [pow_succ, ← reesMonomial_mul m hu (show v ∈ m ^ 1 by simpa using hv)]
      exact Ideal.mul_mem_mul (ih u hu) (Ideal.subset_span (Set.mem_range_self (⟨v, hv⟩ : m)))
    | add u hu v hv h_u h_v =>
      intro _
      rw [reesMonomial_add]
      · exact Ideal.add_mem _ (h_u (by simpa only [pow_succ] using hu))
          (h_v (by simpa only [pow_succ] using hv))
      · simpa only [pow_succ] using hu
      · simpa only [pow_succ] using hv

private theorem reesMonomial_mem_extended_iff (I : Ideal R) (n : ℕ) {a : R} (ha : a ∈ m ^ n) :
    reesMonomial m n a ha ∈ I.map (algebraMap R (reesAlgebra m)) ↔ a ∈ I * m ^ n := by
  constructor
  · intro h
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at h
    have hcoeff (p : reesAlgebra m) (hp : p ∈ I • (⊤ : Submodule R (reesAlgebra m))) :
        p.val.coeff n ∈ I * m ^ n := by
      induction hp using Submodule.smul_induction_on' with
      | smul b hb p hp =>
        simpa using Ideal.mul_mem_mul hb ((mem_reesAlgebra_iff m _).mp p.property n)
      | add p hp q hq h_p h_q => simpa using Ideal.add_mem _ h_p h_q
    simpa [reesMonomial] using hcoeff _ h
  · intro h
    revert ha
    induction h using Submodule.mul_induction_on' with
    | mem_mul_mem b hb t ht =>
      intro _
      have hmul : algebraMap R (reesAlgebra m) b * reesMonomial m n t ht =
          reesMonomial m n (b * t) (Ideal.mul_mem_left _ _ ht) := by
        apply Subtype.ext
        change C b * monomial n t = monomial n (b * t)
        rw [← monomial_zero_left, monomial_mul_monomial, zero_add]
      rw [← hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb)
    | add u hu v hv h_u h_v =>
      intro _
      rw [reesMonomial_add]
      · exact Ideal.add_mem _ (h_u (Ideal.mul_le_right hu)) (h_v (Ideal.mul_le_right hv))
      · exact Ideal.mul_le_right hu
      · exact Ideal.mul_le_right hv

end Rees

section PrimeAvoidance

open IsLocalRing Polynomial

variable [IsLocalRing R]

private noncomputable def degreeOneLinear : maximalIdeal R →ₗ[R] reesAlgebra (maximalIdeal R) where
  toFun := degreeOne (maximalIdeal R)
  map_add' x y := reesMonomial_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    change monomial 1 (r * (x : R)) = r • monomial 1 (x : R)
    rw [smul_monomial, smul_eq_mul]

private theorem ForGeneral.finset_all
    {e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R)}
    {ι : Type*} (s : Finset ι) {P : ι → R → Prop}
    (h : ∀ i ∈ s, ForGeneral e (P i)) : ForGeneral e (fun x => ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s hi ih =>
    have hrest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ((h i (Finset.mem_insert_self i s)).and hrest).mono
      (fun x _ hx j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ hx.1) (hx.2 j))

private theorem forGeneral_avoids_submodule
    (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))
    (N : Submodule R (maximalIdeal R)) (hN : N ≠ ⊤)
    (hker : LinearMap.ker (maximalIdeal R).toCotangent ≤ N) :
    ForGeneral e (fun x => ∀ hx : x ∈ maximalIdeal R, (⟨x, hx⟩ : maximalIdeal R) ∉ N) := by
  let m := maximalIdeal R
  let N' := N.map m.toCotangent
  let V : Submodule (ResidueField R) (CotangentSpace R) :=
    { carrier := N'
      add_mem' := N'.add_mem
      zero_mem' := N'.zero_mem
      smul_mem' := by
        intro c v hv
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact N'.smul_mem r hv }
  have hproper : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro heq
    apply hN
    have hmap : N.map m.toCotangent = ⊤ := by
      change V.restrictScalars R = ⊤
      rw [heq, Submodule.restrictScalars_top]
    have hpull := congrArg (Submodule.comap m.toCotangent) hmap
    rwa [Submodule.comap_map_eq, sup_eq_left.mpr hker, Submodule.comap_top] at hpull
  obtain ⟨f, hf, hV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  let g := f.comp e.symm.toLinearMap
  let p := linearPolynomial g
  have heval (v : Fin 2 → ResidueField R) : MvPolynomial.eval v p = g v :=
    eval_linearPolynomial g v
  have hp : p ≠ 0 := by
    intro hp
    apply hf
    ext v
    have hh := heval (e v)
    rw [hp, map_zero] at hh
    simpa [g] using hh.symm
  refine ⟨p, hp, fun x hx hx' hmem => hx ?_⟩
  rw [heval]
  have hmem' : m.toCotangent x ∈ V := Submodule.mem_map.mpr ⟨x, hmem, rfl⟩
  have hzero : f (m.toCotangent x) ∈ V.map f := Submodule.mem_map_of_mem hmem'
  rw [hV, Submodule.mem_bot] at hzero
  simpa [g] using hzero


private theorem forGeneral_avoids_rees_prime [IsNoetherianRing R]
    (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))
    (P : Ideal (reesAlgebra (maximalIdeal R)))
    (hmP : (maximalIdeal R).map (algebraMap R (reesAlgebra (maximalIdeal R))) ≤ P)
    (hplus : ¬ reesPositive (maximalIdeal R) ≤ P) :
    ForGeneral e (fun x => ∀ hx : x ∈ maximalIdeal R, degreeOne (maximalIdeal R) ⟨x, hx⟩ ∉ P) := by
  let m := maximalIdeal R
  let N := (P.restrictScalars R).comap (degreeOneLinear (R := R))
  have hN : N ≠ ⊤ := by
    intro heq
    apply hplus
    rw [reesPositive, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    change x ∈ N
    simp [heq]
  have hker : LinearMap.ker m.toCotangent ≤ N := by
    intro x hx
    have hx' : (x : R) ∈ m * m := by
      simpa only [pow_two] using (m.mem_toCotangent_ker).mp hx
    have haux : ∀ (a : R) (ha : a ∈ m), a ∈ m * m → degreeOne m ⟨a, ha⟩ ∈ P := by
      intro a ha hprod
      revert ha
      induction hprod using Submodule.mul_induction_on' with
      | mem_mul_mem b hb c hc =>
        intro hbc
        have hmultiplication := (degreeOneLinear (R := R)).map_smul b ⟨c, hc⟩
        change degreeOne m ⟨b * c, hbc⟩ = _ at hmultiplication
        rw [hmultiplication, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (hmP (Ideal.mem_map_of_mem _ hb))
      | add b hb c hc ihb ihc =>
        intro hbc
        have hb' := Ideal.mul_le_right hb
        have hc' := Ideal.mul_le_right hc
        have hadd := (degreeOneLinear (R := R)).map_add ⟨b, hb'⟩ ⟨c, hc'⟩
        change degreeOne m ⟨b + c, hbc⟩ = _ at hadd
        rw [hadd]
        exact P.add_mem (ihb hb') (ihc hc')
    exact haux x x.property hx'
  exact forGeneral_avoids_submodule e N hN hker

end PrimeAvoidance

section EventualFullness

open IsLocalRing Polynomial

private theorem pow_eq_parameter_mul_add_pow
    {m : Ideal R} {x y : R} (hm : m = span {x} + span {y}) (n : ℕ) :
    m ^ (n + 1) = span {x} * m ^ n + (span {y}) ^ (n + 1) := by
  let X : Ideal R := span {x}
  let Y : Ideal R := span {y}
  change m ^ (n + 1) = X * m ^ n + Y ^ (n + 1)
  have hYm : Y ≤ m := hm ▸ le_sup_right
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    calc
      m ^ (n + 1 + 1) = (X + Y) * m ^ (n + 1) := by
        rw [pow_succ' m]
        exact congrArg (fun L : Ideal R => L * m ^ (n + 1)) hm
      _ = X * m ^ (n + 1) + Y * m ^ (n + 1) := by rw [add_mul]
      _ = X * m ^ (n + 1) + (X * (Y * m ^ n) + Y ^ (n + 1 + 1)) := by
        congr 1
        rw [ih, mul_add, mul_left_comm Y X, ← pow_succ' Y]
      _ = X * m ^ (n + 1) + Y ^ (n + 1 + 1) := by
        rw [← add_assoc]
        congr 1
        apply sup_eq_left.mpr
        rw [pow_succ' m]
        exact Ideal.mul_mono le_rfl (Ideal.mul_mono hYm le_rfl)

private theorem ambient_pow_cancel [IsDomain R] {m : Ideal R} {x y a : R}
    (hx : (span {x} : Ideal R).IsPrime) (hx0 : x ≠ 0)
    (hy : y ∉ (span {x} : Ideal R)) (hm : m = span {x} + span {y})
    (n : ℕ) (ha : a * x ∈ m ^ (n + 1)) : a ∈ m ^ n := by
  rw [pow_eq_parameter_mul_add_pow hm n, Ideal.span_singleton_pow] at ha
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b, hb, rfl⟩ := mem_span_singleton_mul.mp hu
  obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hv
  have hvx : c * y ^ (n + 1) ∈ (span {x} : Ideal R) := by
    have h : c * y ^ (n + 1) = x * (a - b) := by
      rw [mul_sub, mul_comm x a, ← huv, add_sub_cancel_left]
    rw [h]
    exact Ideal.mul_mem_right _ _ (mem_span_singleton_self x)
  have hcx : c ∈ (span {x} : Ideal R) :=
    (hx.mem_or_mem hvx).resolve_right (fun hy' => hy (hx.mem_of_pow_mem _ hy'))
  obtain ⟨d, hd⟩ := mem_span_singleton'.mp hcx
  have h : a = b + d * y ^ (n + 1) := by
    apply mul_left_cancel₀ hx0
    rw [mul_add, ← mul_assoc, mul_comm x d, hd, huv, mul_comm]
  rw [h]
  apply Ideal.add_mem _ hb
  apply Ideal.mul_mem_left
  exact Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (hm ▸ mem_sup_right (mem_span_singleton_self y)) _)

private theorem eventual_mFull [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))
    (hparams : ParameterQuotients (R := R)) {I : Ideal R}
    (hI : I.radical = maximalIdeal R) :
    ∃ n, Tail (maximalIdeal R) (MFull e) I n := by
  classical
  let m := maximalIdeal R
  let A := reesAlgebra m
  let J := I.map (algebraMap R A)
  let B := reesPositive m
  obtain ⟨K, n, hJK, hKprime, hK⟩ := exists_avoidance_data J B
  let S := (associatedPrimes.finite A (A ⧸ K)).toFinset
  have hS (P : Ideal A) : P ∈ S ↔ P ∈ associatedPrimes A (A ⧸ K) :=
    (associatedPrimes.finite A (A ⧸ K)).mem_toFinset
  have hP (P : Ideal A) (hPS : P ∈ S) : ForGeneral e
      (fun x => ∀ hx : x ∈ m, degreeOne m ⟨x, hx⟩ ∉ P) := by
    have hP' := (hS P).mp hPS
    obtain ⟨hprime, u, hPcolon⟩ := isAssociatedPrime_iff.mp hP'
    have hKP : K ≤ P := by
      intro a ha
      rw [hPcolon, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    have hmP : m.map (algebraMap R A) ≤ P := by
      apply Ideal.map_le_iff_le_comap.mpr
      have hPcomap := hprime.comap (algebraMap R A)
      change maximalIdeal R ≤ P.comap (algebraMap R A)
      rw [← hI]
      apply hPcomap.radical_le_iff.mpr
      exact Ideal.map_le_iff_le_comap.mp (hJK.trans hKP)
    exact forGeneral_avoids_rees_prime e P hmP (hKprime P hP')
  have havoid := (forGeneral_parameter e).and (ForGeneral.finset_all S hP)
  refine ⟨n, ?_⟩
  intro k hk
  refine havoid.mono (fun x hx ⟨hx2, hxavoid⟩ => ?_)
  obtain ⟨hprime, _, y, hy, hm⟩ := hparams x hx hx2
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Ideal.zero_mem _)
  apply le_antisymm
  · intro a ha
    have hax : a * x ∈ I * m ^ (k + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact Submodule.mem_colon_singleton.mp ha
    have ham := ambient_pow_cancel hprime hx0 hy hm k (Ideal.mul_le_right hax)
    let f : A := reesMonomial m k a ham
    let g : A := degreeOne m ⟨x, hx⟩
    have hfg : f * g ∈ J := by
      change reesMonomial m k a ham * reesMonomial m 1 x _ ∈ J
      rw [reesMonomial_mul]
      exact (reesMonomial_mem_extended_iff m I (k + 1) _).mpr hax
    have hfK : f ∈ K := by
      by_contra hnot
      have hqf : Ideal.Quotient.mk K f ≠ 0 :=
        fun h => hnot (Ideal.Quotient.eq_zero_iff_mem.mp h)
      obtain ⟨P, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hqf
      apply hxavoid P ((hS P).mpr hp) hx
      apply hle
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, mul_comm g f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJK hfg)
    have hfB : f ∈ B ^ k := reesMonomial_mem_positive_pow m k a ham
    exact (reesMonomial_mem_extended_iff m I k ham).mp (hK k hk ⟨hfB, hfK⟩)
  · intro a ha
    exact Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_mul ha hx)

end EventualFullness

section Generic

open IsLocalRing

variable [IsLocalRing R]

variable (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))
variable [IsDomain R] [Infinite (ResidueField R)]

/-- The conditional three-number endpoint. The hypotheses give the classical
regular-parameter facts and eventual m-fullness for the input ideals. -/
private theorem dao_subadditivity (hparams : ParameterQuotients (R := R))
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (I : ι → Ideal R)
    (hI : ∀ i ∈ s, (I i).radical = maximalIdeal R)
    (h : ∀ i ∈ s, ∃ a, Tail (maximalIdeal R) (MFull e) (I i) a)
    (r : Kind) :
    ∃ hprod : ∃ a, Tail (maximalIdeal R) (property e r) (∏ i ∈ s, I i) a,
      threshold hprod ≤ ∑ i ∈ s.attach, threshold (all_kind_exists e hparams (h i i.prop) r) := by
  classical
  let a (i : ι) : ℕ :=
    if hi : i ∈ s then threshold (all_kind_exists e hparams (h i hi) r) else 0
  have htail : ∀ i ∈ s, Tail (maximalIdeal R) (MFull e) (I i) (a i) := by
    intro i hi
    apply (tail_iff_kind e hparams (I i) (a i) (h i hi) r).mpr
    exact (tail_iff_threshold_le (all_kind_exists e hparams (h i hi) r) _).mpr (by simp [a, hi])
  obtain ⟨_, ht⟩ := tail_product (maximalIdeal.isMaximal R).isPrime
    (fun _ _ => mFull_mul e hparams) s hs I a hI htail
  let hmprod := Exists.intro _ ht
  refine ⟨all_kind_exists e hparams hmprod r, ?_⟩
  have hsum : (∑ i ∈ s.attach, threshold (all_kind_exists e hparams (h i i.prop) r)) =
      ∑ i ∈ s, a i := by
    calc
      _ = ∑ i ∈ s.attach, a i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a, i.prop]
      _ = ∑ i ∈ s, a i := Finset.sum_attach s a
  rw [hsum]
  apply (tail_iff_threshold_le _ _).mp
  exact (tail_iff_kind e hparams _ _ hmprod r).mp ht

end Generic

section Question23

open IsLocalRing

variable [IsRegularLocalRing R] [Infinite (ResidueField R)]

omit [Infinite (ResidueField R)] in
private theorem radical_prod {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (I : ι → Ideal R) (hI : ∀ i ∈ s, (I i).radical = maximalIdeal R) :
    (∏ i ∈ s, I i).radical = maximalIdeal R := by
  exact (tail_product (P := fun _ => True) (maximalIdeal.isMaximal R).isPrime
    (fun _ _ _ _ _ _ => trivial) s hs I (fun _ => 0) hI (fun _ _ _ _ => trivial)).1

private theorem regular_eventual_mFull (hdim : ringKrullDim R = 2) {I : Ideal R}
    (hI : I.radical = maximalIdeal R) :
    ∃ n, Tail (maximalIdeal R) (MFull (cotangentCoordinates hdim)) I n := by
  let := isDomain_of_regularLocal hdim
  exact eventual_mFull (cotangentCoordinates hdim) (parameterQuotients_of_regularLocal hdim) hI

private theorem regular_eventual (hdim : ringKrullDim R = 2) (r : Kind) {I : Ideal R}
    (hI : I.radical = maximalIdeal R) :
    ∃ n, Tail (maximalIdeal R) (property (cotangentCoordinates hdim) r) I n := by
  let := isDomain_of_regularLocal hdim
  exact all_kind_exists _ (parameterQuotients_of_regularLocal hdim)
    (regular_eventual_mFull hdim hI) r

/-- The least exponent from which every shift of the primary ideal has the specified fullness. -/
noncomputable def daoNumber (hdim : ringKrullDim R = 2) (r : Kind) (I : Ideal R)
    (hI : I.radical = maximalIdeal R) : ℕ :=
  threshold (regular_eventual hdim r hI)

/-- Miranda-Neto–Queiroz–Trajano, arXiv:2612.03737v1, Question 2.3. -/
theorem question23 (hdim : ringKrullDim R = 2) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (I : ι → Ideal R)
    (hI : ∀ i ∈ s, (I i).radical = maximalIdeal R)
    (r : Kind) :
    daoNumber hdim r (∏ i ∈ s, I i) (radical_prod s hs I hI) ≤
      ∑ i ∈ s.attach, daoNumber hdim r (I i) (hI i i.prop) := by
  let := isDomain_of_regularLocal hdim
  obtain ⟨_, h⟩ := dao_subadditivity (cotangentCoordinates hdim)
    (parameterQuotients_of_regularLocal hdim) s hs I hI
    (fun i hi => regular_eventual_mFull hdim (hI i hi)) r
  exact h

end Question23

end DaoSubadditivity
