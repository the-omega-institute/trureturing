/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over Z/l^k the scale law at powers of l means a monomial times an l^(k-1)-th power. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimeField
import Mathlib.NumberTheory.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# The scale law for linear rules over `ℤ / l^k` and `ℤ / n`

The rings `ℤ / l^k` with `k ≥ 2` have zero divisors, and the coefficient criterion for fields no
longer applies. Multiplication by a Laurent polynomial `p` over them behaves as follows.

* `scaleLaw_linearRule_zmod_iff_power`: for `b = l^e` with `e ≥ 1`, the scale law holds if and only
  if `p = x^a g^(l^(k-1))` for some `a` and `g`; the case `p = 0` is `g = 0`. The proof lifts the
  power one step at a time. Differentiating the equation shows that the root of the previous step
  is, modulo `l`, a monomial times a polynomial in the `l`-th powers of the variables.
* `scaleLaw_linearRule_zmod_iff_monomial`: when `b ≥ 2` is not a power of `l`, the scale law holds
  if and only if `p = 0` or `p = c x^v` with `c^(b-1) = 1`.
* `scaleLaw_linearRule_zmod_iff_primePow`: over `ℤ / n` the law is the conjunction of the laws over
  the prime power components.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
open AddMonoidAlgebra

variable {ι : Type*}

section Generic

variable {R G : Type*} [CommRing R] [AddCommGroup G]

private theorem dilate_dilate (b c : ℕ) (p : R[G]) :
    dilate R G b (dilate R G c p) = dilate R G (c * b) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single u c' => rw [dilate_single, dilate_single, dilate_single, mul_nsmul]

/-- Coefficientwise reduction modulo `n`. -/
private noncomputable abbrev red (G : Type*) [AddCommGroup G] (n : ℕ) : ℤ[G] →+* (ZMod n)[G] :=
  mapRingHom G (Int.castRingHom (ZMod n))

private theorem red_surjective (n : ℕ) : Function.Surjective (red G n) :=
  map_surjective _ (ZMod.intCast_surjective)

private theorem coeff_natCast_mul (n : ℕ) (q : ℤ[G]) (v : G) :
    ((n : ℤ[G]) * q).coeff v = n * q.coeff v := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  rfl

private theorem natCast_dvd_iff {n : ℕ} {p : ℤ[G]} :
    (n : ℤ[G]) ∣ p ↔ ∀ v, (n : ℤ) ∣ p.coeff v := by
  constructor
  · rintro ⟨q, rfl⟩ v
    exact ⟨_, coeff_natCast_mul n q v⟩
  · intro h
    refine ⟨ofCoeff (p.coeff.mapRange (· / (n : ℤ)) (by simp)), ?_⟩
    ext v
    rw [coeff_natCast_mul]
    exact (Int.mul_ediv_cancel' (h v)).symm

private theorem dvd_cancel {a b : ℕ} (ha : a ≠ 0) {y : ℤ[G]}
    (h : ((a * b : ℕ) : ℤ[G]) ∣ (a : ℤ[G]) * y) : (b : ℤ[G]) ∣ y := by
  rw [natCast_dvd_iff] at h ⊢
  intro v
  have h1 := h v
  rw [coeff_natCast_mul, Nat.cast_mul] at h1
  exact (mul_dvd_mul_iff_left (by exact_mod_cast ha)).1 h1

private theorem red_eq_zero_iff {n : ℕ} {p : ℤ[G]} : red G n p = 0 ↔ (n : ℤ[G]) ∣ p := by
  rw [natCast_dvd_iff]
  constructor
  · intro h v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun q : (ZMod n)[G] => q.coeff v) h
  · intro h
    ext v
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h v)

private theorem red_eq_iff {n : ℕ} {p q : ℤ[G]} : red G n p = red G n q ↔ (n : ℤ[G]) ∣ p - q := by
  rw [← red_eq_zero_iff, map_sub, sub_eq_zero]

private theorem map_dilate {S : Type*} [CommRing S] (f : R →+* S) (b : ℕ) (p : R[G]) :
    mapRingHom G f (dilate R G b p) = dilate S G b (mapRingHom G f p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single u c => rw [dilate_single, mapRingHom_single, mapRingHom_single, dilate_single]

private theorem dvd_of_dvd_dilate [HasUniqueDiv G] {n b : ℕ} (hb : b ≠ 0) {p : ℤ[G]}
    (h : (n : ℤ[G]) ∣ dilate ℤ G b p) : (n : ℤ[G]) ∣ p := by
  rw [natCast_dvd_iff] at h ⊢
  intro v
  rw [← coeff_dilate_nsmul (nsmul_right_injective hb)]
  exact h _

private theorem dvd_dilate {n b : ℕ} {p : ℤ[G]} (h : (n : ℤ[G]) ∣ p) :
    (n : ℤ[G]) ∣ dilate ℤ G b p := by
  have := map_dvd (dilate ℤ G b) h
  rwa [map_natCast] at this

private theorem dilate_one (p : R[G]) : dilate R G 1 p = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | single u c => rw [dilate_single, one_nsmul]

private theorem dvd_iterate {n b : ℕ} {p : ℤ[G]} (h : (n : ℤ[G]) ∣ p ^ b - dilate ℤ G b p)
    (j : ℕ) : (n : ℤ[G]) ∣ p ^ b ^ j - dilate ℤ G (b ^ j) p := by
  induction j with
  | zero => simp [dilate_one]
  | succ j ih =>
    have h1 := ih.trans (sub_dvd_pow_sub_pow (p ^ b ^ j) (dilate ℤ G (b ^ j) p) b)
    have h2 := dvd_dilate (b := b ^ j) h
    have h3 := dvd_add h1 h2
    rwa [map_sub, map_pow, dilate_dilate, sub_add_sub_cancel, ← pow_mul, ← pow_succ,
      ← pow_succ'] at h3

/-- Two solutions modulo `l^m` that agree modulo `l` agree modulo `l^m`. -/
private theorem dvd_sub_of_solutions [HasUniqueDiv G] {l e m : ℕ} (hl : l ≠ 0) (he : e ≠ 0)
    {p q : ℤ[G]} (hp : ((l ^ m : ℕ) : ℤ[G]) ∣ p ^ l ^ e - dilate ℤ G (l ^ e) p)
    (hq : ((l ^ m : ℕ) : ℤ[G]) ∣ q ^ l ^ e - dilate ℤ G (l ^ e) q) (h : (l : ℤ[G]) ∣ p - q) :
    ((l ^ m : ℕ) : ℤ[G]) ∣ p - q := by
  have h1 := dvd_sub_pow_of_dvd_sub h (e * m)
  have h2 : ((l ^ m : ℕ) : ℤ[G]) ∣ (l : ℤ[G]) ^ (e * m + 1) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ (by nlinarith [Nat.one_le_iff_ne_zero.2 he])
  have h3 := h2.trans h1
  rw [pow_mul] at h3
  have h4 := dvd_iterate hp m
  have h5 := dvd_iterate hq m
  refine dvd_of_dvd_dilate (b := (l ^ e) ^ m) (pow_ne_zero _ (pow_ne_zero _ hl)) ?_
  rw [map_sub]
  have h6 := dvd_add (dvd_sub h3 h4) h5
  convert h6 using 1
  ring

variable (R) in
/-- The derivation `x^v ↦ χ(v) x^v` for an additive character `χ`. -/
private noncomputable def der (χ : G →+ ℤ) : R[G] →+ R[G] :=
  (Finsupp.liftAddHom fun v => (singleAddHom v).comp (AddMonoidHom.mulLeft ((χ v : ℤ) : R))).comp
    (coeffAddEquiv : R[G] ≃+ (G →₀ R)).toAddMonoidHom

private theorem der_single (χ : G →+ ℤ) (v : G) (c : R) :
    der R χ (single v c) = single v (χ v * c) := by
  simp [der, singleAddHom]

private theorem coeff_der (χ : G →+ ℤ) (p : R[G]) (v : G) :
    (der R χ p).coeff v = χ v * p.coeff v := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx,
      hy, mul_add]
  | single u c =>
    rw [der_single, coeff_single, coeff_single]
    by_cases h : v = u
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, mul_zero]

private theorem der_mul (χ : G →+ ℤ) (p q : R[G]) :
    der R χ (p * q) = der R χ p * q + p * der R χ q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]; ring
  | single u c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]; ring
    | single w d =>
      rw [single_mul_single, der_single, der_single, der_single, single_mul_single,
        single_mul_single, ← single_add]
      congr 1
      rw [map_add]
      push_cast
      ring

private theorem der_pow (χ : G →+ ℤ) (p : R[G]) (n : ℕ) :
    der R χ (p ^ (n + 1)) = ((n + 1 : ℕ) : R[G]) * (p ^ n * der R χ p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, der_mul, ih]
    push_cast
    ring

private theorem der_natCast_mul (χ : G →+ ℤ) (n : ℕ) (p : R[G]) :
    der R χ ((n : R[G]) * p) = n * der R χ p := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private theorem der_dilate (χ : G →+ ℤ) (b : ℕ) (p : R[G]) :
    der R χ (dilate R G b p) = (b : R[G]) * dilate R G b (der R χ p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]; ring
  | single u c =>
    rw [dilate_single, der_single, der_single, dilate_single, ← nsmul_eq_mul, smul_single]
    congr 1
    rw [map_nsmul]
    simp [mul_assoc]

private theorem red_der (χ : G →+ ℤ) (n : ℕ) (p : ℤ[G]) :
    red G n (der ℤ χ p) = der (ZMod n) χ (red G n p) := by
  ext v
  rw [coeff_mapRingHom, coeff_der, coeff_der, coeff_mapRingHom]
  simp

end Generic

section Lattice

/-- Over `ℤ / l` the power `p^(l^e)` is `p(x^(l^e))`. -/
private theorem frobenius {l : ℕ} [Fact l.Prime] (e : ℕ) (p : (ZMod l)[ι → ℤ]) :
    p ^ l ^ e = dilate (ZMod l) (ι → ℤ) (l ^ e) p :=
  (scaleLaw_linearRule_iff (pow_pos (Fact.out : l.Prime).pos e) p).1
    ((scaleLaw_linearRule_iff_coeff l e p).2 fun _ => ZMod.pow_card_pow _)

/-- Frobenius on integral Laurent polynomials. -/
private theorem dvd_frobenius (l : ℕ) [Fact l.Prime] (e : ℕ) (g : ℤ[ι → ℤ]) :
    (l : ℤ[ι → ℤ]) ∣ g ^ l ^ e - dilate ℤ (ι → ℤ) (l ^ e) g := by
  rw [← red_eq_iff, map_pow, map_dilate, frobenius]

private theorem dvd_solution (l : ℕ) [Fact l.Prime] (e k : ℕ) (a : ι → ℤ)
    (g : ℤ[ι → ℤ]) :
    ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ (single a 1 * g ^ l ^ k) ^ l ^ e -
      dilate ℤ (ι → ℤ) (l ^ e) (single a 1 * g ^ l ^ k) := by
  have h1 := dvd_sub_pow_of_dvd_sub (dvd_frobenius l e g) k
  rw [Nat.cast_pow]
  have h2 := h1.mul_left (single (l ^ e • a) 1)
  convert h2 using 1
  rw [map_mul, map_pow, dilate_single, mul_pow, AddMonoidAlgebra.single_pow, one_pow]
  ring

/-- If `S^l T = S T^l` for `T = D S`, then `D S = c S`: the character is constant modulo `l` on
the support of `S`. -/
private theorem der_eq_const {l : ℕ} [Fact l.Prime] (χ : (ι → ℤ) →+ ℤ) {S : (ZMod l)[ι → ℤ]}
    (h : S ^ l * der _ χ S = S * der _ χ S ^ l) :
    ∃ c : ZMod l, ∀ v, S.coeff v ≠ 0 → (χ v : ZMod l) = c := by
  by_cases hS : S = 0
  · exact ⟨0, fun v hv => absurd (by rw [hS]; rfl) hv⟩
  have : CharP (FractionRing (ZMod l)[ι → ℤ]) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (FractionRing (ZMod l)[ι → ℤ])).injective l
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap (ZMod l)[ι → ℤ] (FractionRing (ZMod l)[ι → ℤ]) := ⟨_, rfl⟩
  have hinj : Function.Injective A := hA ▸ IsFractionRing.injective _ _
  have hS' : A S ≠ 0 := fun h0 => hS (hinj (h0.trans (map_zero A).symm))
  -- the quotient `D S / S` is fixed by the Frobenius, hence lies in the prime field
  have h1 : (A (der _ χ S) / A S) ^ l = A (der _ χ S) / A S := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hS') hS']
    simpa only [map_mul, map_pow, mul_comm] using (congrArg A h).symm
  have h2 := (Subfield.mem_bot_iff_pow_eq_self _ l).2 h1
  rw [Subfield.bot_eq_of_zmod_algebra l] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, fun v hv => ?_⟩
  have h3 : der _ χ S = single 0 c * S := by
    apply hinj
    rw [map_mul, ← div_eq_iff hS', ← hc,
      IsScalarTower.algebraMap_apply (ZMod l) (ZMod l)[ι → ℤ], hA]
    rfl
  have h4 := congrArg (fun q : (ZMod l)[ι → ℤ] => q.coeff v) h3
  simp only [coeff_der, coeff_single_zero_mul] at h4
  exact mul_right_cancel₀ hv h4

/-- If all coordinate derivations act on `S` as constants, `S` is a monomial times a polynomial in
the `l`-th powers. -/
private theorem exists_dilate_of_const {l : ℕ} [Fact l.Prime] {S : (ZMod l)[ι → ℤ]}
    (h : ∀ i, ∃ c : ZMod l, ∀ v, S.coeff v ≠ 0 → ((v i : ℤ) : ZMod l) = c) :
    ∃ a H, S = single a 1 * dilate _ (ι → ℤ) l H := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  by_cases hS : S = 0
  · exact ⟨0, 0, by rw [hS, map_zero, mul_zero]⟩
  obtain ⟨a, ha⟩ : ∃ a, S.coeff a ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hS (by ext v; exact hno v)
  have hinj : Function.Injective fun v : ι → ℤ => l • v := nsmul_right_injective hl
  refine ⟨a, comapDomain _ hinj (single (-a) 1 * S), ?_⟩
  have h1 : dilate _ (ι → ℤ) l (comapDomain _ hinj (single (-a) 1 * S)) = single (-a) 1 * S := by
    refine mapDomain_comapDomain ?_ hinj
    intro v hv
    have h2 : S.coeff (a + v) ≠ 0 := by
      have := Finsupp.mem_support_iff.1 hv
      rw [coeff_single_mul_apply, neg_neg, one_mul] at this
      exact this
    have h3 : ∀ i, (l : ℤ) ∣ v i := by
      intro i
      obtain ⟨c, hc⟩ := h i
      have h4 := (hc _ h2).trans (hc _ ha).symm
      rw [Pi.add_apply, Int.cast_add, add_eq_left] at h4
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    choose w hw using h3
    refine ⟨w, funext fun i => ?_⟩
    rw [hw i]
    exact nsmul_eq_mul l (w i)
  rw [h1, ← mul_assoc, single_mul_single, add_neg_cancel, one_mul, ← one_def, one_mul]

/-- The key step: if `P ≡ g^(l^k)` modulo `l^(k+1)` and `P` solves the equation at scale `l` modulo
`l^(k+2)`, then `g` is, modulo `l`, a monomial times a polynomial in the `l`-th powers. -/
private theorem root_step {l : ℕ} [Fact l.Prime] {k : ℕ} {P g : ℤ[ι → ℤ]}
    (hP : ((l ^ (k + 2) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ l - dilate ℤ (ι → ℤ) l P)
    (hg : ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P - g ^ l ^ k) :
    ∃ a H, red (ι → ℤ) l g = single a 1 * dilate _ (ι → ℤ) l H := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨N, hN⟩ : ∃ N, l ^ k = N + 1 :=
    ⟨l ^ k - 1, by have := pow_pos (show 0 < l by omega) k; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  apply exists_dilate_of_const
  intro i
  set χ : (ι → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i with hχ
  refine der_eq_const χ (S := red (ι → ℤ) l g) ?_
  -- the congruence obtained by differentiating
  have key : (l : ℤ[ι → ℤ]) ∣ P ^ m * (g ^ N * der ℤ χ g) -
      dilate ℤ (ι → ℤ) l (g ^ N * der ℤ χ g) := by
    obtain ⟨z, hz⟩ := hP
    obtain ⟨s, hs⟩ := hg
    have h1 : der ℤ χ P = ((l ^ k : ℕ) : ℤ[ι → ℤ]) * (g ^ N * der ℤ χ g) +
        ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) * der ℤ χ s := by
      rw [sub_eq_iff_eq_add'.1 hs, map_add, der_natCast_mul, hN, der_pow]
    have h2 : (l : ℤ[ι → ℤ]) * (P ^ m * der ℤ χ P) - l * dilate ℤ (ι → ℤ) l (der ℤ χ P) =
        ((l ^ (k + 2) : ℕ) : ℤ[ι → ℤ]) * der ℤ χ z := by
      rw [← der_natCast_mul, ← hz, map_sub, der_dilate]
      congr 1
      conv_rhs => rw [hm, der_pow]
      rw [← hm]
    refine dvd_cancel (a := l ^ (k + 1)) (pow_ne_zero _ hl)
      ⟨der ℤ χ z - (P ^ m * der ℤ χ s - dilate ℤ (ι → ℤ) l (der ℤ χ s)), ?_⟩
    rw [h1, map_add, map_mul (dilate ℤ (ι → ℤ) l), map_mul (dilate ℤ (ι → ℤ) l) _ (der ℤ χ s),
      map_natCast, map_natCast] at h2
    push_cast at h2 ⊢
    linear_combination h2
  have hPg : red (ι → ℤ) l P = red (ι → ℤ) l g ^ (N + 1) := by
    rw [← hN, ← map_pow, red_eq_iff]
    refine dvd_trans ?_ hg
    rw [Nat.cast_pow]
    exact dvd_pow_self _ (Nat.succ_ne_zero k)
  have hfrob : ∀ p : (ZMod l)[ι → ℤ], dilate _ (ι → ℤ) l p = p ^ l := fun p => by
    simpa using (frobenius 1 p).symm
  rw [← red_eq_iff, map_dilate, map_mul, map_mul, map_pow, map_pow, red_der, hPg, map_mul,
    hfrob, hfrob] at key
  by_cases hS : red (ι → ℤ) l g = 0
  · simp [hS]
  · have h3 : (red (ι → ℤ) l g) ^ (N * l) ≠ 0 := pow_ne_zero _ hS
    refine mul_left_cancel₀ h3 ?_
    have h4 := congrArg (red (ι → ℤ) l g * ·) key
    have e1 : red (ι → ℤ) l g * ((red (ι → ℤ) l g ^ (N + 1)) ^ m *
        (red (ι → ℤ) l g ^ N * der (ZMod l) χ (red (ι → ℤ) l g))) =
        red (ι → ℤ) l g ^ (N * l) * (red (ι → ℤ) l g ^ l * der (ZMod l) χ (red (ι → ℤ) l g)) := by
      rw [hm]; ring
    rw [e1] at h4
    rw [h4, ← pow_mul]
    ring

private theorem exists_root {l : ℕ} [Fact l.Prime] (k : ℕ) : ∀ P : ℤ[ι → ℤ],
    ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ l - dilate ℤ (ι → ℤ) l P →
      ∃ a g, ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P - single a 1 * g ^ l ^ k := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  induction k with
  | zero =>
    intro P _
    refine ⟨0, P, ?_⟩
    rw [← one_def]
    simp
  | succ k ih =>
    intro P hP
    obtain ⟨a, g, hg⟩ := ih P (dvd_trans (by
      rw [Nat.cast_pow, Nat.cast_pow]; exact pow_dvd_pow _ (by omega)) hP)
    have hinv : ∀ x : ℤ[ι → ℤ], single a 1 * (single (-a) 1 * x) = x := by
      intro x
      rw [← mul_assoc, single_mul_single, add_neg_cancel, one_mul, ← one_def, one_mul]
    have hinv' : ∀ x : ℤ[ι → ℤ], single (-a) 1 * (single a 1 * x) = x := by
      intro x
      rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul, ← one_def, one_mul]
    set P' : ℤ[ι → ℤ] := single (-a) 1 * P with hP'
    have h1 : ((l ^ (k + 2) : ℕ) : ℤ[ι → ℤ]) ∣ P' ^ l - dilate ℤ (ι → ℤ) l P' := by
      rw [hP', mul_pow, map_mul, dilate_single, AddMonoidAlgebra.single_pow, one_pow, ← mul_sub]
      exact hP.mul_left _
    have h2 : ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P' - g ^ l ^ k := by
      have := hg.mul_left (single (-a) 1)
      rwa [mul_sub, hinv'] at this
    obtain ⟨a', H, hH⟩ := root_step h1 h2
    obtain ⟨h, rfl⟩ := red_surjective l H
    refine ⟨a + l ^ k • a', h, ?_⟩
    have h3 : (l : ℤ[ι → ℤ]) ∣ P' - single (l ^ k • a') 1 * h ^ l ^ (k + 1) := by
      rw [← red_eq_iff]
      have h4 : red (ι → ℤ) l P' = red (ι → ℤ) l (g ^ l ^ k) := by
        rw [red_eq_iff]
        refine dvd_trans ?_ h2
        rw [Nat.cast_pow]
        exact dvd_pow_self _ (Nat.succ_ne_zero k)
      have h5 : dilate _ (ι → ℤ) l (red (ι → ℤ) l h) = red (ι → ℤ) l h ^ l := by
        rw [← map_dilate, ← map_pow, eq_comm, red_eq_iff]
        simpa using dvd_frobenius l 1 h
      rw [h4, map_pow, hH, h5, map_mul, map_pow, mapRingHom_single, mul_pow,
        AddMonoidAlgebra.single_pow, one_pow, ← pow_mul, ← pow_succ', map_one]
    have h6 := dvd_solution l 1 (k + 1) (l ^ k • a') h
    rw [pow_one] at h6
    have h7 := dvd_sub_of_solutions (e := 1) (m := k + 2) hl one_ne_zero
      (by rw [pow_one]; exact h1) (by rw [pow_one]; exact h6) h3
    have h8 := h7.mul_left (single a 1)
    rwa [mul_sub, hinv, ← mul_assoc, single_mul_single, one_mul] at h8

/-- **Linear rules over `ℤ / l^k` at powers of `l`.** Let `l` be prime and `e ≥ 1`.
Multiplication by `p` satisfies the scale law at `l^e` if and only if `p` is a monomial `x^a` times
the `l^(k-1)`-th power of some Laurent polynomial. (The zero polynomial is the case `g = 0`.) -/
theorem scaleLaw_linearRule_zmod_iff_power (l : ℕ) [Fact l.Prime] {k e : ℕ}
    (he : e ≠ 0) (p : (ZMod (l ^ k))[ι → ℤ]) :
    ScaleLaw (linearRule p) (l ^ e) ↔ ∃ a g, p = single a 1 * g ^ l ^ (k - 1) := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  rcases k with _ | k
  · have : Subsingleton (ZMod (l ^ 0)) := by
      rw [pow_zero]
      infer_instance
    refine ⟨fun _ => ⟨0, p, ?_⟩, fun _ x => funext fun v => Subsingleton.elim _ _⟩
    ext v
    exact Subsingleton.elim _ _
  rw [Nat.add_sub_cancel, scaleLaw_linearRule_iff (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl))]
  constructor
  · obtain ⟨P, rfl⟩ := red_surjective (l ^ (k + 1)) p
    intro h
    rw [← map_pow, ← map_dilate, red_eq_iff] at h
    have h1 : ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ l - dilate ℤ (ι → ℤ) l P := by
      refine dvd_sub_of_solutions hl he ?_ ?_ (by simpa using dvd_frobenius l 1 P)
      · rw [← pow_mul, mul_comm, pow_mul, map_pow]
        exact h.trans (sub_dvd_pow_sub_pow _ _ l)
      · rw [dilate_dilate, mul_comm, ← dilate_dilate, ← map_pow, ← map_sub]
        exact dvd_dilate h
    obtain ⟨a, g, hg⟩ := exists_root k P h1
    refine ⟨a, red (ι → ℤ) _ g, ?_⟩
    rw [red_eq_iff.2 hg, map_mul, map_pow, mapRingHom_single, map_one]
  · rintro ⟨a, G, rfl⟩
    obtain ⟨g, rfl⟩ := red_surjective (l ^ (k + 1)) G
    have h1 := dvd_solution l e k a g
    rw [← red_eq_iff, map_dilate, map_pow, map_mul, map_pow, mapRingHom_single, map_one] at h1
    exact h1

end Lattice

section Monomial

private theorem monomial_step {l : ℕ} [Fact l.Prime] {b s : ℕ} (hb : 2 ≤ b) (hs : s ≠ 0)
    {P : ℤ[ι → ℤ]} {v : ι → ℤ}
    (hP : ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ b - dilate ℤ (ι → ℤ) b P)
    (h : ((l ^ s : ℕ) : ℤ[ι → ℤ]) ∣ P - single v (P.coeff v)) :
    ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P - single v (P.coeff v) := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hls : l ^ s ≠ 0 := pow_ne_zero _ hl
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = P.coeff v := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  obtain ⟨r, hr⟩ := h
  have hPr : P = single v c + ((l ^ s : ℕ) : ℤ[ι → ℤ]) * r := by rw [← hr, add_sub_cancel]
  have hrv : r.coeff v = 0 := by
    have h1 := congrArg (fun q : ℤ[ι → ℤ] => q.coeff v) hr
    simp only [coeff_natCast_mul, coeff_sub, Finsupp.sub_apply, coeff_single,
      Finsupp.single_eq_same, ← hc, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hls)
  -- the terms of `P^b - P(x^b)` modulo `l^(s+1)`
  obtain ⟨κ, hκ⟩ := Polynomial.powAddExpansion (single v c) (((l ^ s : ℕ) : ℤ[ι → ℤ]) * r) (a + 1)
  obtain ⟨E, hE⟩ : ∃ E : ℤ[ι → ℤ], E = ((a + 1 : ℕ) : ℤ[ι → ℤ]) * (single (a • v) (c ^ a) * r) -
    dilate ℤ (ι → ℤ) (a + 1) r := ⟨_, rfl⟩
  have hmain : ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣
      single ((a + 1) • v) (c ^ (a + 1) - c) + ((l ^ s : ℕ) : ℤ[ι → ℤ]) * E := by
    have h1 : P ^ (a + 1) - dilate ℤ (ι → ℤ) (a + 1) P = (single ((a + 1) • v) (c ^ (a + 1) - c) +
        ((l ^ s : ℕ) : ℤ[ι → ℤ]) * E) + κ * (((l ^ s : ℕ) : ℤ[ι → ℤ]) * r) ^ 2 := by
      rw [hPr, hκ, map_add, map_mul, map_natCast, dilate_single, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_pow, Nat.add_sub_cancel, hE, single_sub]
      ring
    have h2 : ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ κ * (((l ^ s : ℕ) : ℤ[ι → ℤ]) * r) ^ 2 := by
      refine Dvd.dvd.mul_left ?_ κ
      rw [mul_pow]
      refine Dvd.dvd.mul_right ?_ _
      rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow _ (by omega)
    rw [h1] at hP
    exact (dvd_add_left h2).1 hP
  have hEv : E.coeff ((a + 1) • v) = 0 := by
    rw [hE, coeff_sub, Finsupp.sub_apply, coeff_natCast_mul,
      coeff_dilate_nsmul (nsmul_right_injective (by omega)), succ_nsmul, coeff_single_mul_add, hrv]
    simp
  have hc1 : ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ single ((a + 1) • v) (c ^ (a + 1) - c) := by
    have h1 := natCast_dvd_iff.1 hmain ((a + 1) • v)
    rw [coeff_add, Finsupp.add_apply, coeff_natCast_mul, hEv, mul_zero, add_zero, coeff_single,
      Finsupp.single_eq_same] at h1
    refine natCast_dvd_iff.2 fun u => ?_
    by_cases hu : u = (a + 1) • v
    · rw [hu, coeff_single, Finsupp.single_eq_same]
      exact h1
    · rw [coeff_single, Finsupp.single_eq_of_ne hu]
      exact dvd_zero _
  have hlE : (l : ℤ[ι → ℤ]) ∣ E := by
    refine dvd_cancel hls ?_
    rw [← pow_succ]
    exact (dvd_add_right hc1).1 hmain
  have hlr : (l : ℤ[ι → ℤ]) ∣ r := by
    rw [← red_eq_zero_iff] at hlE ⊢
    rw [hE, map_sub, sub_eq_zero, map_mul, map_mul, map_natCast, mapRingHom_single,
      map_dilate, ← nsmul_eq_mul, ← smul_mul_assoc, smul_single] at hlE
    have hv0 : (red (ι → ℤ) l r).coeff v = 0 := by rw [coeff_mapRingHom, hrv, map_zero]
    generalize (a + 1) • (Int.castRingHom (ZMod l)) (c ^ a) = β at hlE
    generalize red (ι → ℤ) l r = ρ at hlE hv0 ⊢
    by_contra hne
    -- with `u` the support of `ρ` contains `(a + 1) u - a v`, which is farther from `v`
    have hstep : ∀ u, ρ.coeff u ≠ 0 → ρ.coeff ((a + 1) • u - a • v) ≠ 0 := by
      intro u hu h1
      apply hu
      have h2 := congrArg (fun q : (ZMod l)[ι → ℤ] => q.coeff ((a + 1) • u)) hlE
      simp only [coeff_single_mul_apply,
        coeff_dilate_nsmul (nsmul_right_injective (Nat.succ_ne_zero a))] at h2
      rw [← h2, neg_add_eq_sub, h1, mul_zero]
    obtain ⟨u₀, hu₀⟩ : ∃ u, ρ.coeff u ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hne (by ext u; exact hno u)
    obtain ⟨i, hi⟩ : ∃ i, u₀ i ≠ v i := by
      by_contra hno
      push Not at hno
      exact hu₀ (funext hno ▸ hv0)
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image ρ.coeff.support (fun u => |u i - v i|)
      ⟨u₀, Finsupp.mem_support_iff.2 hu₀⟩
    have h1 := hmax _ (Finsupp.mem_support_iff.2 (hstep u (Finsupp.mem_support_iff.1 hu)))
    have h2 : 0 < |u i - v i| :=
      (abs_pos.2 (sub_ne_zero.2 hi)).trans_le (hmax _ (Finsupp.mem_support_iff.2 hu₀))
    have h3 : ((a + 1) • u - a • v) i - v i = ((a : ℤ) + 1) * (u i - v i) := by
      change (a + 1) • u i - a • v i - v i = _
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have ha : (1 : ℤ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    simp only [h3, abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ (a : ℤ) + 1)] at h1
    nlinarith
  obtain ⟨r', rfl⟩ := hlr
  refine ⟨r', ?_⟩
  rw [hr]
  push_cast
  ring

private theorem monomial_mod_primePow {l : ℕ} [Fact l.Prime] {b : ℕ} (hb : 2 ≤ b)
    (hbl : ∀ e, b ≠ l ^ e) (k : ℕ) {P : ℤ[ι → ℤ]}
    (hP : ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ b - dilate ℤ (ι → ℤ) b P) :
    ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ∨ ∃ v, ¬ (l : ℤ) ∣ P.coeff v ∧
      ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P - single v (P.coeff v) := by
  have hweak : ∀ s ≤ k, ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ b - dilate ℤ (ι → ℤ) b P := by
    intro s hs
    refine dvd_trans ?_ hP
    rw [Nat.cast_pow, Nat.cast_pow]
    exact pow_dvd_pow _ (by omega)
  have h1 := hweak 0 (Nat.zero_le k)
  rw [zero_add, pow_one, ← red_eq_iff, map_pow, map_dilate] at h1
  obtain ⟨v, c, hv⟩ : ∃ v c, red (ι → ℤ) l P = single v c := by
    rcases (scaleLaw_linearRule_iff_monomial hb (by rwa [ZMod.ringChar_zmod_n]) _).1
      ((scaleLaw_linearRule_iff (by omega) _).2 h1) with h2 | ⟨v, c, -, h2⟩
    · exact ⟨0, 0, by rw [h2, single_zero]⟩
    · exact ⟨v, c, h2⟩
  have hcv : ((P.coeff v : ℤ) : ZMod l) = c := by
    simpa using congrArg (fun q : (ZMod l)[ι → ℤ] => q.coeff v) hv
  by_cases hc : c = 0
  · left
    rw [hc, single_zero, red_eq_zero_iff] at hv
    have h2 : ((l ^ (k + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P ^ b ^ (k + 1) := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow _ (Nat.lt_pow_self (by omega)).le).trans (pow_dvd_pow_of_dvd hv _)
    exact dvd_of_dvd_dilate (pow_ne_zero _ (by omega))
      ((dvd_sub_right h2).1 (dvd_iterate hP (k + 1)))
  · refine Or.inr ⟨v, ?_, ?_⟩
    · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcv]
    · have h3 : ∀ s ≤ k, ((l ^ (s + 1) : ℕ) : ℤ[ι → ℤ]) ∣ P - single v (P.coeff v) := by
        intro s
        induction s with
        | zero =>
          intro _
          rw [zero_add, pow_one, ← red_eq_iff, mapRingHom_single, hv]
          exact congrArg _ hcv.symm
        | succ s ih =>
          exact fun hs => monomial_step hb (Nat.succ_ne_zero s) (hweak _ hs) (ih (by omega))
      exact h3 k le_rfl

/-- **Linear rules over `ℤ / l^k` at the other scales.** Let `l` be prime and let `b ≥ 2` not be a
power of `l`. Multiplication by `p` satisfies the scale law at `b` if and only if `p = 0` or
`p = c x^v` with `c^(b-1) = 1`. -/
theorem scaleLaw_linearRule_zmod_iff_monomial (l : ℕ) [Fact l.Prime] (k : ℕ) {b : ℕ}
    (hb : 2 ≤ b) (hbl : ∀ e, b ≠ l ^ e) (p : (ZMod (l ^ k))[ι → ℤ]) :
    ScaleLaw (linearRule p) b ↔ p = 0 ∨ ∃ v c, c ^ (b - 1) = 1 ∧ p = single v c := by
  rw [scaleLaw_linearRule_iff (by omega)]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · exact pow_eq_dilate_of_monomial (by omega)
  rcases k with _ | k
  · left
    have : Subsingleton (ZMod (l ^ 0)) := by
      rw [pow_zero]
      infer_instance
    ext v
    exact Subsingleton.elim _ _
  obtain ⟨P, rfl⟩ := red_surjective (l ^ (k + 1)) p
  have hP := h
  rw [← map_pow, ← map_dilate, red_eq_iff] at hP
  rcases monomial_mod_primePow hb hbl k hP with h1 | ⟨v, hv, h1⟩
  · exact Or.inl (red_eq_zero_iff.2 h1)
  · right
    rw [← red_eq_iff, mapRingHom_single] at h1
    refine ⟨v, _, ?_, h1⟩
    rw [h1, AddMonoidAlgebra.single_pow, dilate_single] at h
    have h2 := congrArg (fun q : (ZMod (l ^ (k + 1)))[ι → ℤ] => q.coeff (b • v)) h
    simp only [coeff_single, Finsupp.single_eq_same] at h2
    have hunit : IsUnit ((Int.castRingHom (ZMod (l ^ (k + 1)))) (P.coeff v)) := by
      rw [Int.coe_castRingHom, ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
      refine IsCoprime.pow_left ?_
      exact (Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hv
    refine hunit.mul_left_cancel ?_
    rw [← pow_succ', Nat.sub_add_cancel (by omega), h2, mul_one]

/-- **Linear rules over `ℤ / n`.** For `n ≠ 0` the scale law over `ℤ / n` is the conjunction of the
scale laws over the prime power components `ℤ / l^(v_l(n))`. -/
theorem scaleLaw_linearRule_zmod_iff_primePow {n b : ℕ} (hn : n ≠ 0) (hb : 1 ≤ b)
    (p : (ZMod n)[ι → ℤ]) :
    ScaleLaw (linearRule p) b ↔ ∀ l ∈ n.primeFactors, ScaleLaw (linearRule
      (mapRingHom (ι → ℤ) (ZMod.castHom (Nat.ordProj_dvd n l) (ZMod (l ^ n.factorization l))) p))
      b := by
  obtain ⟨P, rfl⟩ := red_surjective n p
  have key : ∀ m : ℕ, red (ι → ℤ) m P ^ b = dilate _ (ι → ℤ) b (red (ι → ℤ) m P) ↔
      ∀ v, (m : ℤ) ∣ (P ^ b - dilate ℤ (ι → ℤ) b P).coeff v := by
    intro m
    rw [← map_pow, ← map_dilate, red_eq_iff, natCast_dvd_iff]
  have hcast : ∀ l, mapRingHom (ι → ℤ)
      (ZMod.castHom (Nat.ordProj_dvd n l) (ZMod (l ^ n.factorization l))) (red (ι → ℤ) n P) =
      red (ι → ℤ) (l ^ n.factorization l) P := by
    intro l
    ext v
    simp
  simp only [hcast, scaleLaw_linearRule_iff hb, key]
  constructor
  · exact fun h l _ v => (Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd n l)).trans (h v)
  · intro h v
    rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro l j hl hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have h1 : l ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hl, (dvd_pow_self l hj0.ne').trans hj, hn⟩
    have h2 := Int.natCast_dvd.1 (h l h1 v)
    exact (pow_dvd_pow l ((hl.pow_dvd_iff_le_factorization hn).1 hj)).trans h2

end Monomial

end D5.S1.Dynamics.Symbolic.BlockInflation.ResidueLinearRules
