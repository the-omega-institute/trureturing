/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/LinearRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Multiplication by p commutes with block inflation by b exactly when p(x)^b = p(x^b). -/

import D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Nat.Multiplicity
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale law for linear rules

Let `R` be a commutative ring. Multiplication by a Laurent polynomial `p = ∑ p_u x^u` with
exponents in `ℤ^ι` is a rule on `R`-valued configurations: `(F f)(v) = ∑ p_u f(v - u)`. The index
type `ι` is arbitrary, finite or infinite.

* `scaleLaw_linearRule_iff`: it satisfies the scale law at `b` if and only if `p(x)^b = p(x^b)`.
* `scaleLaw_linearRule_iff_monomial`: over an integral domain, when `b ≥ 2` is not a power of the
  characteristic, this means `p = 0` or `p = c x^v` with `c^(b-1) = 1`. The proof compares the
  second-largest exponents of `p(x)^b` and of `p(x^b)`.
* `scaleLaw_linearRule_iff_coeff`: over a ring of prime characteristic `l`, for `b = l^e`, it means
  `c^b = c` for every coefficient `c` of `p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open AddMonoidAlgebra

variable {ι R G : Type*} [CommRing R]

/-- Multiplication by the Laurent polynomial `p = ∑ p_u x^u`, acting on all functions on the
lattice by `(F_p f)(v) = ∑ p_u f(v - u)`. -/
noncomputable def linearRule [Sub G] (p : R[G]) (f : G → R) : G → R :=
  fun v => p.coeff.sum fun u c => c * f (v - u)

variable (R G) in
/-- The substitution `p(x) ↦ p(x^b)`, that is `∑ p_u x^u ↦ ∑ p_u x^(b u)`. -/
noncomputable def dilate [AddCommMonoid G] (b : ℕ) : R[G] →+* R[G] :=
  mapDomainRingHom R (nsmulAddMonoidHom b : G →+ G)

/-- The substitution on a single term: `c x^u ↦ c x^(b u)`. -/
@[simp]
theorem dilate_single [AddCommMonoid G] (b : ℕ) (u : G) (c : R) :
    dilate R G b (single u c) = single (b • u) c := by
  simp [dilate]

private theorem dilate_injective [AddCommMonoid G] [HasUniqueDiv G] {b : ℕ} (hb : b ≠ 0) :
    Function.Injective (dilate R G b) :=
  mapDomain_injective (nsmul_right_injective hb)

/-- If multiplication by `b` is injective on the exponents, then the coefficient of `p(x^b)` at
`b u` is the coefficient of `p` at `u`. -/
theorem coeff_dilate_nsmul [AddCommMonoid G] {b : ℕ} (hb : Function.Injective fun v : G => b • v)
    (p : R[G]) (u : G) : (dilate R G b p).coeff (b • u) = p.coeff u :=
  Finsupp.mapDomain_apply_of_injective (f := fun v : G => b • v) hb _ u

private theorem coeff_dilate_of_ne [AddCommMonoid G] {b : ℕ} (p : R[G]) {u : G}
    (hu : ∀ v : G, b • v ≠ u) : (dilate R G b p).coeff u = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := fun v : G => b • v) _ u
    (by rintro ⟨v, hv⟩; exact hu v hv)

section Action

variable [AddCommGroup G]

private theorem linearRule_add (p q : R[G]) (f : G → R) :
    linearRule (p + q) f = linearRule p f + linearRule q f := by
  funext v
  simp only [linearRule, coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private theorem linearRule_single (u : G) (c : R) (f : G → R) (v : G) :
    linearRule (single u c) f v = c * f (v - u) := by
  simp [linearRule]

private theorem linearRule_zero (f : G → R) : linearRule (0 : R[G]) f = 0 := by
  funext v
  simp [linearRule]

private theorem linearRule_add_right (p : R[G]) (f g : G → R) :
    linearRule p (f + g) = linearRule p f + linearRule p g := by
  funext v
  simp only [linearRule, Pi.add_apply, mul_add]
  exact Finsupp.sum_add

private theorem linearRule_mul (p q : R[G]) (f : G → R) :
    linearRule (p * q) f = linearRule p (linearRule q f) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, linearRule_zero, linearRule_zero]
  | add x y hx hy => rw [add_mul, linearRule_add, linearRule_add, hx, hy]
  | single u c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [mul_zero, linearRule_zero]
      funext v
      rw [linearRule_single]
      simp
    | add x y hx hy =>
      rw [mul_add, linearRule_add, linearRule_add, hx, hy, linearRule_add_right]
    | single w d =>
      funext v
      rw [single_mul_single, linearRule_single, linearRule_single, linearRule_single, sub_sub,
        mul_assoc]

private theorem linearRule_iterate (p : R[G]) (t : ℕ) (f : G → R) :
    (linearRule p)^[t] f = linearRule (p ^ t) f := by
  induction t with
  | zero =>
    funext v
    rw [pow_zero, one_def, linearRule_single]
    simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ', linearRule_mul]

end Action

private theorem inflate_linearRule {b : ℕ} (hb : 1 ≤ b) (p : R[ι → ℤ]) (f : (ι → ℤ) → R) :
    inflate b (linearRule p f) = linearRule (dilate R (ι → ℤ) b p) (inflate b f) := by
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, linearRule_zero, linearRule_zero]; rfl
  | add x y hx hy => rw [map_add, linearRule_add, linearRule_add, ← hx, ← hy]; rfl
  | single u c =>
    funext v
    rw [dilate_single, linearRule_single]
    change linearRule (single u c) f (v / (b : ι → ℤ)) = c * f ((v - b • u) / (b : ι → ℤ))
    rw [linearRule_single]
    congr 2
    funext i
    change v i / (b : ℤ) - u i = (v i - b • u i) / (b : ℤ)
    rw [nsmul_eq_mul, Int.sub_mul_ediv_left _ _ hb0]

private theorem eq_zero_of_linearRule_inflate {b : ℕ} (hb : 1 ≤ b) {r : R[ι → ℤ]}
    (h : ∀ f : (ι → ℤ) → R, linearRule r (inflate b f) = 0) : r = 0 := by
  classical
  by_contra hr
  have hne : r.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hr (coeff_eq_zero.1 h0)
  have hbpos : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨u, hu⟩ := Finset.exists_maximal hne
  have h1 := congrFun (h (Pi.single 0 1)) (u + fun _ => (b : ℤ) - 1)
  rw [linearRule, Finsupp.sum, Finset.sum_eq_single u] at h1
  · refine Finsupp.mem_support_iff.1 hu.prop ?_
    have h2 : (u + (fun _ => (b : ℤ) - 1) - u) / (b : ι → ℤ) = 0 := by
      rw [add_sub_cancel_left]
      funext i
      exact Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ (b : ℤ) - 1 by linarith)
        (show (b : ℤ) - 1 < b by linarith)
    rwa [inflate, h2, Pi.single_eq_same, mul_one] at h1
  · intro w hw hwu
    rw [inflate, Pi.single_eq_of_ne, mul_zero]
    intro h2
    apply hwu
    have h3 : ∀ i, u i ≤ w i := by
      intro i
      have h4 : (u i + ((b : ℤ) - 1) - w i) / (b : ℤ) = 0 := congrFun h2 i
      rw [Int.ediv_eq_iff_of_pos hbpos] at h4
      linarith [h4.2]
    exact (hu.eq_of_le hw h3).symm
  · exact fun hu' => absurd hu.prop hu'

/-- **Linear rules.** Over any commutative ring, multiplication by the Laurent polynomial `p`
satisfies the scale law at `b` if and only if `p(x)^b = p(x^b)`. -/
theorem scaleLaw_linearRule_iff {b : ℕ} (hb : 1 ≤ b) (p : R[ι → ℤ]) :
    ScaleLaw (linearRule p) b ↔ p ^ b = dilate R (ι → ℤ) b p := by
  constructor
  · intro h
    rw [← sub_eq_zero]
    refine eq_zero_of_linearRule_inflate hb fun f => ?_
    have h1 := h f
    rw [linearRule_iterate, inflate_linearRule hb] at h1
    have h2 := linearRule_add (p ^ b - dilate R (ι → ℤ) b p) (dilate R (ι → ℤ) b p) (inflate b f)
    rw [sub_add_cancel, h1] at h2
    simpa using h2
  · intro h f
    rw [linearRule_iterate, inflate_linearRule hb, h]

/-! ### Leading exponents -/

section Leads

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- `p` vanishes above the exponent `z` and has coefficient `a` there. -/
private def Leads (z : G) (a : R) (p : R[G]) : Prop :=
  (∀ u, z < u → p.coeff u = 0) ∧ p.coeff z = a

omit [IsOrderedAddMonoid G] in
private theorem exists_leading {p : R[G]} (hp : p ≠ 0) : ∃ z a, a ≠ 0 ∧ Leads z a p := by
  have hne : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hp (coeff_eq_zero.1 h0)
  refine ⟨p.coeff.support.max' hne, _, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne),
    fun u hu => ?_, rfl⟩
  by_contra h
  exact absurd (Finset.le_max' _ u (Finsupp.mem_support_iff.2 h)) (not_le.2 hu)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem leading_single (z : G) (a : R) : Leads z a (single z a : R[G]) :=
  ⟨fun u hu => by rw [coeff_single, Finsupp.single_eq_of_ne hu.ne'], by
    rw [coeff_single, Finsupp.single_eq_same]⟩

private theorem Leads.mul {z z' : G} {a a' : R} {p q : R[G]} (hp : Leads z a p)
    (hq : Leads z' a' q) : Leads (z + z') (a * a') (p * q) := by
  constructor
  · intro u hu
    rw [coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun h _ => ?_
    rcases le_or_gt h z with hz | hz
    · dsimp only
      rw [hq.1, mul_zero]
      rw [neg_add_eq_sub, lt_sub_iff_add_lt, add_comm]
      exact (add_le_add_left hz z').trans_lt hu
    · dsimp only
      rw [hp.1 h hz, zero_mul]
  · rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single z]
    · rw [neg_add_cancel_left, hp.2, hq.2]
    · intro h _ hne
      rcases lt_or_gt_of_ne hne with hz | hz
      · rw [hq.1, mul_zero]
        rw [neg_add_eq_sub, lt_sub_iff_add_lt, add_comm]
        exact add_lt_add_left hz z'
      · rw [hp.1 h hz, zero_mul]
    · intro hz
      rw [Finsupp.notMem_support_iff.1 hz, zero_mul]

private theorem Leads.pow {z : G} {a : R} {p : R[G]} (hp : Leads z a p) (n : ℕ) :
    Leads (n • z) (a ^ n) (p ^ n) := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, pow_zero, one_def]
    exact leading_single 0 1
  | succ n ih => simpa only [succ_nsmul, pow_succ] using ih.mul hp

omit [IsOrderedAddMonoid G] in
private theorem Leads.add {z z' : G} {a a' : R} {p q : R[G]} (hp : Leads z a p) (hq : Leads z' a' q)
    (h : z' < z) : Leads z a (p + q) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [coeff_add, Finsupp.add_apply, hp.1 u hu, hq.1 u (h.trans hu), add_zero]
  · rw [coeff_add, Finsupp.add_apply, hp.2, hq.1 z h, add_zero]

/-- The second exponent of a power: if `P = c x^V + S` with `S` of top exponent `W < V`, then
`P^m = c^m x^(mV) + S'` with `S'` of top exponent `(m-1) V + W` and top coefficient
`m c^(m-1) s`. -/
private theorem second_leading_pow {V W : G} (hWV : W < V) {c s : R} {S : R[G]} (hS : Leads W s S)
    (n : ℕ) : ∃ S', (single V c + S) ^ (n + 1) = single ((n + 1) • V) (c ^ (n + 1)) + S' ∧
      Leads (n • V + W) ((n + 1 : ℕ) * c ^ n * s) S' := by
  induction n with
  | zero => exact ⟨S, by simp, by simpa using hS⟩
  | succ n ih =>
    obtain ⟨S', h1, h2⟩ := ih
    refine ⟨single ((n + 1) • V) (c ^ (n + 1)) * S + S' * single V c + S' * S, ?_, ?_⟩
    · rw [pow_succ, h1, succ_nsmul _ (n + 1), pow_succ c (n + 1), ← single_mul_single]
      ring
    · have h3 := (leading_single ((n + 1) • V) (c ^ (n + 1))).mul hS
      have h4 := h2.mul (leading_single V c)
      have h5 := h2.mul hS
      have h6 : n • V + W + V = (n + 1) • V + W := by rw [succ_nsmul]; abel
      have h7 : n • V + W + W < (n + 1) • V + W := by
        rw [← h6]
        exact add_lt_add_right hWV _
      rw [h6] at h4
      refine Leads.add ⟨fun u hu => ?_, ?_⟩ h5 h7
      · rw [coeff_add, Finsupp.add_apply, h3.1 u hu, h4.1 u hu, add_zero]
      · rw [coeff_add, Finsupp.add_apply, h3.2, h4.2]
        push_cast
        ring

end Leads

/-! ### Linear rules in characteristic `l` -/

private theorem charP_laurent [AddCommMonoid G] (l : ℕ) [CharP R l] : CharP R[G] l :=
  charP_of_injective_ringHom (f := (singleZeroRingHom : R →+* R[G]))
    (fun a b h => by
      have := congrArg (fun p : R[G] => p.coeff 0) h
      simpa using this) l

/-- In characteristic `l` the power `p^(l^e)` is obtained by raising exponents and coefficients
separately. -/
private theorem pow_char_pow [AddCommMonoid G] (l : ℕ) [Fact l.Prime] [CharP R l] (e : ℕ)
    (p : R[G]) : p ^ l ^ e = dilate R G (l ^ e) (mapRingHom G (iterateFrobenius R l e) p) := by
  have : CharP R[G] l := charP_laurent l
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
  | add x y hx hy => rw [add_pow_char_pow, map_add, map_add, hx, hy]
  | single u c =>
    rw [AddMonoidAlgebra.single_pow, mapRingHom_single, dilate_single, iterateFrobenius_def]

private theorem monomial_of_pow_eq_dilate [IsDomain R] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {b : ℕ} (hb : 2 ≤ b) (hchar : ∀ e, b ≠ ringChar R ^ e) {p : R[G]}
    (h : p ^ b = dilate R G b p) : ∃ v c, p = single v c := by
  obtain rfl | hp := eq_or_ne p 0
  · exact ⟨0, 0, by simp⟩
  obtain ⟨v, c, hc, hv⟩ := exists_leading hp
  refine ⟨v, c, ?_⟩
  by_contra hne
  obtain ⟨w, s, hs, hw⟩ := exists_leading (sub_ne_zero.2 hne)
  have hwv : w < v := by
    by_contra hlt
    rcases eq_or_lt_of_le (not_lt.1 hlt) with rfl | hlt
    · refine hs ?_
      rw [← hw.2, coeff_sub, Finsupp.sub_apply, hv.2]
      simp
    · refine hs ?_
      rw [← hw.2, coeff_sub, Finsupp.sub_apply, hv.1 w hlt]
      simp [hlt.ne]
  -- write `b = q m` with `q` a power of the characteristic and `m ≠ 0` in `R`
  obtain ⟨q, m, hq, hm2, hmR, hbqm, hpq⟩ : ∃ q m : ℕ, q ≠ 0 ∧ 2 ≤ m ∧ (m : R) ≠ 0 ∧ b = q * m ∧
      ∀ x y : R[G], (x + y) ^ q = x ^ q + y ^ q := by
    have := ringChar.charP R
    rcases CharP.char_is_prime_or_zero R (ringChar R) with hl | hl
    · have := Fact.mk hl
      obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := b) (by omega)
        (ringChar R) hl.ne_one
      refine ⟨ringChar R ^ e, m, pow_ne_zero _ hl.ne_zero, ?_, ?_, rfl, fun x y => ?_⟩
      · rcases m with _ | _ | m
        · simp at hm
        · exact absurd (by simp) (hchar e)
        · omega
      · rwa [Ne, CharP.cast_eq_zero_iff R (ringChar R)]
      · have : CharP R[G] (ringChar R) := charP_laurent _
        exact add_pow_char_pow x y _ _
    · refine ⟨1, b, one_ne_zero, hb, ?_, (one_mul b).symm, fun x y => by simp⟩
      rw [Ne, CharP.cast_eq_zero_iff R (ringChar R), hl, zero_dvd_iff]
      omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : p ^ q = single (q • v) (c ^ q) + (p - single v c) ^ q := by
    rw [← AddMonoidAlgebra.single_pow, ← hpq, add_sub_cancel]
  have hWV : q • w < q • v := nsmul_lt_nsmul_right hq hwv
  obtain ⟨S', h2, h3⟩ := second_leading_pow hWV (c := c ^ q) (hw.pow q) n
  rw [← h1, ← pow_mul, ← hbqm, h] at h2
  have hz : n • q • v + q • w < (n + 1) • q • v := by
    rw [succ_nsmul]
    exact add_lt_add_right hWV _
  have h4 : (dilate R G b p).coeff (n • q • v + q • w) ≠ 0 := by
    rw [h2, coeff_add, Finsupp.add_apply, h3.2, coeff_single, Finsupp.single_eq_of_ne hz.ne,
      zero_add]
    exact mul_ne_zero (mul_ne_zero hmR (pow_ne_zero _ (pow_ne_zero _ hc))) (pow_ne_zero _ hs)
  obtain ⟨u, hu⟩ : ∃ u : G, b • u = n • q • v + q • w := by
    by_contra hno
    push Not at hno
    exact h4 (coeff_dilate_of_ne p hno)
  have hbu : b • u = (n + 1) • q • u := by rw [hbqm, mul_nsmul]
  rw [← hu, coeff_dilate_nsmul (nsmul_right_injective (by omega))] at h4
  have huv : u ≤ v := by
    by_contra hlt
    exact h4 (hv.1 u (not_le.1 hlt))
  rcases eq_or_lt_of_le huv with rfl | huv
  · rw [← hu, hbu] at hz
    exact lt_irrefl _ hz
  · have huw : u ≤ w := by
      by_contra hlt
      have h5 := hw.1 u (not_le.1 hlt)
      rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_eq_of_ne huv.ne,
        sub_zero] at h5
      exact h4 h5
    have h6 : b • u ≤ n • q • w + q • w := by
      rw [hbu, succ_nsmul]
      have := nsmul_le_nsmul_right huw q
      exact add_le_add (nsmul_le_nsmul_right this n) this
    rw [hu] at h6
    exact absurd (nsmul_lt_nsmul_right (show n ≠ 0 by omega) hWV)
      (not_lt.2 (le_of_add_le_add_right h6))

/-- Zero and the monomials `c x^v` with `c^(b-1) = 1` satisfy `p(x)^b = p(x^b)`, over every
commutative ring and for every `b ≥ 1`. -/
theorem pow_eq_dilate_of_monomial [AddCommMonoid G] {b : ℕ} (hb : 1 ≤ b) {p : R[G]}
    (h : p = 0 ∨ ∃ v c, c ^ (b - 1) = 1 ∧ p = single v c) : p ^ b = dilate R G b p := by
  rcases h with rfl | ⟨v, c, hc, rfl⟩
  · rw [map_zero, zero_pow (by omega)]
  · rw [AddMonoidAlgebra.single_pow, dilate_single]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ, hc, one_mul]

/-- A linear order on the lattice `ℤ^ι` compatible with addition. -/
private theorem exists_linearOrder_lattice (ι : Type*) :
    ∃ o : LinearOrder (ι → ℤ),
      @IsOrderedAddMonoid (ι → ℤ) inferInstance o.toPartialOrder.toPreorder := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  exact ⟨(inferInstance : LinearOrder (Lex (ι → ℤ))),
    (inferInstance : IsOrderedAddMonoid (Lex (ι → ℤ)))⟩

/-- **Linear rules over a domain, scales foreign to the characteristic.** If `b ≥ 2` is not a power
of the characteristic (in particular in characteristic zero), then multiplication by `p` satisfies
the scale law at `b` if and only if `p = 0` or `p = c x^v` with `c^(b-1) = 1`. -/
theorem scaleLaw_linearRule_iff_monomial [IsDomain R] {b : ℕ} (hb : 2 ≤ b)
    (hchar : ∀ e, b ≠ ringChar R ^ e) (p : R[ι → ℤ]) :
    ScaleLaw (linearRule p) b ↔ p = 0 ∨ ∃ v c, c ^ (b - 1) = 1 ∧ p = single v c := by
  rw [scaleLaw_linearRule_iff (by omega)]
  constructor
  · intro h
    obtain ⟨o, ho⟩ := exists_linearOrder_lattice ι
    obtain ⟨v, c, rfl⟩ := @monomial_of_pow_eq_dilate R (ι → ℤ) _ _ _ o ho b hb hchar p h
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    · refine Or.inr ⟨v, c, ?_, rfl⟩
      rw [AddMonoidAlgebra.single_pow, dilate_single] at h
      have h1 := congrArg (fun p : R[ι → ℤ] => p.coeff (b • v)) h
      simp only [coeff_single, Finsupp.single_eq_same] at h1
      have h2 : c * c ^ (b - 1) = c * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), h1, mul_one]
      exact mul_left_cancel₀ hc h2
  · exact pow_eq_dilate_of_monomial (by omega)

/-- **Linear rules at powers of the characteristic.** Over a commutative ring of prime
characteristic `l`, multiplication by `p` satisfies the scale law at `l^e` if and only if every
coefficient `c` of `p` satisfies `c^(l^e) = c`. -/
theorem scaleLaw_linearRule_iff_coeff (l : ℕ) [Fact l.Prime] [CharP R l] (e : ℕ)
    (p : R[ι → ℤ]) :
    ScaleLaw (linearRule p) (l ^ e) ↔ ∀ v, p.coeff v ^ l ^ e = p.coeff v := by
  have hl : l ^ e ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  rw [scaleLaw_linearRule_iff (Nat.one_le_iff_ne_zero.2 hl), pow_char_pow l e p]
  rw [(dilate_injective hl).eq_iff]
  constructor
  · intro h v
    have h1 := congrArg (fun p : R[ι → ℤ] => p.coeff v) h
    simpa [iterateFrobenius_def] using h1
  · intro h
    ext v
    simpa [iterateFrobenius_def] using h v

end D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
