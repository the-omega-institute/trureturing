/- GID: D5/S3/Arith/Congruence/QuadraticRectangles/CalderonBaileyCongruence
   generality: I
   mirror-B: D5/B/S3/Arith/Congruence/QuadraticRectangles/CalderonBaileyCongruence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inert quadratic rectangular Bailey congruence. -/
import D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence

/-!
Calderon's Conjecture 6.5 in the integral quadratic order. The general
digit-extended unit-rectangle decomposition evaluates the complete blocks,
Frobenius strips and the digit corner. Exact cancellation of coarse factors
in the order makes the residue formula valid even when the coarse ratio
reduces to zero.
-/

open CalderonReciprocalMoments

namespace CalderonRectangles
namespace Bailey

noncomputable section

open Polynomial
open scoped BigOperators QuadraticAlgebra

variable (p : ℕ) [Fact p.Prime] (T N : ℤ) [Fact (Admissible p T N)]

private abbrev F := QuadraticAlgebra (ZMod p) (-(N : ZMod p)) (T : ZMod p)

private local instance residueNoRoot :
    Fact (∀ w : ZMod p, w ^ 2 ≠ -(N : ZMod p) + (T : ZMod p) * w) :=
  ⟨noRoot_of_discriminant_nonsquare (by
    have h : Admissible p T N := Fact.out
    simpa using (legendreSym.eq_neg_one_iff p).mp h.2.2.2)⟩

private def reduceCoordinates :
    QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p]) →+* F p T N where
  toFun z := ⟨PadicInt.toZMod z.re, PadicInt.toZMod z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private def reduce : R p T N →+* F p T N :=
  (reduceCoordinates p T N).comp (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p])).toRingHom

private abbrev scalar : ZMod p →+* F p T N := algebraMap _ _

private theorem reduce_element (x y : ℕ) :
    reduce p T N (element p T N x y) =
      (x : F p T N) + (y : F p T N) * QuadraticAlgebra.omega := by
  change reduceCoordinates p T N
    (coordinateEquiv (T : ℤ_[p]) (N : ℤ_[p]) (element p T N x y)) = _
  rw [coordinates_element]
  ext <;> simp [reduceCoordinates, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

omit [Fact (Admissible p T N)] in
private theorem omega_ne_zero : (QuadraticAlgebra.omega : F p T N) ≠ 0 := by
  intro h
  simpa using congrArg QuadraticAlgebra.im h

private theorem prod_translate_scalar (x : F p T N) :
    (∏ t : ZMod p, (x + scalar p T N t)) = x ^ p - x := by
  let f : (ZMod p)[X] := X ^ p - X
  have hroots : f.roots = (Finset.univ : Finset (ZMod p)).val := by
    simpa [f, ZMod.card] using (FiniteField.roots_X_pow_card_sub_X (ZMod p))
  have hf : f ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt
  have hdvd : (∏ t : ZMod p, (X - C t)) ∣ f :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hf _).mpr hroots.ge
  have hf' : f = ∏ t : ZMod p, (X - C t) := by
    have hm : (∏ t : ZMod p, (X - C t)).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hdeg : f.natDegree ≤ (∏ t : ZMod p, (X - C t)).natDegree := by
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out : p.Prime).one_lt]
      simp
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm
      (monic_X_pow_sub (p := (X : (ZMod p)[X])) (by
        rw [degree_X]
        exact_mod_cast (Fact.out : p.Prime).one_lt)) hdvd hdeg
  have he := congrArg (Polynomial.eval₂ (scalar p T N) x) hf'
  simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_finsetProd, eval₂_C] at he
  rw [he]
  exact Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ (by intro t; simp)

private abbrev ω₀ : F p T N := QuadraticAlgebra.omega
private theorem omega_frobenius :
    (ω₀ p T N)^p = (T : F p T N) - ω₀ p T N := by
  let : CharP (F p T N) p :=
    charP_of_injective_algebraMap (RingHom.injective (scalar p T N)) p
  have hw : (ω₀ p T N)^2 - (T : F p T N) * ω₀ p T N + (N : F p T N) = 0 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    change scalar p T N (-(N : ZMod p)) + scalar p T N (T : ZMod p) * ω₀ p T N -
      (T : F p T N) * ω₀ p T N + (N : F p T N) = 0
    rw [map_neg, map_intCast, map_intCast]
    ring
  have hpw := congrArg (frobenius (F p T N) p) hw
  simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, frobenius_def] at hpw
  have hne : (ω₀ p T N)^p - ω₀ p T N ≠ 0 := by
    rw [← prod_translate_scalar]
    apply Finset.prod_ne_zero_iff.mpr
    intro t _ he
    have hi := congrArg QuadraticAlgebra.im he
    simp [scalar] at hi
  have h :
      ((ω₀ p T N)^p - ω₀ p T N) *
        ((ω₀ p T N)^p - ((T : F p T N) - ω₀ p T N)) = 0 := by
    linear_combination hpw - hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)

private def vertical : F p T N := (ω₀ p T N - ((T : F p T N) - ω₀ p T N)) / ω₀ p T N
private def horizontal : F p T N := ((T : F p T N) - ω₀ p T N) - ω₀ p T N

private theorem vertical_factor (x : ZMod p) :
    (∏ t : ZMod p, (scalar p T N x + scalar p T N t * ω₀ p T N)) =
      vertical p T N * scalar p T N x := by
  have hw := omega_ne_zero p T N
  calc
    _ = ∏ t : ZMod p, ω₀ p T N * (scalar p T N x / ω₀ p T N + scalar p T N t) := by
      apply Finset.prod_congr rfl
      intro t _
      field_simp
    _ = (ω₀ p T N)^p * ((scalar p T N x / ω₀ p T N)^p -
          scalar p T N x / ω₀ p T N) := by
      rw [Finset.prod_mul_distrib, prod_translate_scalar]
      simp [ZMod.card]
    _ = _ := by
      rw [div_pow, ← map_pow, ZMod.pow_card, vertical, ← omega_frobenius]
      field_simp

private theorem horizontal_factor (y : ZMod p) :
    (∏ t : ZMod p, (scalar p T N t + scalar p T N y * ω₀ p T N)) =
      horizontal p T N * scalar p T N y := by
  simp only [add_comm (scalar p T N _), prod_translate_scalar, mul_pow, ← map_pow,
    ZMod.pow_card, horizontal, omega_frobenius]
  ring

private theorem scalar_nat (n : ℕ) : scalar p T N (n : ZMod p) = (n : F p T N) :=
  map_natCast _ _

private theorem residue_prime : (p : F p T N) = 0 := by
  rw [← scalar_nat, ZMod.natCast_self, map_zero]

private theorem reduced_unit (x y : ℕ) : reduce p T N (unitFactor p T N x y) =
    if (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 then 1
    else (x : F p T N) + (y : F p T N) * ω₀ p T N := by
  unfold unitFactor
  by_cases h : p ∣ x ∧ p ∣ y
  · simp [h, ZMod.natCast_eq_zero_iff]
  · simp [h, ZMod.natCast_eq_zero_iff, reduce_element]

private theorem reduced_period (i j x y : ℕ) :
    reduce p T N (unitFactor p T N (p*i+x) (p*j+y)) =
      reduce p T N (unitFactor p T N x y) := by
  simp [reduced_unit, Nat.cast_add, Nat.cast_mul, residue_prime p T N]

private def positiveResidues : Fin p ≃ ZMod p :=
  (finRotate p).trans (ZMod.finEquiv p).toEquiv

private theorem positiveResidues_apply (i : Fin p) :
    positiveResidues p i = (i.val + 1 : ℕ) := by
  have h (j : Fin p) : ZMod.finEquiv p j = (j.val : ZMod p) := by
    cases p with
    | zero => exact Fin.elim0 j
    | succ n => exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
  change ZMod.finEquiv p (finRotate p i) = _
  rw [finRotate_apply, map_add, map_one, h, Nat.cast_add, Nat.cast_one]

private def residuePair : ZMod p × ZMod p ≃ F p T N where
  toFun z := ⟨z.1, z.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem full_block :
    reduce p T N (unitRect p T N 0 0 p p) = -1 := by
  classical
  unfold unitRect rectProd
  rw [map_prod]
  let : Fintype (F p T N) := Fintype.ofEquiv _ (residuePair p T N)
  let e := (Equiv.prodCongr (positiveResidues p) (positiveResidues p)).trans (residuePair p T N)
  have hprod : (∏ z : Fin p × Fin p,
      reduce p T N (unitFactor p T N (0 + z.1.val + 1) (0 + z.2.val + 1))) =
      ∏ v : F p T N, if v ≠ 0 then v else 1 := by
    apply Fintype.prod_equiv e
    intro z
    have he : e z = (⟨((z.1.val + 1 : ℕ) : ZMod p), ((z.2.val + 1 : ℕ) : ZMod p)⟩ : F p T N) := by
      simp [e, residuePair, positiveResidues_apply]
    have hzero : e z = 0 ↔ ((z.1.val + 1 : ℕ) : ZMod p) = 0 ∧
        ((z.2.val + 1 : ℕ) : ZMod p) = 0 := by
      rw [he]
      exact ⟨fun h => ⟨congrArg QuadraticAlgebra.re h, congrArg QuadraticAlgebra.im h⟩,
        fun h => QuadraticAlgebra.ext h.1 h.2⟩
    have hcoord : e z = ((z.1.val+1 : ℕ) : F p T N) + ((z.2.val+1 : ℕ) : F p T N) * ω₀ p T N := by
      rw [he]
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    simp only [Nat.zero_add, reduced_unit, ← hzero]
    by_cases hz : e z = 0
    · simp [hz]
    · rw [ite_eq_right hz, ite_eq_left hz]
      exact hcoord.symm
  rw [hprod, ← Finset.prod_filter, ← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
  calc
    _ = ∏ u : (F p T N)ˣ, (u : F p T N) := by
      exact Fintype.prod_equiv unitsEquivNeZero.symm _ _ (by intro v; simp)
    _ = -1 := by
      change (∏ u : (F p T N)ˣ, Units.coeHom (F p T N) u) = -1
      rw [← map_prod, FiniteField.prod_univ_units_id_eq_neg_one]
      rfl

omit [Fact p.Prime] in
private theorem prod_periodic {S : Type*} [CommMonoid S] (M : ℕ) (f : ℕ → S)
    (hf : ∀ i j, f (p*i+j) = f j) :
    (∏ z : Fin (p*M), f z.val) = (∏ j : Fin p, f j.val)^M := by
  let e : Fin M × Fin p ≃ Fin (p*M) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm M p))
  calc
    _ = ∏ z : Fin M × Fin p, f (p*z.1.val+z.2.val) := by
      symm
      apply Fintype.prod_equiv e
      intro z
      simp [e, finProdFinEquiv_apply_val, Nat.add_comm]
    _ = _ := by
      simp [hf, Fintype.prod_prod_type]

private theorem cast_factorial {S : Type*} [CommSemiring S] (a : ℕ) :
    (∏ i : Fin a, ((i.val + 1 : ℕ) : S)) = (a.factorial : S) := by
  rw [← Nat.cast_prod]
  apply congrArg (fun n : ℕ => (n : S))
  exact (Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 1) a).trans
    (Finset.prod_range_add_one_eq_factorial a)

private def vStrip (a : ℕ) : F p T N := (vertical p T N)^a * a.factorial
private def hStrip (b : ℕ) : F p T N := (horizontal p T N)^b * b.factorial

private theorem one_vertical_strip (a : ℕ) (ha : a < p) :
    reduce p T N (unitRect p T N 0 0 a p) = vStrip p T N a := by
  unfold unitRect rectProd
  rw [map_prod, Fintype.prod_prod_type]
  simp only [Nat.zero_add]
  trans ∏ i : Fin a, vertical p T N * ((i.val + 1 : ℕ) : F p T N)
  · apply Finset.prod_congr rfl
    intro i _
    have hi : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    rw [← scalar_nat, ← vertical_factor]
    apply Fintype.prod_equiv (positiveResidues p)
    intro j
    rw [reduced_unit, ite_eq_right (fun h => hi h.1), positiveResidues_apply, scalar_nat, scalar_nat]
  · rw [Finset.prod_mul_distrib, cast_factorial]
    simp [vStrip]

private theorem one_horizontal_strip (b : ℕ) (hb : b < p) :
    reduce p T N (unitRect p T N 0 0 p b) = hStrip p T N b := by
  unfold unitRect rectProd
  rw [map_prod, Fintype.prod_prod_type, Finset.prod_comm]
  simp only [Nat.zero_add]
  trans ∏ j : Fin b, horizontal p T N * ((j.val + 1 : ℕ) : F p T N)
  · apply Finset.prod_congr rfl
    intro j _
    have hj : ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    rw [← scalar_nat, ← horizontal_factor]
    apply Fintype.prod_equiv (positiveResidues p)
    intro i
    rw [reduced_unit, ite_eq_right (fun h => hj h.2), positiveResidues_apply, scalar_nat, scalar_nat]
  · rw [Finset.prod_mul_distrib, cast_factorial]
    simp [hStrip]

private theorem rect_cut_x {S : Type*} [CommMonoid S] (u v a b c : ℕ) (f : ℕ → ℕ → S) :
    rectProd u v (a+b) c f = rectProd u v a c f * rectProd (u+a) v b c f := by
  simp only [rectProd, Fintype.prod_prod_type]
  rw [Fin.prod_univ_add]
  simp [Nat.add_assoc]

private theorem rect_cut_y {S : Type*} [CommMonoid S] (u v a b c : ℕ) (f : ℕ → ℕ → S) :
    rectProd u v a (b+c) f = rectProd u v a b f * rectProd u (v+b) a c f := by
  simp only [rectProd, Fintype.prod_prod_type, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  simp [Nat.add_assoc]

omit [Fact p.Prime] in
private theorem rect_repeat_x {S : Type*} [CommMonoid S] (M b : ℕ) (f : ℕ → ℕ → S)
    (hf : ∀ i x y, f (p*i+x) y = f x y) :
    rectProd 0 0 (p*M) b f = (rectProd 0 0 p b f)^M := by
  simp only [rectProd, Fintype.prod_prod_type, Nat.zero_add]
  exact prod_periodic p M (fun x => ∏ j : Fin b, f (x+1) (j.val+1))
    (by intro i j; simp only [Nat.add_assoc, hf])

omit [Fact p.Prime] in
private theorem rect_repeat_y {S : Type*} [CommMonoid S] (a M : ℕ) (f : ℕ → ℕ → S)
    (hf : ∀ j x y, f x (p*j+y) = f x y) :
    rectProd 0 0 a (p*M) f = (rectProd 0 0 a p f)^M := by
  simp only [rectProd, Fintype.prod_prod_type, Nat.zero_add]
  rw [Finset.prod_comm (f := fun (x : Fin a) (y : Fin (p*M)) => f (x.val+1) (y.val+1)),
    Finset.prod_comm (f := fun (x : Fin a) (y : Fin p) => f (x.val+1) (y.val+1))]
  exact prod_periodic p M (fun y => ∏ i : Fin a, f (i.val+1) (y+1))
    (by intro i j; simp only [Nat.add_assoc, hf])

private theorem reduced_rect_period (i j a b : ℕ) :
    rectProd (p*i) (p*j) a b (fun x y => reduce p T N (unitFactor p T N x y)) =
      rectProd 0 0 a b (fun x y => reduce p T N (unitFactor p T N x y)) := by
  simp only [rectProd, Nat.zero_add, Nat.add_assoc, reduced_period]

omit [Fact (Admissible p T N)] in
private theorem reduced_unitRect (i j a b : ℕ) :
    reduce p T N (unitRect p T N i j a b) =
      rectProd i j a b (fun x y => reduce p T N (unitFactor p T N x y)) := by
  exact map_prod _ _ _

omit [Fact (Admissible p T N)] in
private theorem reduced_corner (a b : ℕ) (ha : a < p) :
    reduce p T N (unitRect p T N 0 0 a b) = reduce p T N (fullRect p T N 0 0 a b) := by
  have h : a / p = 0 := Nat.div_eq_of_lt ha
  rw [fullRect_split]
  simp only [divLength, Nat.zero_add, Nat.zero_div, Nat.sub_zero, h,
    Nat.zero_mul, pow_zero, mul_one]
  have hempty : fullRect p T N 0 0 0 (b/p) = 1 := by
    let : IsEmpty (Fin 0 × Fin (b/p)) := Function.isEmpty Prod.fst
    simp [fullRect, rectProd]
  rw [hempty, mul_one]

private theorem unit_rect_digits (M L a b : ℕ) (ha : a < p) (hb : b < p) :
    reduce p T N (unitRect p T N 0 0 (p*M+a) (p*L+b)) =
      (-1 : F p T N)^(M*L) * (vStrip p T N a)^L * (hStrip p T N b)^M *
        reduce p T N (fullRect p T N 0 0 a b) := by
  let f := fun x y => reduce p T N (unitFactor p T N x y)
  rw [reduced_unitRect, rect_cut_x, rect_cut_y, rect_cut_y, Nat.zero_add, Nat.zero_add]
  have hv := reduced_rect_period p T N M 0 a (p*L)
  have hh := reduced_rect_period p T N 0 L (p*M) b
  simp only [Nat.mul_zero] at hv hh
  rw [hv, hh, reduced_rect_period p T N M L a b]
  have hpx (i x y : ℕ) : f (p*i+x) y = f x y := by
    simpa [f] using reduced_period p T N i 0 x y
  have hpy (j x y : ℕ) : f x (p*j+y) = f x y := by
    simpa [f] using reduced_period p T N 0 j x y
  change (rectProd 0 0 (p*M) (p*L) f * rectProd 0 0 (p*M) b f) *
    (rectProd 0 0 a (p*L) f * rectProd 0 0 a b f) = _
  rw [rect_repeat_x p M (p*L) f hpx, rect_repeat_y p p L f hpy,
    rect_repeat_x p M b f hpx, rect_repeat_y p a L f hpy]
  have mapRect (x y : ℕ) : rectProd 0 0 x y f = reduce p T N (unitRect p T N 0 0 x y) :=
    (reduced_unitRect p T N 0 0 x y).symm
  rw [mapRect, mapRect, mapRect, mapRect, full_block, one_horizontal_strip p T N b hb,
    one_vertical_strip p T N a ha, reduced_corner p T N a b ha, ← pow_mul, Nat.mul_comm L M]
  ring

omit [Fact (Admissible p T N)] in
private theorem full_rect_digits (M L a b : ℕ) (ha : a < p) (hb : b < p) :
    fullRect p T N 0 0 (p*M+a) (p*L+b) =
      unitRect p T N 0 0 (p*M+a) (p*L+b) *
        (p : R p T N) ^ (M*L) * fullRect p T N 0 0 M L := by
  have h (q t : ℕ) (ht : t < p) : (p*q+t)/p = q := by
    rw [Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt ht, Nat.add_zero]
  rw [fullRect_split]
  simp [divLength, h _ _ ha, h _ _ hb]

private abbrev P (a b : ℕ) : R p T N := fullRect p T N 0 0 a b
private abbrev U₀ (a b : ℕ) : R p T N := unitRect p T N 0 0 a b

private theorem five_rectangles {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    ∃ r : R p T N, sourceRatio p T N a b c d = intoK p T N r ∧
      P p T N a b * P p T N (a-c) (b-d) =
        r * (P p T N (a-c) b * P p T N a (b-d) * P p T N c d) := by
  obtain ⟨r, hr⟩ := rectRatio_integral p T N (a-c) (b-d) c d
  refine ⟨r, (sourceRatio_eq_rectRatio p T N hc hd).trans hr, ?_⟩
  have cross : fullRect p T N (a-c) (b-d) c d = r * P p T N c d := by
    apply intoK_injective p T N
    rw [map_mul]
    exact (div_eq_iff (fullRect_image_ne_zero p T N 0 0 c d)).mp hr
  let f := element p T N
  have xsplit (n : ℕ) : P p T N a n =
      P p T N (a-c) n * fullRect p T N (a-c) 0 c n := by
    simpa only [fullRect, Nat.zero_add, Nat.sub_add_cancel hc] using
      (rect_cut_x 0 0 (a-c) c n f)
  have ysplit : fullRect p T N (a-c) 0 c b =
      fullRect p T N (a-c) 0 c (b-d) * fullRect p T N (a-c) (b-d) c d := by
    simpa only [fullRect, Nat.zero_add, Nat.sub_add_cancel hd] using
      (rect_cut_y (a-c) 0 c (b-d) d f)
  rw [xsplit b, xsplit (b-d), ysplit, cross]
  ac_rfl

private theorem area_balance {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    a*b+(a-c)*(b-d) = (a-c)*b+a*(b-d)+c*d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [Nat.add_sub_cancel_left]
  ring

omit [Fact p.Prime] in
private theorem digit_difference {a c s u : ℕ} (hc : c ≤ a) (hu : u ≤ s) :
    p*a+s-(p*c+u) = p*(a-c)+(s-u) := by
  have h := Nat.mul_sub_left_distrib p a c
  have h' := Nat.mul_le_mul_left p hc
  omega

private theorem strip_choose {S : Type*} [CommSemiring S] (k : S) {a c : ℕ} (hc : c ≤ a) :
    k^a * (a.factorial : S) =
      (a.choose c : S) * (k^(a-c)*(a-c).factorial) * (k^c*c.factorial) := by
  have hf := congrArg (fun n : ℕ => (n : S)) (Nat.choose_mul_factorial_mul_factorial hc)
  push_cast at hf
  have hk : k^(a-c) * k^c = k^a := by rw [← pow_add, Nat.sub_add_cancel hc]
  calc
    _ = (k^(a-c)*k^c) * ((a.choose c : S) * c.factorial * (a-c).factorial) := by rw [hk, hf]
    _ = _ := by ac_rfl

private theorem strip_balance {S : Type*} [CommSemiring S] (k : S)
    {a c B D : ℕ} (hc : c ≤ a) (hD : D ≤ B) :
    (k^a * (a.factorial : S))^B * (k^(a-c) * (a-c).factorial)^(B-D) =
      (a.choose c : S)^D *
        ((k^(a-c) * (a-c).factorial)^B * (k^a * a.factorial)^(B-D) *
          (k^c * c.factorial)^D) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD
  simp only [Nat.add_sub_cancel_left, pow_add]
  rw [congrArg (fun z : S => z^D) (strip_choose k hc)]
  simp only [mul_pow]
  ring

private theorem factor_five {S : Type*} [CommMonoid S]
    (s₁ s₂ s₃ s₄ s₅ v₁ v₂ v₃ v₄ v₅ h₁ h₂ h₃ h₄ h₅
      c₁ c₂ c₃ c₄ c₅ v h c : S)
    (hs : s₁*s₂ = s₃*s₄*s₅)
    (hv : v₁*v₂ = v*(v₃*v₄*v₅))
    (hh : h₁*h₂ = h*(h₃*h₄*h₅))
    (hc : c₁*c₂ = c*(c₃*c₄*c₅)) :
    (s₁*v₁*h₁*c₁)*(s₂*v₂*h₂*c₂) =
      c*v*h*((s₃*v₃*h₃*c₃)*(s₄*v₄*h₄*c₄)*(s₅*v₅*h₅*c₅)) := by
  calc
    _ = (s₁*s₂)*(v₁*v₂)*(h₁*h₂)*(c₁*c₂) := by ac_rfl
    _ = _ := by rw [hs, hv, hh, hc]; ac_rfl

private theorem residue_five {A B C D a b c d : ℕ}
    (hA : C ≤ A) (hB : D ≤ B) (ha : a < p) (hb : b < p) (hc : c ≤ a) (hd : d ≤ b)
    (r : R p T N)
    (hr : P p T N a b * P p T N (a-c) (b-d) =
        r * (P p T N (a-c) b * P p T N a (b-d) * P p T N c d)) :
    let Q := fun M L x y => reduce p T N (U₀ p T N (p*M+x) (p*L+y))
    Q A B a b * Q (A-C) (B-D) (a-c) (b-d) =
      (reduce p T N r * (a.choose c : F p T N)^D * (b.choose d : F p T N)^C) *
      (Q (A-C) B (a-c) b * Q A (B-D) a (b-d) * Q C D c d) := by
  dsimp only
  have ha' : a-c < p := lt_of_le_of_lt (Nat.sub_le ..) ha
  have hb' : b-d < p := lt_of_le_of_lt (Nat.sub_le ..) hb
  have hc' : c < p := lt_of_le_of_lt hc ha
  have hd' : d < p := lt_of_le_of_lt hd hb
  rw [unit_rect_digits p T N A B a b ha hb,
    unit_rect_digits p T N (A-C) (B-D) (a-c) (b-d) ha' hb',
    unit_rect_digits p T N (A-C) B (a-c) b ha' hb,
    unit_rect_digits p T N A (B-D) a (b-d) ha hb',
    unit_rect_digits p T N C D c d hc' hd']
  apply factor_five
  · rw [← pow_add, ← pow_add, ← pow_add, area_balance hA hB]
  · exact strip_balance (vertical p T N) hc hB
  · change (hStrip p T N b)^A * (hStrip p T N (b-d))^(A-C) = _
    rw [mul_comm ((hStrip p T N b)^(A-C)) ((hStrip p T N (b-d))^A)]
    exact strip_balance (horizontal p T N) hd hA
  · simpa only [map_mul] using congrArg (reduce p T N) hr

private theorem cancel_coarse {A B C D a b c d : ℕ}
    (hA : C ≤ A) (hB : D ≤ B) (ha : a < p) (hb : b < p) (hc : c ≤ a) (hd : d ≤ b)
    (r s : R p T N)
    (hr : P p T N A B * P p T N (A-C) (B-D) =
        r * (P p T N (A-C) B * P p T N A (B-D) * P p T N C D))
    (hs : P p T N (p*A+a) (p*B+b) * P p T N (p*(A-C)+(a-c)) (p*(B-D)+(b-d)) =
        s * (P p T N (p*(A-C)+(a-c)) (p*B+b) * P p T N (p*A+a) (p*(B-D)+(b-d)) *
          P p T N (p*C+c) (p*D+d))) :
    let Q := fun M L x y => U₀ p T N (p*M+x) (p*L+y)
    r * (Q A B a b * Q (A-C) (B-D) (a-c) (b-d)) =
      s * (Q (A-C) B (a-c) b * Q A (B-D) a (b-d) * Q C D c d) := by
  dsimp only
  let : IsDomain (R p T N) := Function.Injective.isDomain (intoK p T N) (intoK_injective p T N)
  have hp : (p : R p T N) ≠ 0 := by
    intro h
    have hh := congrArg (intoK p T N) h
    simp only [map_natCast, map_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  have hP (x y : ℕ) : P p T N x y ≠ 0 := by
    intro h
    exact fullRect_image_ne_zero p T N 0 0 x y ((congrArg (intoK p T N) h).trans (map_zero _))
  let coarse := (p : R p T N)^((A-C)*B+A*(B-D)+C*D) *
      (P p T N (A-C) B * P p T N A (B-D) * P p T N C D)
  have hcoarse : coarse ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp) (mul_ne_zero (mul_ne_zero (hP (A-C) B) (hP A (B-D))) (hP C D))
  apply mul_right_cancel₀ hcoarse
  have ha' : a-c < p := lt_of_le_of_lt (Nat.sub_le ..) ha
  have hb' : b-d < p := lt_of_le_of_lt (Nat.sub_le ..) hb
  have hc' : c < p := lt_of_le_of_lt hc ha
  have hd' : d < p := lt_of_le_of_lt hd hb
  have h (M L x y : ℕ) (hx : x < p) (hy : y < p) :
      P p T N (p*M+x) (p*L+y) =
        U₀ p T N (p*M+x) (p*L+y) * (p : R p T N)^(M*L) * P p T N M L :=
    full_rect_digits p T N M L x y hx hy
  rw [h A B a b ha hb, h (A-C) (B-D) (a-c) (b-d) ha' hb',
    h (A-C) B (a-c) b ha' hb, h A (B-D) a (b-d) ha hb', h C D c d hc' hd'] at hs
  calc
    _ = (U₀ p T N (p*A+a) (p*B+b) * U₀ p T N (p*(A-C)+(a-c)) (p*(B-D)+(b-d))) *
        ((p : R p T N)^(A*B+(A-C)*(B-D)) *
          (P p T N A B * P p T N (A-C) (B-D))) := by
      rw [area_balance hA hB, hr]
      dsimp [coarse]
      ac_rfl
    _ = _ := by
      simp only [coarse, pow_add]
      convert hs using 1 <;> ac_rfl

omit [Fact (Admissible p T N)] in
private theorem reduce_eq_iff_dvd (x y : R p T N) :
    reduce p T N x = reduce p T N y ↔ (p : R p T N) ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, ← pow_one (p : R p T N), pow_dvd_iff_coordinatePair]
  simp only [pow_one]
  have h (w : ℤ_[p]) : PadicInt.toZMod w = 0 ↔ (p : ℤ_[p]) ∣ w := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  let z := x - y
  change (⟨PadicInt.toZMod (coordinatePair p T N z).1,
    PadicInt.toZMod (coordinatePair p T N z).2⟩ : F p T N) = 0 ↔ _
  exact ⟨fun hz => ⟨(h _).mp (congrArg QuadraticAlgebra.re hz),
      (h _).mp (congrArg QuadraticAlgebra.im hz)⟩,
    fun hz => QuadraticAlgebra.ext ((h _).mpr hz.1) ((h _).mpr hz.2)⟩

/-- Calderon, arXiv:2608.00347v1, Conjecture 6.5 in the integral quadratic order. -/
theorem conjecture65 (A B C D a b c d : ℕ)
    (_hC : 1 ≤ C) (_hD : 1 ≤ D) (hA : C ≤ A) (hB : D ≤ B)
    (_hc : 1 ≤ c) (_hd : 1 ≤ d) (hca : c ≤ a) (hdb : d ≤ b) (ha : a < p) (hb : b < p) :
    ∃ Rlarge Rcoarse Rdigit : R p T N,
      sourceRatio p T N (p*A+a) (p*B+b) (p*C+c) (p*D+d) = intoK p T N Rlarge ∧
      sourceRatio p T N A B C D = intoK p T N Rcoarse ∧
      sourceRatio p T N a b c d = intoK p T N Rdigit ∧
      (p : R p T N) ∣ Rlarge - Rcoarse * Rdigit * (a.choose c : R p T N)^D *
        (b.choose d : R p T N)^C := by
  have hx : p*C+c ≤ p*A+a := Nat.add_le_add (Nat.mul_le_mul_left _ hA) hca
  have hy : p*D+d ≤ p*B+b := Nat.add_le_add (Nat.mul_le_mul_left _ hB) hdb
  obtain ⟨s, hs, hs'⟩ := five_rectangles p T N hx hy
  obtain ⟨r, hr, hr'⟩ := five_rectangles p T N hA hB
  obtain ⟨t, ht, ht'⟩ := five_rectangles p T N hca hdb
  rw [digit_difference p hA hca, digit_difference p hB hdb] at hs'
  refine ⟨s, r, t, hs, hr, ht, (reduce_eq_iff_dvd p T N _ _).mp ?_⟩
  have H := congrArg (reduce p T N) (cancel_coarse p T N hA hB ha hb hca hdb r s hr' hs')
  dsimp only at H
  simp only [map_mul] at H ⊢
  have Hd := residue_five p T N hA hB ha hb hca hdb t ht'
  dsimp only at Hd
  rw [Hd] at H
  have hn (x y : ℕ) : reduce p T N (U₀ p T N x y) ≠ 0 :=
    (IsUnit.map (reduce p T N) (unitRect_isUnit p T N Fact.out 0 0 x y)).ne_zero
  symm
  apply mul_right_cancel₀ (mul_ne_zero
    (mul_ne_zero (hn (p*(A-C)+(a-c)) (p*B+b)) (hn (p*A+a) (p*(B-D)+(b-d))))
    (hn (p*C+c) (p*D+d)))
  simpa only [map_pow, map_natCast, mul_assoc] using H

end
end Bailey
end CalderonRectangles
