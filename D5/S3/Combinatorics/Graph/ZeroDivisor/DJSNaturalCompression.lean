/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Natural zero-product compression on finite unital rings refines association by units on both sides. -/

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! An affirmative answer to Đurić–Jevđenić–Stopar, Question 2.4. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression

universe u

/-- Equivalences on all finite unital rings, natural under unital maps and compatible
with zero products for arbitrary representatives of both classes. -/
structure FiniteZeroProductCompression where
  rel (R : Type u) [Ring R] [Finite R] : Setoid R
  map_rel {R S : Type u} [Ring R] [Ring S] [Finite R] [Finite S]
      (f : R →+* S) {a b : R} : (rel R).r a b → (rel S).r (f a) (f b)
  zero_iff {R : Type u} [Ring R] [Finite R] {a a' b b' : R} :
    (rel R).r a a' → (rel R).r b b' → (a * b = 0 ↔ a' * b' = 0)

/-- The quotient digraph presentation of Proposition 2.3, with ordered edges including loops. -/
structure QuotientDigraphFunctor
    (rel : ∀ (R : Type u) [Ring R] [Finite R], Setoid R) where
  graph (R : Type u) [Ring R] [Finite R] : Digraph (Quotient (rel R))
  adj_mk {R : Type u} [Ring R] [Finite R] (a b : R) :
    (graph R).Adj (Quotient.mk (rel R) a) (Quotient.mk (rel R) b) ↔ a * b = 0
  map {R S : Type u} [Ring R] [Ring S] [Finite R] [Finite S] :
    (R →+* S) → Quotient (rel R) → Quotient (rel S)
  map_mk {R S : Type u} [Ring R] [Ring S] [Finite R] [Finite S] (f : R →+* S) (a : R) :
    map f (Quotient.mk (rel R) a) = Quotient.mk (rel S) (f a)
  map_adj {R S : Type u} [Ring R] [Ring S] [Finite R] [Finite S]
      (f : R →+* S) {a b : Quotient (rel R)} :
    (graph R).Adj a b → (graph S).Adj (map f a) (map f b)
  map_id {R : Type u} [Ring R] [Finite R] (a : Quotient (rel R)) :
    map (RingHom.id R) a = a
  map_comp {R S T : Type u} [Ring R] [Ring S] [Ring T] [Finite R] [Finite S] [Finite T]
      (f : R →+* S) (g : S →+* T) (a : Quotient (rel R)) :
    map (g.comp f) a = map g (map f a)

/-- Exact adjacency and the representative formula for morphisms imply the two compression laws. -/
def QuotientDigraphFunctor.toCompression
    {rel : ∀ (R : Type u) [Ring R] [Finite R], Setoid R}
    (T : QuotientDigraphFunctor rel) : FiniteZeroProductCompression where
  rel := @rel
  map_rel {_ _ _ _ _ _} f {a b} h := by
    apply Quotient.exact
    exact (T.map_mk f a).symm.trans ((congrArg (T.map f) (Quotient.sound h)).trans (T.map_mk f b))
  zero_iff {_ _ _ a a' b b'} ha hb := by
    rw [← T.adj_mk a b, ← T.adj_mk a' b', Quotient.sound ha, Quotient.sound hb]

/-- The compression laws give exactly the quotient digraph and its functorial vertex maps. -/
def FiniteZeroProductCompression.toQuotientDigraphFunctor (C : FiniteZeroProductCompression.{u}) :
    QuotientDigraphFunctor (@C.rel) where
  graph R := ⟨fun a b => Quotient.liftOn₂' a b (fun x y : R => x * y = 0)
    (fun _ _ _ _ hx hy => propext (C.zero_iff hx hy))⟩
  adj_mk _ _ := Iff.rfl
  map f := Quotient.map' f (fun _ _ => C.map_rel f)
  map_mk _ _ := rfl
  map_adj {_ _ _ _ _ _} f {a b} := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        change a * b = 0 → f a * f b = 0
        intro h
        rw [← map_mul, h, map_zero]
  map_id a := Quotient.inductionOn a (fun _ => rfl)
  map_comp _ _ a := Quotient.inductionOn a (fun _ => rfl)

private theorem exists_end_killing_subgroup {G : Type u} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {g : G} (hg : g ∉ H) :
    ∃ F : AddMonoid.End G, (∀ x ∈ H, F x = 0) ∧ F g ≠ 0 := by
  classical
  let q := QuotientAddGroup.mk' H
  have hq : q g ≠ 0 := by
    intro h
    exact hg ((QuotientAddGroup.eq_zero_iff g).mp h)
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (G ⧸ H)
  have hcoord : ∃ i, e (q g) i ≠ 0 := by
    by_contra! h
    apply hq
    apply e.injective
    rw [map_zero]
    exact DFinsupp.ext h
  obtain ⟨i, hi⟩ := hcoord
  let φ : G →+ ZMod (n i) := (DFinsupp.evalAddMonoidHom i).comp (e.toAddMonoidHom.comp q)
  obtain ⟨z, hz⟩ := (e.surjective.comp (QuotientAddGroup.mk'_surjective H))
    (DFinsupp.single i (1 : ZMod (n i)))
  have hzOne : φ z = 1 := by
    change e (q z) i = 1
    change e (q z) = _ at hz
    rw [hz, DFinsupp.single_eq_same]
  have hdvd : n i ∣ addOrderOf z := by
    simpa only [hzOne, ZMod.addOrderOf_one] using addOrderOf_map_dvd φ z
  let y := (addOrderOf z / n i) • z
  have hy : addOrderOf y = n i := by
    have horder := (addOrderOf_pos z).ne'
    have hquot : addOrderOf z / n i ≠ 0 := by
      intro h
      apply horder
      rw [← Nat.div_mul_cancel hdvd, h, zero_mul]
    change addOrderOf ((addOrderOf z / n i) • z) = n i
    rw [addOrderOf_nsmul_of_dvd hquot (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd horder]
  let liftInput : { f : ℤ →+ G // f (n i : ℤ) = 0 } :=
    ⟨zmultiplesHom G y, by
      change (n i : ℤ) • y = 0
      rw [natCast_zsmul, ← hy, addOrderOf_nsmul_eq_zero]⟩
  let ψ := ZMod.lift (n i) liftInput
  have hψ : Function.Injective ψ := by
    apply (ZMod.lift_injective _).2
    intro m hm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd m (n i)).2
    rw [← hy]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
  refine ⟨ψ.comp φ, fun x hx => ?_, fun h => hi (hψ (h.trans (map_zero ψ).symm))⟩
  change ψ ((DFinsupp.evalAddMonoidHom i) (e (q x))) = 0
  have hqx : q x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
  simp only [hqx, map_zero]

private theorem subgroup_eq_of_end_tests {G : Type u} [AddCommGroup G] [Finite G]
    {H K : AddSubgroup G}
    (h : ∀ F : AddMonoid.End G, (∀ x ∈ H, F x = 0) ↔ (∀ x ∈ K, F x = 0)) : H = K := by
  have subset {H K : AddSubgroup G}
      (himp : ∀ F : AddMonoid.End G, (∀ x ∈ K, F x = 0) → ∀ x ∈ H, F x = 0) :
      H ≤ K := by
    intro x hx
    by_contra hnot
    obtain ⟨F, hK, hFx⟩ := exists_end_killing_subgroup K hnot
    exact hFx (himp F hK x hx)
  exact le_antisymm (subset fun F => (h F).mpr) (subset fun F => (h F).mp)

open MulOpposite

private def leftRegular (A : Type u) [Ring A] : A →+* AddMonoid.End A where
  toFun := AddMonoidHom.mulLeft
  map_one' := AddMonoidHom.ext fun x => one_mul x
  map_mul' a b := AddMonoidHom.ext fun x => mul_assoc a b x
  map_zero' := AddMonoidHom.ext fun x => zero_mul x
  map_add' a b := AddMonoidHom.ext fun x => add_mul a b x

private def rightRegular (A : Type u) [Ring A] : A →+* (AddMonoid.End A)ᵐᵒᵖ where
  toFun a := op (AddMonoidHom.mulRight a)
  map_one' := unop_injective (AddMonoidHom.ext fun x => mul_one x)
  map_mul' a b := unop_injective (AddMonoidHom.ext fun x => (mul_assoc x a b).symm)
  map_zero' := unop_injective (AddMonoidHom.ext fun x => mul_zero x)
  map_add' a b := unop_injective (AddMonoidHom.ext fun x => mul_add x a b)

private theorem regular_ideal_equalities (C : FiniteZeroProductCompression.{u})
    {A : Type u} [Ring A] [Finite A] {a b : A} (hab : (C.rel A).r a b) :
    (AddMonoidHom.mulLeft a).range = (AddMonoidHom.mulLeft b).range ∧
      (AddMonoidHom.mulRight a).range = (AddMonoidHom.mulRight b).range := by
  let : Finite (AddMonoid.End A) := Finite.of_injective
    (fun F : AddMonoid.End A => (F : A → A)) DFunLike.coe_injective
  let : Finite (AddMonoid.End A)ᵐᵒᵖ := Finite.of_injective unop unop_injective
  have kills (F M : AddMonoid.End A) :
      F * M = 0 ↔ ∀ x ∈ M.range, F x = 0 := by
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hy
      exact DFunLike.congr_fun h x
    · intro h
      exact AddMonoidHom.ext fun x => h (M x) ⟨x, rfl⟩
  refine ⟨subgroup_eq_of_end_tests (fun F => ?_), subgroup_eq_of_end_tests (fun F => ?_)⟩
  · rw [← kills F (AddMonoidHom.mulLeft a), ← kills F (AddMonoidHom.mulLeft b)]
    exact C.zero_iff ((C.rel (AddMonoid.End A)).refl F) (C.map_rel (leftRegular A) hab)
  · rw [← kills F (AddMonoidHom.mulRight a), ← kills F (AddMonoidHom.mulRight b)]
    have h := C.zero_iff (C.map_rel (rightRegular A) hab)
      ((C.rel (AddMonoid.End A)ᵐᵒᵖ).refl (op F))
    exact ⟨fun hFa => congrArg unop (h.mp (unop_injective hFa)),
      fun hFb => congrArg unop (h.mpr (unop_injective hFb))⟩

private theorem exists_positive_idempotent_power {M : Type u} [Monoid M] [Finite M] (s : M) :
    ∃ n : ℕ, 0 < n ∧ s ^ n * s ^ n = s ^ n := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => s ^ k)
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) heq.symm (by omega)
  let d := j - i
  have hd : 0 < d := by omega
  have periodic (m : ℕ) (hm : i ≤ m) : s ^ (m + d) = s ^ m := by
    have hjm : m + d = j + (m - i) := by omega
    rw [hjm, pow_add, ← heq, ← pow_add, Nat.add_sub_of_le hm]
  have repeatPeriod (m : ℕ) (hm : i ≤ m) (k : ℕ) : s ^ (m + k * d) = s ^ m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, periodic _ (by omega), ih]
  let n := (i + 1) * d
  have hin : i ≤ n := (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hd)
  refine ⟨n, Nat.mul_pos (Nat.succ_pos i) hd, ?_⟩
  rw [← pow_add]
  exact repeatPeriod n hin (i + 1)

/-- Unit completion in the setting of Proposition 2.2, using both ideal equalities. -/
private theorem right_unit_of_multipliers {A : Type u} [Ring A] [Finite A]
    {a b s t : A} (ha : a = b * s) (hb : b = t * a) :
    ∃ U : Aˣ, a = b * (U : A) := by
  obtain ⟨n, hn, hnidem⟩ := exists_positive_idempotent_power s
  let e := s ^ n
  have he : e * e = e := hnidem
  have repeatFactor (k : ℕ) : t ^ k * b * s ^ k = b := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        t ^ (k + 1) * b * s ^ (k + 1) = t * (t ^ k * b * s ^ k) * s := by
          rw [pow_succ' t, pow_succ s]
          simp only [mul_assoc]
        _ = b := by rw [ih, mul_assoc, ← ha, ← hb]
  have hbe : b * e = b := by
    calc
      b * e = (t ^ n * b * e) * e := congrArg (· * e) (repeatFactor n).symm
      _ = t ^ n * b * e := by rw [mul_assoc, he]
      _ = b := repeatFactor n
  have cutComm (k : ℕ) : Commute e (s ^ k) := (Commute.refl s).pow_pow n k
  have cutMul (i j : ℕ) : (s ^ i * e) * (s ^ j * e) = s ^ (i + j) * e := by
    calc
      (s ^ i * e) * (s ^ j * e) = s ^ i * (e * s ^ j) * e := by simp only [mul_assoc]
      _ = s ^ (i + j) * e := by rw [(cutComm j).eq, ← mul_assoc (s ^ i), ← pow_add, mul_assoc, he]
  have cutInv (i j : ℕ) (hij : i + j = n) :
      (s ^ i * e + (1 - e)) * (s ^ j * e + (1 - e)) = 1 := by
    have ec : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have ce : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have cross (k : ℕ) : (1 - e) * (s ^ k * e) = 0 := by
      rw [← mul_assoc, sub_mul, one_mul, (cutComm k).eq, sub_mul, mul_assoc, he, sub_self]
    have idem : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, ce, sub_zero]
    rw [add_mul, mul_add, mul_add, cutMul, hij, show s ^ n = e from rfl, he,
      mul_assoc (s ^ i), ec, mul_zero, cross, idem, add_zero, zero_add, ← add_sub_assoc, add_sub_cancel_left]
  let U : Aˣ :=
    ⟨s ^ 1 * e + (1 - e), s ^ (n - 1) * e + (1 - e),
      cutInv 1 (n - 1) (by omega), cutInv (n - 1) 1 (by omega)⟩
  refine ⟨U, ?_⟩
  change a = b * (s ^ 1 * e + (1 - e))
  have hes : e * s = s * e := by simpa only [pow_one] using (cutComm 1).eq
  rw [pow_one, mul_add, ← hes, ← mul_assoc, hbe, mul_sub, mul_one, hbe, sub_self, add_zero, ← ha]

/-- Đurić–Jevđenić–Stopar, Question 2.4. Both unit equations hold in every finite
unital ring, including the zero ring. -/
theorem exists_units_of_equivalent (C : FiniteZeroProductCompression.{u})
    {A : Type u} [Ring A] [Finite A] {a b : A} (hab : (C.rel A).r a b) :
    ∃ U V : Aˣ, a = b * (U : A) ∧ a = (V : A) * b := by
  obtain ⟨hR, hL⟩ := regular_ideal_equalities C hab
  have haR : a ∈ (AddMonoidHom.mulLeft a).range := ⟨1, mul_one a⟩
  have hbL : b ∈ (AddMonoidHom.mulRight b).range := ⟨1, one_mul b⟩
  have haL : a ∈ (AddMonoidHom.mulRight a).range := ⟨1, one_mul a⟩
  have hbR : b ∈ (AddMonoidHom.mulLeft b).range := ⟨1, mul_one b⟩
  obtain ⟨s, hs⟩ := hR ▸ haR
  obtain ⟨t, ht⟩ := hL.symm ▸ hbL
  obtain ⟨U, hU⟩ := right_unit_of_multipliers hs.symm ht.symm
  obtain ⟨r, hr⟩ := hL ▸ haL
  obtain ⟨w, hw⟩ := hR.symm ▸ hbR
  let : Finite Aᵐᵒᵖ := Finite.of_injective unop unop_injective
  obtain ⟨V, hV⟩ := right_unit_of_multipliers (congrArg op hr.symm) (congrArg op hw.symm)
  exact ⟨U, (Units.opEquiv V).unop, hU, by
    rw [Units.coe_unop_opEquiv]
    exact congrArg unop hV⟩

end D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression
