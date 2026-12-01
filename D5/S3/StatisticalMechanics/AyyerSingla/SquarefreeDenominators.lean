/- GID: D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The actual squarefree residue-ring chain has the sharp monic rational and positive-leading integral stationary denominators. -/

/-
admission_basis: open-problem-resolution (#37482; Proved)
escape_witness: none
-/

import Batteries.Tactic.OpenPrivate
import D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators

open Finset Polynomial
open D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
open private principal mem_principal principal_subset stationary_fiber exists_stationary evalReal
  from D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

noncomputable section

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

private theorem transport_stationary {T : Type*} [CommRing T] [Fintype T] [DecidableEq T]
    (e : R ≃+* T) {α : ℝ} {π : R → ℝ} (hπ : Stationary α π) :
    Stationary α (π ∘ e.symm) := by
  have hcard := Fintype.card_congr e.toEquiv
  have hcounts (f : R → R) (g : T → T) (h : ∀ z, e (f z) = g (e z)) (x : R) :
      (univ.filter fun z => f z = x).card = (univ.filter fun z => g z = e x).card := by
    apply card_bij' (fun z _ => e z) (fun z _ => e.symm z)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [← h, hz]
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      apply e.injective
      simpa [h] using hz
    · intro z _
      exact e.symm_apply_apply z
    · intro z _
      exact e.apply_symm_apply z
  have htrans (y x : R) : transition α (e y) (e x) = transition α y x := by
    unfold transition
    rw [← hcard,
      ← hcounts (y + ·) (e y + ·) (map_add e y) x,
      ← hcounts (y * ·) (e y * ·) (map_mul e y) x]
  refine ⟨fun x => hπ.1 _, ?_, ?_⟩
  · simpa [Function.comp_def] using
      ((e.symm.toEquiv.sum_comp π).trans hπ.2.1)
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    have hs := e.toEquiv.sum_comp (fun y => (π ∘ e.symm) y * transition α y (e x))
    simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      RingEquiv.symm_apply_apply, htrans] at hs ⊢
    exact (hπ.2.2 x).trans hs

/-- The Chinese remainder coordinates indexed by the prime factors of a squarefree modulus. -/
def squarefreeCRT {m : ℕ} (hm : Squarefree m) :
    ZMod m ≃+* (∀ p : m.primeFactors, ZMod (p : ℕ)) := by
  have hp (p : m.primeFactors) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have hprod : (∏ p : m.primeFactors, (p : ℕ)) = m := by
    exact (prod_coe_sort m.primeFactors (fun p : ℕ => p)).trans
      (Nat.prod_primeFactors_of_squarefree hm)
  exact (ZMod.ringEquivCongr hprod.symm).trans
    (ZMod.prodEquivPi Subtype.val (fun p q hpq =>
      (Nat.coprime_primes (hp p) (hp q)).mpr (fun h => hpq (Subtype.ext h))))

/-- Exact support moments for the original chain on any squarefree modulus, including one. -/
theorem squarefree_support_moment {m : ℕ} (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : letI : NeZero m := ⟨hm.ne_zero⟩; Stationary α π)
    (S : Finset m.primeFactors) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    let c : ℝ := (∏ p ∈ S, ((p : ℕ) - 1)) / ((∏ p ∈ S, (p : ℕ)) : ℕ)
    let μ := ∑ x : ZMod m, π x *
      (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0)
    (1 - (1 - α) * c) * μ = α * c := by
  let : NeZero m := ⟨hm.ne_zero⟩
  let (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let (p : m.primeFactors) : NeZero (p : ℕ) := ⟨(Fact.out : (p : ℕ).Prime).ne_zero⟩
  classical
  let e := squarefreeCRT hm
  have he := product_support_moment Subtype.val α (π ∘ e.symm)
    (transport_stationary e hπ) S
  dsimp at he ⊢
  have hs := e.toEquiv.sum_comp (fun x => (π ∘ e.symm) x *
    ((if ∀ p ∈ S, x p ≠ 0 then 1 else 0) : ℝ))
  simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    RingEquiv.symm_apply_apply] at hs
  change _ * (∑ x : ZMod m, π x * (if ∀ p ∈ S, e x p ≠ 0 then 1 else 0)) = _
  rw [hs]
  exact he


private def primeProduct {m : ℕ} (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, (p : ℕ)

private def predecessorProduct {m : ℕ} (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, ((p : ℕ) - 1)

private theorem primeProduct_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < primeProduct S :=
  prod_pos fun p _ => (Nat.prime_of_mem_primeFactors p.property).pos

private theorem predecessorProduct_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < predecessorProduct S :=
  prod_pos fun p _ => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors p.property).one_lt

private theorem predecessorProduct_lt {m : ℕ} {S : Finset m.primeFactors} (hS : S.Nonempty) :
    predecessorProduct S < primeProduct S :=
  prod_lt_prod_of_nonempty₀
    (fun p _ => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors p.property).one_lt)
    (fun p _ => Nat.sub_lt (Nat.prime_of_mem_primeFactors p.property).pos Nat.zero_lt_one) hS

private def linear {m : ℕ} (S : Finset m.primeFactors) : ℤ[X] :=
  C ((primeProduct S : ℤ) - predecessorProduct S) + C (predecessorProduct S : ℤ) * X

private def root {m : ℕ} (S : Finset m.primeFactors) : ℚ :=
  1 - (primeProduct S : ℚ) / predecessorProduct S

private theorem root_injective (m : ℕ) : Function.Injective (root (m := m)) := by
  classical
  intro A B h
  have hrat : (primeProduct A : ℚ) / predecessorProduct A =
      (primeProduct B : ℚ) / predecessorProduct B := by simpa [root] using h
  have hmul : primeProduct A * predecessorProduct B =
      primeProduct B * predecessorProduct A := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast (predecessorProduct_pos A).ne')
      (by exact_mod_cast (predecessorProduct_pos B).ne')).mp hrat
  by_contra hne
  let L := A \ B
  let M := B \ A
  let C := A ∩ B
  have hA : L ∪ C = A := by ext i; simp [L, C]; tauto
  have hB : M ∪ C = B := by ext i; simp [M, C]; tauto
  have hLA : Disjoint L C := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  have hMB : Disjoint M C := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  have he : primeProduct L * predecessorProduct M =
      primeProduct M * predecessorProduct L := by
    have hA' : primeProduct A = primeProduct L * primeProduct C := by
      rw [← hA]; exact prod_union hLA
    have hB' : primeProduct B = primeProduct M * primeProduct C := by
      rw [← hB]; exact prod_union hMB
    have hA'' : predecessorProduct A = predecessorProduct L * predecessorProduct C := by
      rw [← hA]; exact prod_union hLA
    have hB'' : predecessorProduct B = predecessorProduct M * predecessorProduct C := by
      rw [← hB]; exact prod_union hMB
    rw [hA', hB', hA'', hB''] at hmul
    apply mul_right_cancel₀ (mul_ne_zero (primeProduct_pos C).ne'
      (predecessorProduct_pos C).ne')
    calc
      _ = (primeProduct L * primeProduct C) *
          (predecessorProduct M * predecessorProduct C) := by ac_rfl
      _ = (primeProduct M * primeProduct C) *
          (predecessorProduct L * predecessorProduct C) := hmul
      _ = _ := by ac_rfl
  have hn : (L ∪ M).Nonempty := by
    by_contra hn
    apply hne
    have hem := not_nonempty_iff_eq_empty.mp hn
    ext i
    constructor
    · intro hi
      by_contra hj
      have : i ∈ L ∪ M := mem_union_left _ (mem_sdiff.mpr ⟨hi, hj⟩)
      simp [hem] at this
    · intro hi
      by_contra hj
      have : i ∈ L ∪ M := mem_union_right _ (mem_sdiff.mpr ⟨hi, hj⟩)
      simp [hem] at this
  let q := (L ∪ M).max' hn
  have hq := (L ∪ M).max'_mem hn
  have hqprime := Nat.prime_of_mem_primeFactors q.property
  have hle (p : m.primeFactors) (hp : p ∈ L ∪ M) : (p : ℕ) ≤ q :=
    (L ∪ M).le_max' p hp
  have hnotPred (S : Finset m.primeFactors) (hS : S ⊆ L ∪ M) :
      ¬ (q : ℕ) ∣ predecessorProduct S := by
    intro hd
    obtain ⟨p, hp, hdiv⟩ := (hqprime.prime.dvd_finsetProd_iff _).mp hd
    have hp' := Nat.prime_of_mem_primeFactors p.property
    have hsmall : (p : ℕ) - 1 < (q : ℕ) := by
      have := hle p (hS hp)
      have := hp'.pos
      omega
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) hdiv)
  have hnotPrime (S : Finset m.primeFactors) (hS : q ∉ S) :
      ¬ (q : ℕ) ∣ primeProduct S := by
    intro hd
    obtain ⟨p, hp, hdiv⟩ := (hqprime.prime.dvd_finsetProd_iff _).mp hd
    exact hS ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqprime
      (Nat.prime_of_mem_primeFactors p.property)).mp hdiv) : q = p).symm ▸ hp)
  rcases mem_union.mp hq with hqL | hqM
  · have hd : (q : ℕ) ∣ primeProduct M * predecessorProduct L := he ▸
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ hqL) _
    exact (hqprime.dvd_mul.mp hd).elim
      (hnotPrime M (fun hqM => (mem_sdiff.mp hqL).2 (mem_sdiff.mp hqM).1))
      (hnotPred L subset_union_left)
  · have hd : (q : ℕ) ∣ primeProduct L * predecessorProduct M := he.symm ▸
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ hqM) _
    exact (hqprime.dvd_mul.mp hd).elim
      (hnotPrime L (fun hqL => (mem_sdiff.mp hqM).2 (mem_sdiff.mp hqL).1))
      (hnotPred M subset_union_right)


/-- A polynomial with coefficients in the specified ring clears the stationary law if every
state has a numerator over the same ring throughout the parameter interval. -/
def Clears (R A : Type*) [CommRing R] [Fintype R] [DecidableEq R] [CommRing A]
    (f : A →+* ℝ) (D : A[X]) : Prop :=
  ∀ x : R, ∃ N : A[X], ∀ (α : ℝ) (π : R → ℝ), 0 < α → α ≤ 1 →
    Stationary α π → eval₂ f α D * π x = eval₂ f α N

private def evalInt (α : ℝ) : ℤ[X] →+* ℝ :=
  eval₂RingHom (Int.castRingHom ℝ) α

private def toRat : ℤ[X] →+* ℚ[X] :=
  mapRingHom (Int.castRingHom ℚ)

private theorem evalReal_toRat (α : ℝ) (D : ℤ[X]) :
    evalReal α (toRat D) = evalInt α D := by
  have h : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext n
    simp
  simp [evalReal, toRat, evalInt, eval₂_map, h]

private theorem eq_of_evalReal {P Q : ℚ[X]}
    (h : ∀ α : ℝ, 0 < α → α ≤ 1 → evalReal α P = evalReal α Q) : P = Q := by
  apply (Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by exact zero_lt_one)).mono ?_
  intro α hα
  simpa [evalReal, eval_map] using h α hα.1 hα.2.le

private theorem eval_linear {m : ℕ} (S : Finset m.primeFactors) (α : ℝ) :
    evalInt α (linear S) =
      (primeProduct S : ℝ) - predecessorProduct S + predecessorProduct S * α := by
  simp [evalInt, linear]

private theorem eval_linear_root {m : ℕ} (S : Finset m.primeFactors) :
    (toRat (linear S)).eval (root S) = 0 := by
  have hu : (predecessorProduct S : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
  simp [toRat, linear, root]
  field_simp
  ring

private theorem squarefree_moment_linear {m : ℕ} [NeZero m] (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : Stationary α π) (S : Finset m.primeFactors) :
    evalInt α (linear S) * (∑ x : ZMod m, π x *
      (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0)) =
        α * (predecessorProduct S : ℝ) := by
  have h := squarefree_support_moment hm α π hπ S
  dsimp at h
  change (1 - (1 - α) * ((predecessorProduct S : ℝ) / primeProduct S)) * _ =
    α * ((predecessorProduct S : ℝ) / primeProduct S) at h
  have hM : (primeProduct S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeProduct_pos S).ne'
  have hh := congrArg (fun r : ℝ => (primeProduct S : ℝ) * r) h
  field_simp at hh
  rw [eval_linear]
  convert hh using 1
  ring

private theorem root_isRoot_of_clears {m : ℕ} [NeZero m] (hm : Squarefree m)
    {D : ℚ[X]} (hD : Clears (ZMod m) ℚ (Rat.castHom ℝ) D)
    {S : Finset m.primeFactors} (hS : S.Nonempty) :
    D.IsRoot (root S) := by
  classical
  choose N hN using hD
  let U := univ.filter (fun x : ZMod m => ∀ p ∈ S, squarefreeCRT hm x p ≠ 0)
  have hpoly : toRat (linear S) * (∑ x ∈ U, N x) =
      D * (C (predecessorProduct S : ℚ) * X) := by
    apply eq_of_evalReal
    intro α hα hα'
    obtain ⟨π, hπ⟩ := exists_stationary (R := ZMod m) α hα hα'
    have hμ := squarefree_moment_linear hm α π hπ S
    have hμ' : evalInt α (linear S) * (∑ x ∈ U, π x) =
        α * (predecessorProduct S : ℝ) := by
      simpa [U, sum_filter, mul_ite] using hμ
    have hs : evalReal α (∑ x ∈ U, N x) =
        evalReal α D * ∑ x ∈ U, π x := by
      rw [map_sum, mul_sum]
      exact sum_congr rfl fun x _ => (hN x α π hα hα' hπ).symm
    rw [map_mul, map_mul, evalReal_toRat, hs, mul_left_comm, hμ']
    simp [evalReal, mul_comm α]
  have hh := congrArg (Polynomial.eval (root S)) hpoly
  simp only [eval_mul, eval_linear_root, zero_mul, eval_C, eval_X] at hh
  have hroot : root S ≠ 0 := by
    have hlt : (predecessorProduct S : ℚ) < (primeProduct S : ℚ) := by
      exact_mod_cast predecessorProduct_lt hS
    have hpos : (0 : ℚ) < predecessorProduct S := by exact_mod_cast predecessorProduct_pos S
    unfold root
    exact (sub_neg.mpr ((lt_div_iff₀ hpos).mpr (by simpa using hlt))).ne
  exact (mul_eq_zero.mp hh.symm).resolve_right
    (mul_ne_zero (Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne') hroot)


/-- The monic product of the linear factors indexed by all nonempty prime subsets. -/
def rationalDenominator (m : ℕ) : ℚ[X] :=
  ∏ S ∈ (univ : Finset m.primeFactors).powerset.erase ∅, (X - C (root S))

private theorem rationalDenominator_dvd {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℚ[X]) (hD : Clears (ZMod m) ℚ (Rat.castHom ℝ) D) :
    rationalDenominator m ∣ D := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact pairwise_coprime_X_sub_C (root_injective m) hab
  · intro S hS
    exact (dvd_iff_isRoot).mpr
      (root_isRoot_of_clears hm hD (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))

private def support {m : ℕ} (hm : Squarefree m) (x : ZMod m) : Finset m.primeFactors :=
  univ.filter fun p => squarefreeCRT hm x p ≠ 0

private def supportClass {m : ℕ} [NeZero m] (hm : Squarefree m)
    (S : Finset m.primeFactors) : Finset (ZMod m) :=
  univ.filter fun x => support hm x = S

private theorem supportClass_card {m : ℕ} [NeZero m] (hm : Squarefree m)
    (S : Finset m.primeFactors) : (supportClass hm S).card = predecessorProduct S := by
  classical
  let (p : m.primeFactors) : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let e := squarefreeCRT hm
  let t (p : m.primeFactors) : Finset (ZMod (p : ℕ)) :=
    if p ∈ S then univ.erase 0 else {0}
  have he (x : ZMod m) : x ∈ supportClass hm S ↔ e x ∈ Fintype.piFinset t := by
    rw [Fintype.mem_piFinset, supportClass, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro h p
      have hp : p ∈ S ↔ e x p ≠ 0 := by simp [← h, support, e]
      by_cases hS : p ∈ S
      · simp [t, hS, hp.mp hS]
      · simp [t, hS, not_ne_iff.mp (mt hp.mpr hS)]
    · intro h
      ext p
      have hp := h p
      simp only [support, mem_filter, mem_univ, true_and]
      change e x p ≠ 0 ↔ _
      by_cases hS : p ∈ S
      · simpa [t, hS] using hp
      · simp [t, hS] at hp
        simp [hS, hp]
  calc
    _ = (Fintype.piFinset t).card := by
      refine card_bij' (fun x _ => e x) (fun x _ => e.symm x)
        (fun x hx => (he x).mp hx) (fun x hx => (he (e.symm x)).mpr (by simpa using hx))
        (fun x _ => e.symm_apply_apply x) (fun x _ => e.apply_symm_apply x)
    _ = _ := by
      rw [Fintype.card_piFinset, predecessorProduct,
        ← show univ.filter (fun p => p ∈ S) = S by ext p; simp, prod_filter]
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ S <;> simp [hp, t, ZMod.card]

private theorem principal_eq_of_support {m : ℕ} [NeZero m] (hm : Squarefree m)
    {x y : ZMod m} (h : support hm x = support hm y) : principal x = principal y := by
  classical
  let (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let e := squarefreeCRT hm
  have hs (a b : ZMod m) (hab : support hm a = support hm b) : a ∈ principal b := by
    refine (mem_principal a b).mpr ⟨e.symm (fun p => e a p / e b p), e.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply]
    funext p
    change e b p * (e a p / e b p) = e a p
    by_cases hb : e b p = 0
    · have ha : e a p = 0 := by
        by_contra ha
        have hp : p ∈ support hm a := by simpa [e, support] using ha
        rw [hab] at hp
        exact (mem_filter.mp hp).2 hb
      simp [ha, hb]
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb]
  exact Subset.antisymm (principal_subset (hs x y h)) (principal_subset (hs y x h.symm))

private theorem sum_supportClass {m : ℕ} [NeZero m] (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : Stationary α π) (x : ZMod m) :
    ∑ y ∈ supportClass hm (support hm x), π y =
      (predecessorProduct (support hm x) : ℝ) * π x := by
  calc
    _ = ∑ _y ∈ supportClass hm (support hm x), π x := by
      apply sum_congr rfl
      intro y hy
      exact stationary_fiber α π hπ (principal_eq_of_support hm (mem_filter.mp hy).2)
    _ = _ := by simp [supportClass_card]

private theorem sum_moment_classes {m : ℕ} [NeZero m] (hm : Squarefree m)
    (π : ZMod m → ℝ) (S : Finset m.primeFactors) :
    ∑ x : ZMod m, π x * (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0) =
      ∑ T ∈ univ.filter (fun T : Finset m.primeFactors => S ⊆ T),
        ∑ x ∈ supportClass hm T, π x := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  symm
  rw [show (univ.filter (fun x : ZMod m => ∀ p ∈ S, squarefreeCRT hm x p ≠ 0)) =
      univ.filter (fun x : ZMod m => S ⊆ support hm x) by
    ext x
    simp [support, Finset.subset_iff]]
  rw [← sum_fiberwise_of_maps_to (g := support hm)
    (t := univ.filter (fun T : Finset m.primeFactors => S ⊆ T))
    (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) π]
  apply sum_congr rfl
  intro T hT
  unfold supportClass
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hT).2, h⟩, And.right⟩


private theorem content_linear {m : ℕ} (S : Finset m.primeFactors) :
    (linear S).content = (Nat.gcd (primeProduct S) (predecessorProduct S) : ℤ) := by
  have hle : predecessorProduct S ≤ primeProduct S :=
    prod_le_prod fun p _ => Nat.sub_le (p : ℕ) 1
  have hdeg : (linear S).natDegree < 2 := by
    unfold linear
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt (by rw [natDegree_C]; decide)
    exact lt_of_le_of_lt natDegree_mul_le (by simp)
  have hr : range 2 = {0, 1} := by decide
  rw [content_eq_gcd_range_of_lt _ _ hdeg, hr, gcd_insert, gcd_singleton]
  have h0 : (linear S).coeff 0 = (primeProduct S : ℤ) - predecessorProduct S := by
    simp [linear, coeff_add]
  have h1 : (linear S).coeff 1 = (predecessorProduct S : ℤ) := by
    simp [linear, coeff_add]
  rw [h0, h1, show normalize (predecessorProduct S : ℤ) = _ from
    Int.normalize_of_nonneg (Int.natCast_nonneg _), ← Int.coe_gcd, ← Int.natCast_sub hle,
    Int.gcd_natCast_natCast,
    Nat.gcd_sub_self_left hle]

private def nonemptySubsets (m : ℕ) : Finset (Finset m.primeFactors) :=
  (univ : Finset m.primeFactors).powerset.erase ∅

private def topContent (m : ℕ) : ℤ :=
  (linear (univ : Finset m.primeFactors)).content

private def primitiveProduct (m : ℕ) : ℤ[X] :=
  ∏ S ∈ nonemptySubsets m, (linear S).primPart

/-- The positive-leading integral clearer, with one full-set content multiplier. -/
def integralDenominator (m : ℕ) : ℤ[X] :=
  C (topContent m) * primitiveProduct m

private theorem linear_dvd_integralDenominator {m : ℕ} {S : Finset m.primeFactors}
    (hS : S.Nonempty) : linear S ∣ integralDenominator m := by
  have hcontent : (linear S).content ∣ topContent m := by
    rw [topContent, content_linear, content_linear]
    exact_mod_cast Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (prod_dvd_prod_of_subset _ _ _ (subset_univ S)))
      ((Nat.gcd_dvd_right _ _).trans (prod_dvd_prod_of_subset _ _ _ (subset_univ S)))
  have hprim : (linear S).primPart ∣ primitiveProduct m :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hS.ne_empty, mem_powerset.mpr (subset_univ _)⟩)
  rw [eq_C_content_mul_primPart (linear S), integralDenominator]
  exact mul_dvd_mul (_root_.map_dvd C hcontent) hprim

private theorem eval_linear_pos {m : ℕ} (S : Finset m.primeFactors)
    (α : ℝ) (hα : 0 < α) : 0 < evalInt α (linear S) := by
  have hle : predecessorProduct S ≤ primeProduct S := by
    by_cases hS : S.Nonempty
    · exact (predecessorProduct_lt hS).le
    · have e := not_nonempty_iff_eq_empty.mp hS
      simp [e, primeProduct, predecessorProduct]
  rw [eval_linear]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hle))
    (mul_pos (by exact_mod_cast predecessorProduct_pos S) hα)

private theorem integral_clears {m : ℕ} [NeZero m] (hm : Squarefree m) :
    Clears (ZMod m) ℤ (Int.castRingHom ℝ) (integralDenominator m) := by
  classical
  intro x
  let T := support hm x
  let D := integralDenominator m
  let denom := (predecessorProduct T : ℝ)
  have hdenom : denom ≠ 0 := Nat.cast_ne_zero.mpr (predecessorProduct_pos T).ne'
  let Good (F : (ZMod m → ℝ) → ℝ) :=
    ∃ N : ℤ[X], ∀ (α : ℝ) (π : ZMod m → ℝ), 0 < α → α ≤ 1 →
      Stationary α π → evalInt α D * (F π / denom) = evalInt α N
  have hcum (S : Finset m.primeFactors) (hTS : T ⊆ S) : Good (fun π =>
      ∑ U ∈ univ.filter (fun U : Finset m.primeFactors => S ⊆ U),
        ∑ y ∈ supportClass hm U, π y) := by
    by_cases hS : S.Nonempty
    · obtain ⟨E, hE⟩ := linear_dvd_integralDenominator hS
      obtain ⟨k, hk⟩ : predecessorProduct T ∣ predecessorProduct S :=
        prod_dvd_prod_of_subset _ _ _ hTS
      refine ⟨E * (C (k : ℤ) * X), fun α π _ _ hπ => ?_⟩
      have hmoment := squarefree_moment_linear hm α π hπ S
      rw [sum_moment_classes hm π S] at hmoment
      rw [show D = linear S * E from hE, map_mul, map_mul, map_mul]
      rw [← mul_div_assoc, mul_right_comm, hmoment, hk, Nat.cast_mul]
      have hC : evalInt α (C (k : ℤ)) = (k : ℝ) := by simp [evalInt]
      have hX : evalInt α X = α := by simp [evalInt]
      rw [hC, hX]
      change _ / (predecessorProduct T : ℝ) = _
      field_simp [show (predecessorProduct T : ℝ) ≠ 0 from hdenom]
    · have hS' := not_nonempty_iff_eq_empty.mp hS
      have hT' : T = ∅ := by simpa [hS'] using hTS
      refine ⟨D, fun α π _ _ hπ => ?_⟩
      dsimp only
      rw [← sum_moment_classes hm π S]
      simp [hS', denom, hT', predecessorProduct, hπ.2.1]
  have hexact (S : Finset m.primeFactors) (hTS : T ⊆ S) :
      Good (fun π => ∑ y ∈ supportClass hm S, π y) := by
    induction S using (measure (fun V : Finset m.primeFactors =>
      Fintype.card m.primeFactors - V.card)).wf.induction with
    | h S ih =>
      obtain ⟨N, hN⟩ := hcum S hTS
      let U := univ.filter (fun U : Finset m.primeFactors => S ⊂ U)
      have hq (U' : U) : Good (fun π => ∑ y ∈ supportClass hm U'.val, π y) :=
        ih U'.val (by
          have hlt := card_lt_card (mem_filter.mp U'.property).2
          have hle := card_le_univ U'.val
          change Fintype.card m.primeFactors - U'.val.card < Fintype.card m.primeFactors - S.card
          omega) (hTS.trans (mem_filter.mp U'.property).2.subset)
      choose Q hQ using hq
      refine ⟨N - ∑ U' : U, Q U', fun α π hα hα' hπ => ?_⟩
      have hf : univ.filter (fun U' : Finset m.primeFactors => S ⊆ U') = insert S U := by
        ext V
        simp only [mem_filter, mem_univ, true_and, mem_insert, U]
        exact ⟨fun h => if he : S = V then Or.inl he.symm else Or.inr (lt_of_le_of_ne h he),
          fun h => h.elim (fun he => he ▸ subset_rfl) (fun hv => hv.subset)⟩
      have hnot : S ∉ U := by simp [U]
      have h := hN α π hα hα' hπ
      dsimp only at h ⊢
      rw [hf, sum_insert hnot, add_div, mul_add] at h
      have hsum : evalInt α D * ((∑ V ∈ U, ∑ y ∈ supportClass hm V, π y) / denom) =
          evalInt α (∑ V : U, Q V) := by
        rw [sum_div, mul_sum, map_sum,
          ← sum_coe_sort U (fun V => evalInt α D * ((∑ y ∈ supportClass hm V, π y) / denom))]
        exact sum_congr rfl fun V _ => hQ V α π hα hα' hπ
      rw [map_sub, ← hsum, ← h, add_sub_cancel_right]
  obtain ⟨N, hN⟩ := hexact T subset_rfl
  refine ⟨N, fun α π hα hα' hπ => ?_⟩
  have h := hN α π hα hα' hπ
  dsimp only at h
  rw [sum_supportClass hm α π hπ x] at h
  change _ * (denom * π x / denom) = _ at h
  rw [mul_div_cancel_left₀ _ hdenom] at h
  exact h


private theorem content_linear_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < (linear S).content := by
  rw [content_linear]
  exact_mod_cast Nat.gcd_pos_of_pos_left _ (primeProduct_pos S)

private theorem eq_of_evalInt {P Q : ℤ[X]}
    (h : ∀ α : ℝ, 0 < α → α ≤ 1 → evalInt α P = evalInt α Q) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply eq_of_evalReal
  intro α hα hα'
  change evalReal α (toRat P) = evalReal α (toRat Q)
  rw [evalReal_toRat, evalReal_toRat]
  exact h α hα hα'

private theorem content_dvd_of_clears {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℤ[X]) (hD : Clears (ZMod m) ℤ (Int.castRingHom ℝ) D) :
    topContent m ∣ D.content := by
  obtain ⟨N, hN⟩ := hD 1
  let S : Finset m.primeFactors := univ
  have hsupport : support hm (1 : ZMod m) = S := by
    let (p : m.primeFactors) : Fact (p : ℕ).Prime :=
      ⟨Nat.prime_of_mem_primeFactors p.property⟩
    ext p
    simp [support, S]
  have hpoly : linear S * N = D * X := by
    apply eq_of_evalInt
    intro α hα hα'
    obtain ⟨π, hπ⟩ := exists_stationary (R := ZMod m) α hα hα'
    have hμ := squarefree_moment_linear hm α π hπ S
    rw [sum_moment_classes hm π S] at hμ
    have hU : univ.filter (fun U : Finset m.primeFactors => S ⊆ U) = {S} := by
      ext U
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      change univ ⊆ U ↔ U = univ
      exact ⟨fun h => Subset.antisymm (subset_univ U) h, fun h => h ▸ subset_rfl⟩
    rw [hU, sum_singleton] at hμ
    have hclass := sum_supportClass hm α π hπ (1 : ZMod m)
    rw [hsupport] at hclass
    rw [hclass, mul_left_comm] at hμ
    have hpre : (predecessorProduct S : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
    have hstate : evalInt α (linear S) * π 1 = α := mul_left_cancel₀ hpre (hμ.trans (mul_comm _ _))
    have hN' : evalInt α D * π 1 = evalInt α N := hN α π hα hα' hπ
    rw [map_mul, map_mul, ← hN', mul_left_comm, hstate]
    simp [evalInt]
  have h := congrArg Polynomial.content hpoly
  rw [content_mul, content_mul, content_X, mul_one] at h
  exact h ▸ dvd_mul_right _ _

private theorem primitive_image (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧ toRat (primitiveProduct m) = C c * rationalDenominator m := by
  classical
  let b (S : Finset m.primeFactors) : ℚ := (predecessorProduct S : ℚ) / (linear S).content
  have hb (S : Finset m.primeFactors) : 0 < b S :=
    div_pos (by exact_mod_cast predecessorProduct_pos S)
      (by exact_mod_cast content_linear_pos S)
  have hl (S : Finset m.primeFactors) :
      toRat (linear S) = C (predecessorProduct S : ℚ) * (X - C (root S)) := by
    have hu : (predecessorProduct S : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
    have he : (predecessorProduct S : ℚ) * root S =
        (predecessorProduct S : ℚ) - primeProduct S := by
      unfold root
      field_simp
    have hC (z : ℤ) : toRat (C z) = C (z : ℚ) := by simp [toRat]
    have hX : toRat X = X := by simp [toRat]
    rw [linear, map_add, map_mul, hC, hC, hX, mul_sub, ← C_mul, he]
    push_cast
    simp only [map_sub]
    ring
  have hp (S : Finset m.primeFactors) :
      toRat (linear S).primPart = C (b S) * (X - C (root S)) := by
    let g : ℚ := (linear S).content
    have hg : g ≠ 0 := by
      dsimp [g]
      exact_mod_cast (content_linear_pos S).ne'
    have hC : toRat (C (linear S).content) = C g := by simp [toRat, g]
    have he := congrArg toRat (eq_C_content_mul_primPart (linear S))
    rw [map_mul, hC, hl] at he
    apply mul_left_cancel₀ (C_ne_zero.mpr hg)
    rw [← he, ← mul_assoc, ← C_mul]
    simp [b, g, hg, mul_comm g]
  refine ⟨∏ S ∈ nonemptySubsets m, b S, prod_pos fun S _ => hb S, ?_⟩
  rw [primitiveProduct, map_prod, rationalDenominator]
  simp_rw [hp, prod_mul_distrib, ← map_prod]
  rfl

private theorem integral_image (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧ toRat (integralDenominator m) = C c * rationalDenominator m := by
  obtain ⟨b, hb, he⟩ := primitive_image m
  have hg : (0 : ℚ) < topContent m := by exact_mod_cast content_linear_pos (univ : Finset m.primeFactors)
  refine ⟨(topContent m : ℚ) * b, mul_pos hg hb, ?_⟩
  have hC : toRat (C (topContent m)) = C (topContent m : ℚ) := by simp [toRat]
  rw [integralDenominator, map_mul, hC, he, ← mul_assoc, ← C_mul]

private theorem rational_clears {m : ℕ} [NeZero m] (hm : Squarefree m) :
    Clears (ZMod m) ℚ (Rat.castHom ℝ) (rationalDenominator m) := by
  obtain ⟨c, hc, he⟩ := integral_image m
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  intro x
  obtain ⟨N, hN⟩ := integral_clears hm x
  refine ⟨C c⁻¹ * toRat N, fun α π hα hα' hπ => ?_⟩
  have h := hN α π hα hα' hπ
  change evalReal α (rationalDenominator m) * π x = evalReal α (C c⁻¹ * toRat N)
  have h' := congrArg (evalReal α) he
  rw [evalReal_toRat, map_mul] at h'
  have hC (z : ℚ) : evalReal α (C z) = (z : ℝ) := by simp [evalReal]
  rw [hC] at h'
  change evalInt α (integralDenominator m) * π x = evalInt α N at h
  rw [h', mul_assoc] at h
  rw [map_mul, hC, Rat.cast_inv, evalReal_toRat, ← h, inv_mul_cancel_left₀ hc']

private theorem primitiveProduct_primitive (m : ℕ) : (primitiveProduct m).IsPrimitive := by
  unfold primitiveProduct
  apply isPrimitive_iff_content_eq_one.mpr
  induction nonemptySubsets m using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, content_mul, content_primPart, ih, mul_one]

private theorem integralDenominator_dvd {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℤ[X]) (hD : Clears (ZMod m) ℤ (Int.castRingHom ℝ) D) :
    integralDenominator m ∣ D := by
  have hcd := content_dvd_of_clears hm D hD
  obtain ⟨Q, hQ⟩ := dvd_content_iff_C_dvd.mp hcd
  have hrat : Clears (ZMod m) ℚ (Rat.castHom ℝ) (toRat D) := by
    intro x
    obtain ⟨N, hN⟩ := hD x
    refine ⟨toRat N, fun α π hα hα' hπ => ?_⟩
    change evalReal α (toRat D) * π x = evalReal α (toRat N)
    rw [evalReal_toRat, evalReal_toRat]
    exact hN α π hα hα' hπ
  have hd := rationalDenominator_dvd hm _ hrat
  obtain ⟨c, hc, he⟩ := primitive_image m
  have hC : toRat (C (topContent m)) = C (topContent m : ℚ) := by simp [toRat]
  have hg : (topContent m : ℚ) ≠ 0 := by
    change ((linear (univ : Finset m.primeFactors)).content : ℚ) ≠ 0
    exact_mod_cast (content_linear_pos (univ : Finset m.primeFactors)).ne'
  rw [hQ, map_mul, hC, dvd_C_mul hg] at hd
  have hp : toRat (primitiveProduct m) ∣ toRat Q := by
    rw [he, C_mul_dvd]
    · exact hd
    · exact hc.ne'
  have hq : primitiveProduct m ∣ Q :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (primitiveProduct_primitive m)).mpr hp
  rw [integralDenominator, hQ]
  exact mul_dvd_mul_left _ hq


private theorem integralDenominator_leadingCoeff_pos (m : ℕ) :
    0 < (integralDenominator m).leadingCoeff := by
  unfold integralDenominator primitiveProduct
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod]
  refine mul_pos (content_linear_pos _) (prod_pos fun S _ => ?_)
  have hu : (predecessorProduct S : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
  have hlead : (linear S).leadingCoeff = (predecessorProduct S : ℤ) := by
    unfold linear
    rw [leadingCoeff_add_of_degree_lt (degree_C_lt_degree_C_mul_X hu),
      leadingCoeff_C_mul_X]
  have h := congrArg leadingCoeff (eq_C_content_mul_primPart (linear S))
  rw [hlead, leadingCoeff_mul, leadingCoeff_C] at h
  exact pos_of_mul_pos_right (h ▸ (by exact_mod_cast predecessorProduct_pos S))
    (content_linear_pos S).le

/-- For every positive squarefree modulus the displayed monic rational polynomial and
positive-leading integral polynomial clear the chain and divide every corresponding clearer. -/
theorem squarefree_denominators {m : ℕ} (hm : Squarefree m) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    (rationalDenominator m).Monic ∧
      Clears (ZMod m) ℚ (Rat.castHom ℝ) (rationalDenominator m) ∧
      (∀ D : ℚ[X], Clears (ZMod m) ℚ (Rat.castHom ℝ) D → rationalDenominator m ∣ D) ∧
      0 < (integralDenominator m).leadingCoeff ∧
      Clears (ZMod m) ℤ (Int.castRingHom ℝ) (integralDenominator m) ∧
      (∀ D : ℤ[X], Clears (ZMod m) ℤ (Int.castRingHom ℝ) D → integralDenominator m ∣ D) := by
  let : NeZero m := ⟨hm.ne_zero⟩
  exact ⟨monic_prod_X_sub_C _ _, rational_clears hm, rationalDenominator_dvd hm,
    integralDenominator_leadingCoeff_pos m, integral_clears hm, integralDenominator_dvd hm⟩

end

end D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
