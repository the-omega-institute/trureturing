/- GID: D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Characterize cyclic integer tilings by divisor exclusion and cardinality. -/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Aut
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Abel

/-!
# Cyclic divisor exclusion

A factorization means that the addition map from the two factors is bijective.
Frobenius in the group algebra gives a finite form of Tijdeman's dilation
lemma (Coven–Meyerowitz, Lemma 2.2). The divisor exclusion criterion is Sands,
Theorem 3.
-/

namespace BKTCyclic

open Function
open scoped BigOperators

local notation "GroupAlgebra" p:max G:max => AddMonoidAlgebra (ZMod p) G

/-- Prime dilation preserves unique representations when the prime misses the first factor size. -/
theorem bijective_prime_nsmul_add
    {G α β : Type*} [AddCommGroup G] [Fintype G] [Fintype α] [Fintype β]
    (f : α → G) (g : β → G) {p : ℕ} (hp : p.Prime)
    (hc : ¬ p ∣ Fintype.card α)
    (h : Bijective fun x : α × β => f x.1 + g x.2) :
    Bijective fun x : α × β => p • f x.1 + g x.2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (GroupAlgebra p G) p := ⟨fun n => by
    constructor
    · intro hn
      have hz := congrArg (fun x : GroupAlgebra p G => x.coeff 0) hn
      simpa [AddMonoidAlgebra.coeff_natCast, ZMod.natCast_eq_zero_iff] using hz
    · intro hn
      apply AddMonoidAlgebra.coeff_injective
      simp [AddMonoidAlgebra.coeff_natCast, (ZMod.natCast_eq_zero_iff n p).2 hn]⟩
  let δ (x : G) : GroupAlgebra p G := AddMonoidAlgebra.single x 1
  have hδ (x y : G) : δ x * δ y = δ (x + y) := by simp [δ]
  let s : GroupAlgebra p G := ∑ a, δ (f a)
  let t : GroupAlgebra p G := ∑ b, δ (g b)
  let all : GroupAlgebra p G := ∑ z : G, δ z
  have hst : s * t = all := by
    calc
      s * t = ∑ x : α × β, δ (f x.1 + g x.2) := by
        rw [Fintype.sum_prod_type]
        unfold s t
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, hδ]
      _ = all := (Equiv.ofBijective _ h).sum_comp δ
  have htranslate (x : G) : δ x * all = all := by
    simpa [all, Finset.mul_sum, hδ] using Equiv.sum_comp (Equiv.addLeft x) δ
  have hsall : s * all = (Fintype.card α : GroupAlgebra p G) * all := by
    simp [s, Finset.sum_mul, htranslate, nsmul_eq_mul]
  have hpow (k : ℕ) : s ^ k * all = (Fintype.card α : GroupAlgebra p G) ^ k * all := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hsall, mul_left_comm (s ^ k), ih, ← mul_assoc, ← pow_succ']
  have hfrob : s ^ p = ∑ a, δ (p • f a) := by
    rw [show s = ∑ a, δ (f a) from rfl, sum_pow_char]
    simp [δ, AddMonoidAlgebra.single_pow]
  have hcoeff (z : G) : all.coeff z = 1 := by
    simp [all, δ, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hconv :
      (∑ a, δ (p • f a)) * t = (Fintype.card α : GroupAlgebra p G) ^ (p - 1) * all := by
    have hexp := congrArg (fun k : ℕ => s ^ k) (Nat.sub_add_cancel hp.one_le).symm
    rw [← hfrob, hexp, pow_succ, mul_assoc, hst, hpow]
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_,
    Fintype.card_congr (Equiv.ofBijective _ h)⟩
  intro z
  by_contra hz
  have hzero : ((∑ a, δ (p • f a)) * t).coeff z = 0 := by
    rw [Finset.sum_mul]
    simp only [t, Finset.mul_sum, hδ, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, δ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    exact ite_eq_right (fun he => hz ⟨(a, b), he⟩)
  have hscalar :
      (Fintype.card α : GroupAlgebra p G) ^ (p - 1) =
        AddMonoidAlgebra.single 0 ((Fintype.card α : ZMod p) ^ (p - 1)) := by
    have hcast : (Fintype.card α : GroupAlgebra p G) =
        AddMonoidAlgebra.single 0 (Fintype.card α : ZMod p) :=
      AddMonoidAlgebra.coeff_injective (AddMonoidAlgebra.coeff_natCast _)
    rw [hcast, AddMonoidAlgebra.single_pow, nsmul_zero]
  rw [hconv, hscalar, AddMonoidAlgebra.coeff_single_zero_mul, hcoeff, mul_one] at hzero
  exact (pow_ne_zero _ (fun hzero' => hc ((ZMod.natCast_eq_zero_iff _ _).1 hzero'))) hzero

/-- The arithmetic label of a cyclic difference, using its canonical representative. -/
def differenceGcd {M : ℕ} (x : ZMod M) : ℕ := x.val.gcd M

theorem differenceGcd_eq_iff_addOrderOf_eq {M : ℕ} [NeZero M] (x y : ZMod M) :
    differenceGcd x = differenceGcd y ↔ addOrderOf x = addOrderOf y := by
  have horder (z : ZMod M) : addOrderOf z = M / differenceGcd z := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [ZMod.addOrderOf_coe _ (NeZero.ne M), Nat.gcd_comm]
    rfl
  constructor
  · intro h
    rw [horder, horder, h]
  · intro h
    have hmul (z : ZMod M) : differenceGcd z * addOrderOf z = M := by
      rw [horder]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hpos : 0 < addOrderOf y := by
      rw [horder]
      exact Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) (Nat.gcd_dvd_right _ _))
        (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (NeZero.ne M)))
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← h, hmul, h, hmul]

/-- Elements of the same additive order lie in the same unit orbit. -/
theorem exists_unit_mul_eq_of_addOrderOf_eq {M : ℕ} [NeZero M] {x y : ZMod M}
    (h : addOrderOf x = addOrderOf y) : ∃ u : (ZMod M)ˣ, (u : ZMod M) * x = y := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨e, he, _, ⟨v, rfl⟩, hy⟩ := ZMod.eq_unit_mul_divisor y
  have horder (w : (ZMod M)ˣ) (k : ℕ) (hk : k ∣ M) :
      addOrderOf ((w : ZMod M) * (k : ZMod M)) = M / k := by
    calc
      _ = addOrderOf (k : ZMod M) :=
        (Multiplicative.toAdd (AddAut.mulLeft w)).addOrderOf_eq _
      _ = M / k := by rw [ZMod.addOrderOf_coe _ (NeZero.ne M), Nat.gcd_eq_right hk]
  rw [hx, hy, horder u d hd, horder v e he] at h
  have hdiv : 0 < M / e :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) he)
      (Nat.pos_of_ne_zero (fun h => NeZero.ne M (Nat.zero_dvd.mp (h ▸ he))))
  have hde : d = e := by
    apply Nat.eq_of_mul_eq_mul_right hdiv
    rw [← h, Nat.mul_div_cancel' hd, h, Nat.mul_div_cancel' he]
  refine ⟨v * u⁻¹, ?_⟩
  rw [hx, hy, hde]
  simp [mul_assoc]

/-- The addition map on the two factors must give exactly one pair for each residue. -/
def Factors {M : ℕ} (A B : Finset (ZMod M)) : Prop :=
  Bijective fun x : A × B => (x.1 : ZMod M) + x.2

/-- No equal gcd labels on nonzero differences from the two factors. -/
def ExcludesMatchingDifferences {M : ℕ} (A B : Finset (ZMod M)) : Prop :=
  ∀ (a a' : A) (b b' : B), a ≠ a' → b ≠ b' →
    differenceGcd ((a : ZMod M) - (a' : ZMod M)) ≠
      differenceGcd ((b : ZMod M) - (b' : ZMod M))

private theorem excludes_of_unit_dilation {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : ∀ u : (ZMod M)ˣ, Injective fun x : A × B => (u : ZMod M) * x.1 + x.2) :
    ExcludesMatchingDifferences A B := by
  intro a a' b b' ha _ hd
  obtain ⟨u, hu⟩ := exists_unit_mul_eq_of_addOrderOf_eq ((differenceGcd_eq_iff_addOrderOf_eq _ _).1 hd)
  rw [mul_sub] at hu
  have hsum : (u : ZMod M) * a + b' = (u : ZMod M) * a' + b := by
    calc
      _ = ((u : ZMod M) * a - (u : ZMod M) * a') + ((u : ZMod M) * a' + b') := by abel
      _ = _ := by rw [hu]; abel
  exact ha (congrArg Prod.fst (@h u (a, b') (a', b) hsum))

private theorem injective_of_excludes {M : ℕ} {A B : Finset (ZMod M)}
    (h : ExcludesMatchingDifferences A B) :
    Injective fun x : A × B => (x.1 : ZMod M) + x.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hsum
  change (a : ZMod M) + b = (a' : ZMod M) + b' at hsum
  have hd : (a : ZMod M) - a' = (b' : ZMod M) - b := by
    calc
      _ = ((a : ZMod M) + b) - (a' + b) := by abel
      _ = _ := by rw [hsum]; abel
  by_cases ha : a = a'
  · subst a'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hsum))
  · have hb : b' ≠ b := by
      rintro rfl
      exact ha (Subtype.ext (add_right_cancel hsum))
    exact (h a a' b' b ha hb (congrArg differenceGcd hd)).elim

/-- Multiplying the first factor by any unit preserves the same complement. -/
theorem Factors.unit_dilate {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : Factors A B) (u : (ZMod M)ˣ) :
    Bijective fun x : A × B => (u : ZMod M) * x.1 + x.2 := by
  have hcard : A.card * B.card = M := by
    simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
      (Fintype.card_congr (Equiv.ofBijective _ h))
  have hnat (r : ℕ) : r.Coprime M →
      ∀ f : A → ZMod M, (Bijective fun x : A × B => f x.1 + x.2) →
        Bijective fun x : A × B => r • f x.1 + x.2 := by
    induction r using Nat.recOnMul with
    | zero =>
      intro hr f hf
      have hm := (Nat.coprime_zero_left M).1 hr
      have : Subsingleton (ZMod M) := by rw [hm]; infer_instance
      convert hf using 1
    | one =>
      intro _ f hf
      simpa using hf
    | prime p hp =>
      intro hr f hf
      have hndvd : ¬ p ∣ Fintype.card A := by
        rw [Fintype.card_coe]
        exact fun hd => (hp.coprime_iff_not_dvd.1 hr) (hcard ▸ hd.mul_right B.card)
      exact bijective_prime_nsmul_add f (fun b : B => (b : ZMod M)) hp hndvd hf
    | mul a b iha ihb =>
      intro hr f hf
      obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp hr
      simpa only [mul_nsmul] using ihb hb (fun x => a • f x) (iha ha f hf)
  simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using
    hnat (u : ZMod M).val (ZMod.val_coe_unit_coprime u) (fun a : A => (a : ZMod M)) h

open scoped Pointwise in
/-- Sands's divisor exclusion criterion for every positive cyclic modulus. -/
theorem factors_iff_card_and_excludes {M : ℕ} [NeZero M] (A B : Finset (ZMod M)) :
    Factors A B ↔ A.card * B.card = M ∧ ExcludesMatchingDifferences A B := by
  constructor
  · intro h
    refine ⟨?_, excludes_of_unit_dilation (fun u => (h.unit_dilate u).1)⟩
    simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
      (Fintype.card_congr (Equiv.ofBijective _ h))
  · rintro ⟨hcard, hexcludes⟩
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨injective_of_excludes hexcludes, ?_⟩
    simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card] using hcard

end BKTCyclic
