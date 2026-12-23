/- GID: D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result; premises=D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.small_permanents_coprime
   digest: Vandermonde arrangements for small full generator orders. -/

/- admission_basis: escape-witness (GitHub #38571)
   The alternating scaled determinant factors through the Vandermonde permanent.
   The three permanent coprimality premises feed the small-order arrangements. -/

/- The §3.9 escape audit for the supporting theorems is unfinished.
   See https://github.com/the-omega-institute/trureturing/issues/41053. -/

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven

open scoped BigOperators

/-- The unsigned sum of the Vandermonde determinant's monomials. -/
def vandermondePermanent {R : Type*} [CommSemiring R] {n : ℕ} (b : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, b (σ j) ^ j.val

/-- Alternating the scaled Vandermonde factors out the unscaled determinant. -/
private theorem alternating_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (b u : Fin n → R) :
    (∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤ) : R) *
        (Matrix.vandermonde (fun i => b i * u (π i))).det) =
    (Matrix.vandermonde u).det * vandermondePermanent b := by
  classical
  simp only [Matrix.det_apply', Matrix.vandermonde_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.mul_sum, vandermondePermanent]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  let w : R := ∏ j : Fin n, b (σ j) ^ j.val
  change (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : R) *
      (((Equiv.Perm.sign σ : ℤ) : R) *
        (w * ∏ j : Fin n, u (π (σ j)) ^ j.val))) =
    (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : R) *
      ∏ j : Fin n, u (τ j) ^ j.val) * w
  rw [Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
    Units.val_mul, Int.cast_mul]
  ac_rfl

/-- A nonzero unsigned sum ensures at least one injective scaled permutation. -/
private theorem exists_injective_mul_perm {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (b u : Fin n → R) (hu : Function.Injective u)
    (hb : vandermondePermanent b ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), Function.Injective (fun i => b i * u (π i)) := by
  classical
  by_contra! h
  have hz (π : Equiv.Perm (Fin n)) :
      (Matrix.vandermonde (fun i => b i * u (π i))).det = 0 := by
    by_contra hne
    exact h π (Matrix.det_vandermonde_ne_zero_iff.mp hne)
  have he := alternating_vandermonde b u
  simp only [hz, mul_zero, Finset.sum_const_zero] at he
  exact (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hu) hb) he.symm

/-- Split the sum by the value of the permutation at the final exponent. -/
private theorem permanent_succ_succ {R : Type*} [CommSemiring R] {n : ℕ} (b : Fin (n + 2) → R) :
    vandermondePermanent b =
      ∑ i : Fin (n + 2), b i ^ (n + 1) *
        vandermondePermanent (fun j : Fin (n + 1) => b (i.succAbove j)) := by
  unfold vandermondePermanent
  let e := Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (finRotate (n + 2)))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Fin.prod_univ_castSucc, mul_comm]
  have rotate_castSucc (j : Fin (n + 1)) : finRotate (n + 2) j.castSucc = j.succ := by
    apply Fin.ext
    exact coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)
  simp only [e, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
    Equiv.Perm.decomposeFin'_symm, finRotate_last, Equiv.Perm.decomposeFin'Symm_zero, Fin.val_last,
    rotate_castSucc, Equiv.Perm.decomposeFin'Symm_succ, Fin.val_castSucc]

private def permanentNat : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, b => ∑ i : Fin (n + 2), b i ^ (n + 1) *
      permanentNat (n + 1) (fun j => b (i.succAbove j))

private theorem permanent_eq_permanentNat : ∀ {n : ℕ} (b : Fin n → ℕ),
    vandermondePermanent b = permanentNat n b
  | 0, _ => by simp [vandermondePermanent, permanentNat]
  | 1, b => by simp [vandermondePermanent, permanentNat]
  | n + 2, b => by
    rw [permanent_succ_succ, permanentNat]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (b i ^ (n + 1) * ·) (permanent_eq_permanentNat _)

def block5 (i : Fin 5) : ℕ := i.val + 3

def block6 (i : Fin 6) : ℕ := if i = 0 then 1 else i.val + 2

def block7 (i : Fin 7) : ℕ := i.val + 1

private theorem small_order_prime {m : ℕ} (hm : 1 < m) (hlt : m < 49)
    (hcop : m.Coprime 210) : m.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.minFac_dvd m
  have hs := Nat.minFac_sq_le_self (show 0 < m by omega) hn
  have hl : m.minFac < 7 := by nlinarith
  have hh : m.minFac.Coprime 210 := hcop.coprime_dvd_left hd
  have htwo := hp.two_le
  interval_cases h : m.minFac <;> simp_all [Nat.Coprime]

private theorem cast_permanent {R : Type*} [CommSemiring R] {n : ℕ} (b : Fin n → ℕ) :
    vandermondePermanent (fun i => (b i : R)) = (vandermondePermanent (R := ℕ) b : R) := by
  simp only [vandermondePermanent, Nat.cast_sum, Nat.cast_prod, Nat.cast_pow]

/-- For a small full order, a coprime permanent suffices for the block. -/
private theorem arrange_small_block {m n : ℕ} (hm : 1 < m) (hlt : m < 49)
    (hcop : m.Coprime 210) (b : Fin n → ℕ)
    (hb : m.Coprime (vandermondePermanent b))
    (u : Fin n → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin n), Function.Injective
      (fun i => (b i : ZMod m) * (u (π i) : ZMod m)) := by
  let : Fact m.Prime := ⟨small_order_prime hm hlt hcop⟩
  apply exists_injective_mul_perm _ _ (Units.val_injective.comp hu)
  rw [cast_permanent, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hd
  exact (Nat.ne_of_gt hm) (Nat.eq_one_of_dvd_coprimes hb (dvd_refl _) hd)

section BlockPermanents

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem permanent_block5 : vandermondePermanent block5 = 1278576180 := by
  rw [permanent_eq_permanentNat]
  decide +kernel

private theorem permanent_block6 : vandermondePermanent block6 = 4324908733488 := by
  rw [permanent_eq_permanentNat]
  decide +kernel

private theorem permanent_block7 : vandermondePermanent block7 = 48587473295391744 := by
  rw [permanent_eq_permanentNat]
  decide +kernel

end BlockPermanents

private theorem coprime_block_values :
    ∀ m : Fin 49, m.val.Coprime 210 →
      m.val.Coprime 1278576180 ∧ m.val.Coprime 4324908733488 ∧
        m.val.Coprime 48587473295391744 := by decide

/-- The coprimality inputs for the three Vandermonde arrangements below. -/
theorem small_permanents_coprime (m : ℕ) (hlt : m < 49) (hcop : m.Coprime 210) :
    m.Coprime (vandermondePermanent block5) ∧
      m.Coprime (vandermondePermanent block6) ∧
      m.Coprime (vandermondePermanent block7) := by
  rw [permanent_block5, permanent_block6, permanent_block7]
  exact coprime_block_values ⟨m, hlt⟩ hcop

theorem arrange_small5 {m : ℕ} (hm : 1 < m) (hlt : m < 49) (hcop : m.Coprime 210)
    (u : Fin 5 → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin 5), Function.Injective
      (fun i => (block5 i : ZMod m) * (u (π i) : ZMod m)) :=
  arrange_small_block hm hlt hcop block5
    (small_permanents_coprime m hlt hcop).1 u hu

theorem arrange_small6 {m : ℕ} (hm : 1 < m) (hlt : m < 49) (hcop : m.Coprime 210)
    (u : Fin 6 → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin 6), Function.Injective
      (fun i => (block6 i : ZMod m) * (u (π i) : ZMod m)) :=
  arrange_small_block hm hlt hcop block6
    (small_permanents_coprime m hlt hcop).2.1 u hu

theorem arrange_small7 {m : ℕ} (hm : 1 < m) (hlt : m < 49) (hcop : m.Coprime 210)
    (u : Fin 7 → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin 7), Function.Injective
      (fun i => (block7 i : ZMod m) * (u (π i) : ZMod m)) :=
  arrange_small_block hm hlt hcop block7
    (small_permanents_coprime m hlt hcop).2.2 u hu

end D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
