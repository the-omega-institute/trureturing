/- GID: D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionUnitSupplier
   mirror-E: none(waiver:specified-first-layer-unit-norm)
   anchors: []
   utility: none
   digest: Reflection averaging reduces the actual first-layer golden norm supplier to a smaller subfield. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

open scoped BigOperators
open Finset

namespace D5.S3.Arith.CyclotomicFields.ReflectionUnitSupplier

variable {U : Type*} [AddCommGroup U]

def comb (S : U →+ U) (p : ℕ) (h : ℕ) (b : U) : U :=
  ∑ i ∈ range p, ∑ j ∈ range i, S^[j+h] b

private theorem iter_sub_sum (S : U →+ U) (x : U) (i : ℕ) :
    S^[i] x - x = ∑ j ∈ range i, S^[j] (S x-x) := by
  let P := OrdinaryGoldenGenus.power S
  have hp (k : ℕ) (y : U) : P k y = S^[k] y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show P (k+1) y = S (P k y) from rfl,
        Function.iterate_succ_apply', ih]
  have ht (k : ℕ) (y : U) : OrdinaryGoldenGenus.trace S k y =
      ∑ j ∈ range k, S^[j] y := by
    induction k with
    | zero => simp [OrdinaryGoldenGenus.trace]
    | succ k ih =>
      rw [OrdinaryGoldenGenus.trace, ih, sum_range_succ, hp]
  have h := OrdinaryGoldenGenus.trace_is_difference S i x
  rw [ht, hp] at h
  rw [← h]
  change S (∑ j ∈ range i, S^[j] x) - (∑ j ∈ range i, S^[j] x) = _
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [iterate_map_sub, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private theorem fixed_conj_norm (S : U →+ U) (N : U →+ ℤ)
    (hN : ∀ y, N (S y)=N y) (k : ℕ) (x : U) :
    N (S^[k] x)=N x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hN, ih]

/-- Reduction of a golden norm certificate to an actual reflection-fixed
unit and one multiplicative p-th-power test in the full field. -/
theorem norm_iff_reflection_power (S R : U →+ U) (N : U →+ ℤ) (e : U) (p h : ℕ)
    (hp : 0<p) (hh : h+h=p+1) (he : N e = p) (hre : R e = -e)
    (hr : ∀ x, R (R x) = x) (hs : ∀ x, S^[p] x=x)
    (hconj : ∀ x, R (S^[h] x)=S^[p-h] (R x))
    (hN : ∀ x, N (S x)=N x) (hRN : ∀ x, N (R x)= -N x)
    (ht : ∀ y, (∑ i ∈ range p, S^[i] y)=N y • e) :
    (∃ y, N y=1) ↔ ∃ b y, R b=b ∧ (p : ℤ) • y=e-comb S p h b := by
  constructor
  · rintro ⟨y,hy⟩
    let z := (h:ℤ) • (y-R y)-e
    have hzN : N z = 1 := by
      dsimp [z]
      rw [map_sub,map_zsmul,map_sub,hRN,hy,he]
      change (h:ℤ)*(1- -1)-(p:ℤ)=1
      have H : (h:ℤ)+(h:ℤ)=(p:ℤ)+1 := by exact_mod_cast hh
      omega
    have hzR : R z = -z := by
      dsimp [z]
      rw [map_sub,map_zsmul,map_sub,hr,hre]
      rw [show R y-y = -(y-R y) by abel,smul_neg]
      abel
    let b := S^[h] z+R (S^[h] z)
    have hb : R b=b := by dsimp [b]; rw [map_add,hr,add_comm]
    have hSb : S^[h] b=S z-z := by
      dsimp [b]
      rw [iterate_map_add,hconj,← Function.iterate_add_apply,
        ← Function.iterate_add_apply,hh, Nat.add_sub_of_le (by omega : h≤p),
        hs, Function.iterate_succ_apply,hs,hzR,sub_eq_add_neg]
    have hc : comb S p h b= (∑ i ∈ range p, S^[i] z) - (p:ℤ) • z := by
      unfold comb
      simp only [Function.iterate_add_apply,hSb,← iter_sub_sum,sum_sub_distrib,
        sum_const,card_range,natCast_zsmul]
    refine ⟨b,z,hb,?_⟩
    rw [hc,ht,hzN,one_zsmul]
    abel
  · rintro ⟨b,y,hb,hy⟩
    have hz : N b=0 := by have h := hRN b; rw [hb] at h; omega
    have hc : N (comb S p h b)=0 := by
      unfold comb
      simp [map_sum,fixed_conj_norm S N hN,hz]
    have heq := congrArg N hy
    rw [map_zsmul,map_sub,he,hc,sub_zero,zsmul_eq_mul] at heq
    have hneq : (p:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
    exact ⟨y,mul_left_cancel₀ hneq (heq.trans (mul_one _).symm)⟩

#print axioms norm_iff_reflection_power
end D5.S3.Arith.CyclotomicFields.ReflectionUnitSupplier
