/- GID: D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Trace]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.claim; result=D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result; claim=D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.claim
   digest: Order 208 is incompatible with inverse trace zero and norm three over the field of order 625. -/

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D5.S3.Arith.FiniteFields.ChatterjeeSharmaTiwariQuarticRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

section CharacteristicFive

variable {K : Type*} [Field K] [CharP K 5]

private theorem factorization (z : K) :
    z ^ 3 * (1 + z) ^ 2 - 3 * (1 - z) ^ 2 =
      (z + 2) * (z ^ 4 + z ^ 2 + 1) := by
  have hfive : (5 : K) = 0 := CharP.cast_eq_zero K 5
  linear_combination (-z ^ 2 + z - 1) * hfive

private theorem eq_three_or_pow_six_eq_one {z : K} (hnorm : z ^ 13 = 3)
    (htrace : z ^ 5 * (1 - z) = 1 + z) : z = 3 ∨ z ^ 6 = 1 := by
  have hzero : z ^ 3 * (1 + z) ^ 2 - 3 * (1 - z) ^ 2 = 0 := by
    rw [← htrace]
    calc
      _ = (z ^ 13 - 3) * (1 - z) ^ 2 := by ring
      _ = 0 := by rw [hnorm, sub_self, zero_mul]
  rcases mul_eq_zero.mp ((factorization z).symm.trans hzero) with h | h
  · left
    have hfive : (5 : K) = 0 := CharP.cast_eq_zero K 5
    linear_combination h - hfive
  · right
    linear_combination (z ^ 2 - 1) * h

private theorem no_order52_of_reduced_equalities {z : K} (horder : orderOf z = 52)
    (hnorm : z ^ 13 = 3) (htrace : z ^ 5 * (1 - z) = 1 + z) : False := by
  rcases eq_three_or_pow_six_eq_one hnorm htrace with hthree | hsix
  · have hfour : z ^ 4 = 1 := by
      rw [hthree]
      have hfive : (5 : K) = 0 := CharP.cast_eq_zero K 5
      linear_combination 16 * hfive
    exact pow_ne_one_of_lt_orderOf (by decide) (by rw [horder]; decide) hfour
  · exact pow_ne_one_of_lt_orderOf (by decide) (by rw [horder]; decide) hsix

/-- In characteristic five, an element of order 208 cannot satisfy the quartic
Frobenius norm and inverse trace equalities for the prescribed pair `(0, 3)`. -/
private theorem no_order208_of_frobenius_equalities {x : K} (horder : orderOf x = 208)
    (hnorm : x ^ 156 = 3)
    (htrace : x⁻¹ + (x⁻¹) ^ 5 + (x⁻¹) ^ 25 + (x⁻¹) ^ 125 = 0) : False := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, orderOf_zero] at horder
    contradiction
  let z : K := (x⁻¹) ^ 4
  let u : Kˣ := Units.mk0 x hx
  have hu : orderOf u = 208 := (orderOf_units (y := u)).symm.trans horder
  have hzorder : orderOf z = 52 := by
    change orderOf (↑(u⁻¹ ^ 4) : K) = 52
    rw [orderOf_units, orderOf_pow' (n := 4) _ (by decide), orderOf_inv, hu]
    decide
  have hx208 : x ^ 208 = 1 := horder ▸ pow_orderOf_eq_one x
  have hz13 : z ^ 13 = 3 := by
    change ((x⁻¹) ^ 4) ^ 13 = 3
    rw [← pow_mul]
    change (x⁻¹) ^ (208 - 156) = 3
    rw [inv_pow_sub₀ (m := 208) (n := 156) hx (by decide), hx208, inv_one, one_mul, hnorm]
  have hz26 : z ^ 26 = -1 := by
    calc
      z ^ 26 = (z ^ 13) ^ 2 := pow_mul z 13 2
      _ = -1 := by
        rw [hz13]
        have hfive : (5 : K) = 0 := CharP.cast_eq_zero K 5
        linear_combination 2 * hfive
  have hsum : 1 + z + z ^ 6 + z ^ 31 = 0 := by
    have hproduct : x⁻¹ * (1 + z + z ^ 6 + z ^ 31) = 0 := by
      dsimp only [z]
      linear_combination htrace
    exact (mul_eq_zero.mp hproduct).resolve_left (inv_ne_zero hx)
  have hz31 : z ^ 31 = -z ^ 5 := by
    calc
      z ^ 31 = z ^ 26 * z ^ 5 := by rw [← pow_add]
      _ = -z ^ 5 := by rw [hz26, neg_one_mul]
  have hreduce : z ^ 5 * (1 - z) = 1 + z := by
    rw [hz31] at hsum
    linear_combination -hsum
  exact no_order52_of_reduced_equalities hzorder hz13 hreduce

end CharacteristicFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Native Mathlib norm and trace for a degree-four extension of the field of five
elements yield the Frobenius equalities used in the obstruction. -/
private theorem no_order208_of_norm_eq_three_and_inverse_trace_eq_zero
    {L : Type*} [Field L] [Finite L] [Algebra (ZMod 5) L]
    (hdegree : Module.finrank (ZMod 5) L = 4) {x : L}
    (horder : orderOf x = 208) (hnorm : Algebra.norm (ZMod 5) x = 3)
    (htrace : Algebra.trace (ZMod 5) L x⁻¹ = 0) : False := by
  let _ : CharP L 5 := charP_of_injective_algebraMap' (ZMod 5) 5
  have hcard : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have hn := FiniteField.algebraMap_norm_eq_pow_sum (ZMod 5) L x
  rw [hnorm, map_ofNat, hdegree, hcard] at hn
  have ht := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 5) L x⁻¹
  rw [htrace, map_zero, hdegree, hcard] at ht
  apply no_order208_of_frobenius_equalities horder
  · simpa [Finset.sum_range_succ] using hn.symm
  · simpa [Finset.sum_range_succ] using ht.symm

/-- The first question of §5 in arXiv:2501.04999v3, in the form of §4.
By Lemma 3.1 the linear coefficient is `-a` and the constant coefficient is `b`. -/
def claim : Prop :=
  ∀ (K L : Type) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L],
    ∀ q : ℕ, Nat.card K = q → Module.finrank K L = 4 →
      q ^ 4 % 3 = 1 → q % 4 = 1 →
      ∀ a b : K, b ≠ 0 →
        ∃ x : L, orderOf x = (q ^ 4 - 1) / 3 ∧
          Algebra.trace K L x⁻¹ = a * b⁻¹ ∧
          Algebra.norm K x = b ∧
          Module.finrank K
            (Submodule.span K (Set.range fun i : Fin 4 => x ^ (q ^ i.val))) = 3

/-- At `q = 5` the prescribed pair `(0, 3)` fails. -/
private theorem q5_counterexample :
    5 ^ 4 % 3 = 1 ∧ 5 % 4 = 1 ∧
      ¬ (∀ a b : ZMod 5, b ≠ 0 →
        ∃ x : GaloisField 5 4,
          orderOf x = (5 ^ 4 - 1) / 3 ∧
          Algebra.trace (ZMod 5) (GaloisField 5 4) x⁻¹ = a * b⁻¹ ∧
          Algebra.norm (ZMod 5) x = b ∧
          Module.finrank (ZMod 5)
            (Submodule.span (ZMod 5)
              (Set.range fun i : Fin 4 => x ^ (5 ^ i.val))) = 3) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  obtain ⟨x, horder, htrace, hnorm, _⟩ := h 0 3 (by decide)
  exact no_order208_of_norm_eq_three_and_inverse_trace_eq_zero
    (GaloisField.finrank 5 (by decide : (4 : ℕ) ≠ 0))
    horder hnorm (by simpa only [zero_mul] using htrace)

/-- The field of order five satisfies the congruences, but the pair `(0, 3)`
is impossible even before imposing the dimension-three condition. -/
theorem result : Not claim := by
  intro h
  obtain ⟨hmod3, hmod4, hnone⟩ := q5_counterexample
  exact hnone (h (ZMod 5) (GaloisField 5 4) 5 (Nat.card_zmod 5)
    (GaloisField.finrank 5 (by decide : (4 : ℕ) ≠ 0)) hmod3 hmod4)

end D5.S3.Arith.FiniteFields.ChatterjeeSharmaTiwariQuarticRefutation
