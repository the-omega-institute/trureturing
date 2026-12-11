/- GID: D5/S3/Arith/CyclotomicFields/ReflectionWildJet
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionWildJet
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The first reflection-unit jet replaces a full wild pth-power computation. -/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace D5.S3.Arith.CyclotomicFields.ReflectionWildJet

variable {R : Type*} [CommRing R]

/-- First principal-unit jet, in the actual quotient ring O/P². -/
def jetUnit (a : R) (ha : a*a=0) : Rˣ where
  val := 1+a
  inv := 1-a
  val_inv := by calc
    (1+a)*(1-a) = 1-a*a := by ring
    _ = 1 := by rw [ha,sub_zero]
  inv_val := by calc
    (1-a)*(1+a) = 1-a*a := by ring
    _ = 1 := by rw [ha,sub_zero]

theorem jet_unit_nat (a : R) (ha : a*a=0) (n : ℕ) :
    (↑((jetUnit a ha)^n) : R) = 1+(n:R)*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, Nat.cast_succ]
    change (1+(n:R)*a)*(1+a)=1+((n:R)+1)*a
    calc
      _ = 1+((n:R)+1)*a+(n:R)*(a*a) := by ring
      _ = _ := by rw [ha,mul_zero,add_zero]

theorem jet_unit_int (a : R) (ha : a*a=0) (k : ℤ) :
    (↑((jetUnit a ha)^k) : R) = 1+(k:R)*a := by
  cases k with
  | ofNat n => simpa using jet_unit_nat a ha n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have h : (-a)*(-a)=0 := by rw [neg_mul_neg,ha]
    have hx : (jetUnit a ha)⁻¹ = jetUnit (-a) h := by
      apply Units.ext
      change 1-a=1+(-a)
      ring
    rw [hx, jet_unit_nat, Int.cast_negSucc, Nat.cast_succ]
    ring

/-- The first jet of σ(z)/z, after the unit part has disappeared, reads the
negative base-radicand valuation. This models the consumed wild calculation. -/
theorem negative_val_readout (π c v : R) (hπ : π*π=0) (k : ℤ)
    (h : v = ↑((jetUnit (c*π) (by
      calc (c*π)*(c*π) = (c*c)*(π*π) := by ring
           _ = 0 := by rw [hπ,mul_zero]))^k)) :
    v-1 = -( (-k:R) * (c*π)) := by
  rw [h,jet_unit_int]
  ring

theorem collapsed_operator {ι : Type*} (w : Rˣ) (s : Finset ι) (coef : ι→ℤ)
    (f : ι→Rˣ) (hf : ∀ i∈s, f i=w) (haug : (∑ i ∈ s, coef i) = -1) :
    (∏ i ∈ s, f i ^ coef i) = w⁻¹ := by
  have hg (q : Finset ι) (hq : ∀ i∈q, f i=w) :
      (∏ i ∈ q, f i ^ coef i) = w^(∑ i ∈ q, coef i) := by
    classical
    induction q using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add]
      rw [hq i (Finset.mem_insert_self i s)]
      rw [ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))]
  rw [hg s hf,haug,zpow_neg_one]

/-- Once all rotations agree in the quotient and the operator has augmentation
−1, the original reflection unit itself supplies the signed wild reading. -/
theorem reflection_unit_readout {ι : Type*} (π c : R) (hπ : π*π=0)
    (k : ℤ) (s : Finset ι) (coef : ι→ℤ) (w : Rˣ) (f : ι→Rˣ)
    (hf : ∀ i∈s, f i=w) (haug : (∑ i ∈ s, coef i) = -1)
    (h : (∏ i ∈ s, f i ^ coef i) = (jetUnit (c*π) (by
      calc (c*π)*(c*π) = (c*c)*(π*π) := by ring
           _ = 0 := by rw [hπ,mul_zero]))^k) :
    (w:R)-1 = ((-k:ℤ):R)*(c*π) := by
  have hh := (collapsed_operator w s coef f hf haug).symm.trans h
  have hw := congrArg Inv.inv hh
  simp only [inv_inv, ← zpow_neg] at hw
  rw [hw, jet_unit_int]
  ring

#print axioms D5.S3.Arith.CyclotomicFields.ReflectionWildJet.collapsed_operator
#print axioms D5.S3.Arith.CyclotomicFields.ReflectionWildJet.reflection_unit_readout
#print axioms D5.S3.Arith.CyclotomicFields.ReflectionWildJet.jet_unit_int
#print axioms D5.S3.Arith.CyclotomicFields.ReflectionWildJet.negative_val_readout
end D5.S3.Arith.CyclotomicFields.ReflectionWildJet
