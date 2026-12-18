/- GID: D5/S3/Arith/CyclotomicFields/RelativeNormGenus
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/RelativeNormGenus
   mirror-E: none(waiver:exact-relative-norm-tower-obstruction)
   anchors: []
   utility: none
   digest: Norm descent transports a primitive marked genus value, with exact first-layer Cayley obstruction and the cubic mate carry. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.RelativeNormGenus
open scoped BigOperators

/-- For a genuine first layer at an odd prime p=2r+1 >=5, the
transported norm polynomial is incompatible with a primitive even anchor
of order at least p² and a full rank-two Cayley relation a ≡ 0 mod p. -/
theorem first_layer_no_thick_rank_two (p r a : ℕ) (hp : p.Prime)
    (he : p=2*r+1) (hr : 2≤r) (ha : p ∣ a) :
    ¬ p^2 ∣ p + (∑ j ∈ Finset.Ioo 0 r, p.choose (2*j+1) * a^j) + a^r := by
  have hs : p^2 ∣ ∑ j ∈ Finset.Ioo 0 r, p.choose (2*j+1) * a^j := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hc : p ∣ p.choose (2*j+1) := hp.dvd_choose_self (by omega) (by omega)
    have hd : p ∣ a^j := ha.trans (dvd_pow_self _ (by omega))
    simpa [pow_two] using Nat.mul_dvd_mul hc hd
  have ht : p^2 ∣ a^r := (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow _ hr)
  intro h
  have hsum := Nat.dvd_add hs ht
  have hp2 : p^2 ∣ p := by
    apply (Nat.dvd_add_iff_left hsum).mpr
    simpa [add_assoc] using h
  have hlt : p < p^2 := by
    simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos hp2)

/-- Consumer on the actual marked even generator, with the first-layer
Cayley norm already transported from the class-group trace. -/
theorem first_layer_anchor_no_thickness {M : Type*} [AddCommGroup M]
    (p r a : ℕ) (hp : p.Prime) (he : p=2*r+1) (hr : 2≤r) (ha : p ∣ a)
    (u : M →+ M) (z : M) (hquad : u (u z)=a • z)
    (hn : p • z + (∑ j ∈ Finset.Ioo 0 r,
       p.choose (2*j+1) • (u^[2*j]) z) + (u^[2*r]) z = 0) :
    ¬ p^2 ∣ addOrderOf z := by
  intro hd
  have hi (j : ℕ) : (u^[2*j]) z=a^j • z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)=2+2*j by omega,Function.iterate_add_apply,ih,
        show (u^[2]) (a^j • z)=u (u (a^j • z)) by rfl,
        map_nsmul,map_nsmul,hquad,smul_smul,pow_succ]
  have hzero : (p + (∑ j ∈ Finset.Ioo 0 r, p.choose (2*j+1)*a^j) + a^r) • z=0 := by
    rw [add_nsmul,add_nsmul,←Finset.sum_nsmul_assoc]
    simpa only [hi,smul_smul] using hn
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
  exact first_layer_no_thick_rank_two p r a hp he hr ha (hd.trans hdiv)

#print axioms first_layer_anchor_no_thickness
#print axioms first_layer_no_thick_rank_two
end D5.S3.Arith.CyclotomicFields.RelativeNormGenus
