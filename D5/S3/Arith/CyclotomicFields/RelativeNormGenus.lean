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

section Relative
variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]

def relativeTrace (p d : ℕ) (rot : M →+ M) (x : M) : M :=
  ∑ i : Fin p, (rot^[i.val*d]) x

private theorem invariant_iterate {C : Type*} [AddCommGroup C]
    (rot : M →+ M) (χ : M →+ C) (hχ : ∀ x, χ (rot x)=χ x) (j : ℕ) (x : M) :
    χ ((rot^[j]) x)=χ x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',hχ,ih]

/-- The norm of an actual upper anchor to a depth-j lower layer has
additive order divisible by the residual genus order. -/
theorem lower_norm_order_dvd {p v j d m : ℕ} (hp : 0<p)
    (rot : M →+ M) (N : M →+ A) (ext : A →+ M)
    (χ : M →+ ZMod (p^(j+v)))
    (hn : ∀ x, ext (N x)=relativeTrace (p^j) d rot x)
    (hχ : ∀ x, χ (rot x)=χ x) (z : M) (hz : χ z=1)
    (hm : m • N z=0) : p^v ∣ m := by
  have h1 := congrArg (fun x => m • χ x) (hn z)
  change m • χ (ext (N z))=m • χ (relativeTrace (p^j) d rot z) at h1
  rw [←map_nsmul, ←map_nsmul,hm,map_zero,map_zero] at h1
  simp only [relativeTrace,map_sum,invariant_iterate rot χ hχ,hz,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h1
  rw [←Nat.cast_mul] at h1
  have hd := (ZMod.natCast_eq_zero_iff (m*p^j) (p^(j+v))).mp h1.symm
  rw [pow_add,mul_comm m] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp _) hd

/-- The literal extension-norm sum forces a lower-class witness whenever
the upper genus coordinate has precision at least two. -/
theorem nonzero_lower_norm {p v d : ℕ} (hp : 1<p) (hv : 2≤v)
    (rot : M →+ M) (N : M →+ A) (ext : A →+ M) (χ : M →+ ZMod (p^v))
    (hn : ∀ x, ext (N x)=relativeTrace p d rot x)
    (hχ : ∀ x, χ (rot x)=χ x) (z : M) (hz : χ z=1) :
    N z ≠ 0 := by
  intro h
  have h1 := congrArg χ (hn z)
  rw [h,map_zero,map_zero] at h1
  simp only [relativeTrace, map_sum, invariant_iterate rot χ hχ, hz, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have hdiv : p^v ∣ p := (ZMod.natCast_eq_zero_iff p (p^v)).mp h1.symm
  have hlt : p < p^v := by
    calc
      p < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hp (show 0 < p by omega)
      _ ≤ p^v := Nat.pow_le_pow_right (by omega) hv
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hdiv)

end Relative

section Cubic
variable {M : Type*} [AddCommGroup M]

def cubicCayley (rot : M →+ M) : M →+ M := rot-rot.comp rot

/-- In an actual cubic norm-zero layer, the Cayley rotation acts with
quadratic norm relation exactly, not just on the first carry digit. -/
theorem cubic_cayley_law (rot : M →+ M)
    (h3 : ∀ x, rot (rot (rot x))=x)
    (hn : ∀ x, x+rot x+rot (rot x)=0) (x : M) :
    cubicCayley rot (rot x+x)=rot x-x ∧
      cubicCayley rot (cubicCayley rot x)= -((3:ℕ) • x) := by
  have ha : rot x+rot (rot x)=-x := by
    have h := hn x
    have he : x+(rot x+rot (rot x))=x+(-x) := by
      simpa [add_assoc] using h
    exact add_left_cancel he
  constructor
  · simp only [cubicCayley,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,map_add,h3]
    abel
  · simp only [cubicCayley,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,map_sub,h3]
    calc
      _ = (rot x+rot (rot x))-x-x := by abel
      _ = _ := by rw [ha]; abel

/-- For the inert reflection anchor and its degree-two mate, rational
principality gives the discrepancy as the second actual Cayley carry. -/
theorem cubic_mate_discrepancy (rot : M →+ M)
    (h3 : ∀ x, rot (rot (rot x))=x)
    (hn : ∀ x, x+rot x+rot (rot x)=0) (z mate : M) (h : mate+z=0) :
    mate - (2:ℕ) • z = cubicCayley rot (cubicCayley rot z) := by
  have hm : mate=-z := eq_neg_of_add_eq_zero_left h
  rw [hm, (cubic_cayley_law rot h3 hn z).2]
  abel

end Cubic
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
#print axioms lower_norm_order_dvd
#print axioms nonzero_lower_norm
#print axioms cubic_cayley_law
#print axioms cubic_mate_discrepancy
end D5.S3.Arith.CyclotomicFields.RelativeNormGenus
