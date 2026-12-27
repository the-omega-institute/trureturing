/- GID: D5/S3/Arith/CyclotomicFields/TraceFibreRefinement
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/TraceFibreRefinement
   mirror-E: none(waiver:exact-finite-pair-refinement)
   anchors: []
   utility: none
   digest: Exact binary sum/difference pair fibres, prime-product divisibility threshold and finite valuation rectangle counts. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace D5.S3.Arith.CyclotomicFields.TraceFibreRefinement

/-- The sum/difference transform on a ring with an explicit inverse of
two is a genuine equivalence of pairs; no field hypothesis is needed. -/
def sumDiffEquiv {R : Type*} [CommRing R] (c : R) (hc : 2*c=1) :
    (R × R) ≃ (R × R) where
  toFun x := (x.1-x.2,x.1+x.2)
  invFun z := (c*(z.1+z.2),c*(z.2-z.1))
  left_inv x := by
    apply Prod.ext
    · change c*((x.1-x.2)+(x.1+x.2))=x.1
      linear_combination x.1*hc
    · change c*((x.1+x.2)-(x.1-x.2))=x.2
      linear_combination x.2*hc
  right_inv z := by
    apply Prod.ext
    · change c*(z.1+z.2)-c*(z.2-z.1)=z.1
      linear_combination z.1*hc
    · change c*(z.1+z.2)+c*(z.2-z.1)=z.2
      linear_combination z.2*hc

/-- The sum/difference transform modulo twice any signed modulus has
image exactly the same-parity pairs of integer representatives. -/
theorem dyadic_sum_diff_image (A B M : ℤ) :
    (∃ x y : ℤ, 2*M ∣ x-y-A ∧ 2*M ∣ x+y-B) ↔ (2:ℤ) ∣ A+B := by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    have h1 : (2:ℤ) ∣ x-y-A := (dvd_mul_right (2:ℤ) M).trans hx
    have h2 : (2:ℤ) ∣ x+y-B := (dvd_mul_right (2:ℤ) M).trans hy
    have hh : (2:ℤ) ∣ 2*x-(A+B) := by
      convert dvd_add h1 h2 using 1; ring
    have hh' := dvd_sub (dvd_mul_right (2:ℤ) x) hh
    convert hh' using 1; ring
  · rintro ⟨k,hk⟩
    refine ⟨k,k-A,?_,?_⟩
    · have hh : k-(k-A)-A=0 := by ring
      rw [hh]
      exact dvd_zero _
    · have hh : k+(k-A)-B=0 := by linear_combination -hk
      rw [hh]
      exact dvd_zero _

/-- Exact fibre relation for the pair transform modulo twice a signed
modulus: the first coordinate is fixed only modulo the half-modulus. -/
theorem dyadic_sum_diff_fibre (x y u v M : ℤ) :
    (2*M ∣ (x-y)-(u-v) ∧ 2*M ∣ (x+y)-(u+v)) ↔
      (2*M ∣ (x-y)-(u-v) ∧ M ∣ x-u) := by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    have hh : 2*M ∣ 2*(x-u) := by
      convert dvd_add h1 h2 using 1; ring
    exact (mul_dvd_mul_iff_left (by norm_num : (2:ℤ)≠0)).mp hh
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    have hh : 2*M ∣ 2*(x-u) := mul_dvd_mul (dvd_refl _) h2
    convert dvd_sub hh h1 using 1; ring

/-- The explicit second lift at half the modulus gives the same pair
observations, not merely the same parity. -/
theorem dyadic_sum_diff_half_shift (x y M : ℤ) :
    (x+M)-(y+M) ≡ x-y [ZMOD 2*M] ∧
      (x+M)+(y+M) ≡ x+y [ZMOD 2*M] := by
  constructor
  · rw [show (x+M)-(y+M)=x-y by ring]
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    ring

/-- Product divisibility has precisely the sum-of-valuations threshold
for nonzero natural representatives of an arbitrary prime. -/
theorem prime_product_threshold (p n x y : ℕ) (hp : p.Prime)
    (hx : x≠0) (hy : y≠0) :
    p^n ∣ x*y ↔ n≤x.factorization p+y.factorization p := by
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hx hy),
    Nat.factorization_mul hx hy,Finsupp.add_apply]

/-- The exact number of representatives in Fin(p^h) satisfying one
prime-power divisibility condition, including k=0 and k=h. -/
theorem divisible_representatives_card (p h k : ℕ)
    (hp : 0<p) (hk : k≤h) :
    (Finset.univ.filter (fun z : Fin (p^h) => p^k ∣ z.val)).card =
      p^(h-k) := by
  let M : ℕ := p^k
  let N : ℕ := p^(h-k)
  have hM : 0<M := Nat.pow_pos hp
  have hprod : p^h=M*N := by
    unfold M N
    rw [← pow_add,Nat.add_sub_of_le hk]
  change _=N
  rw [← Finset.card_range N]
  apply Finset.card_bij (fun z _ => z.val/M)
  · intro z hz
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    calc z.val < p^h := z.isLt
      _ = M*N := hprod
      _ = N*M := mul_comm _ _
  · intro z hz w hw he
    apply Fin.ext
    have hz' : M ∣ z.val := (Finset.mem_filter.mp hz).2
    have hw' : M ∣ w.val := (Finset.mem_filter.mp hw).2
    calc
      z.val = M*(z.val/M) := (Nat.mul_div_cancel' hz').symm
      _ = M*(w.val/M) := by rw [he]
      _ = w.val := Nat.mul_div_cancel' hw'
  · intro y hy
    have hlt : M*y<p^h := by
      rw [hprod]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hM
    let z : Fin (p^h) := ⟨M*y,hlt⟩
    refine ⟨z,?_,?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change M ∣ M*y
      exact dvd_mul_right _ _
    · change (M*y)/M=y
      rw [Nat.mul_div_cancel_left _ hM]

/-- Every exact-valuation rectangle contributes the same finite integer
budget to the independent two-point tail sum. -/
theorem valuation_shell_rect_budget (p h n j : ℕ)
    (hj : j<n) (hn : n≤h) :
    (p^(h-j)-p^(h-j-1))*p^(h-(n-j)) =
      (p-1)*p^(2*h-n-1) := by
  have he : h-j=(h-j-1)+1 := by omega
  have he' : p^(h-j)=p^(h-j-1)*p := by
    rw [← pow_succ,← he]
  rw [he']
  have hm : p^(h-j-1)*p-p^(h-j-1)=p^(h-j-1)*(p-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one]
  rw [hm]
  calc
    _ = (p-1)*(p^(h-j-1)*p^(h-(n-j))) := by ac_rfl
    _ = _ := by rw [← pow_add,show (h-j-1)+(h-(n-j))=2*h-n-1 by omega]


/-- At a positive binary precision the kernel of multiplication by two
contains exactly the zero and half-modulus residue. -/
theorem dyadic_two_kernel (h : ℕ) (z : ZMod (2^(h+1))) :
    (2 : ZMod (2^(h+1)))*z=0 ↔
      z=0 ∨ z=((2^h : ℕ) : ZMod (2^(h+1))) := by
  let R := ZMod (2^(h+1))
  have hzlt : z.val<2^(h+1) := ZMod.val_lt z
  have hc : ((2*z.val:ℕ):R) = (2:R)*z := by
    change ((2*z.val:ℕ):ZMod (2^(h+1))) = _
    simp only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
  change (2:R)*z=0 ↔ _
  rw [← hc,ZMod.natCast_eq_zero_iff]
  have hdiv (n : ℕ) : (2:ℕ)^(h+1) ∣ 2*n ↔ 2^h ∣ n := by
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  rw [hdiv z.val]
  constructor
  · rintro ⟨k,hk⟩
    have hklt : k<2 := by
      by_contra! hbad
      have hge := Nat.mul_le_mul_left (2^h) hbad
      rw [hk,pow_succ] at hzlt
      exact (not_lt_of_ge hge) hzlt
    have hkcases : k=0 ∨ k=1 := by omega
    rcases hkcases with hk0|hk1
    · left
      rw [← ZMod.natCast_zmod_val z,hk,hk0]
      simp
    · right
      rw [← ZMod.natCast_zmod_val z,hk,hk1]
      simp
  · rintro (rfl|rfl)
    · simp
    · rw [ZMod.val_cast_of_lt (show 2^h<2^(h+1) by
        rw [pow_succ]
        have hp : 0<2^h := Nat.pow_pos (by decide)
        omega)]

/-- Every nonempty fibre of the actual finite dyadic sum/difference
map consists of exactly two ordered residue pairs. -/
theorem dyadic_actual_pair_fibre_card (h : ℕ)
    (u v : ZMod (2^(h+1))) :
    (Finset.univ.filter (fun x : ZMod (2^(h+1)) × ZMod (2^(h+1)) =>
      x.1-x.2=u-v ∧ x.1+x.2=u+v)).card=2 := by
  let R := ZMod (2^(h+1))
  let t : R := ((2^h : ℕ):R)
  have htl : 2^h<2^(h+1) := by
    rw [pow_succ]
    have hp : 0<2^h := Nat.pow_pos (by decide)
    omega
  have ht : t≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    change (((2^h : ℕ):R)).val=(0:R).val at hv
    rw [ZMod.val_cast_of_lt htl,ZMod.val_zero] at hv
    exact (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hv
  have ht2 : (2:R)*t=0 := (dyadic_two_kernel h t).mpr (Or.inr rfl)
  have hclass (x : R×R) :
      (x.1-x.2=u-v ∧ x.1+x.2=u+v) ↔
      x=(u,v) ∨ x=(u+t,v+t) := by
    constructor
    · rintro ⟨h1,h2⟩
      have hz : (2:R)*(x.1-u)=0 := by
        linear_combination h1+h2
      rcases (dyadic_two_kernel h (x.1-u)).mp hz with hz0|hzt
      · left
        apply Prod.ext
        · exact sub_eq_zero.mp hz0
        · change x.2=v
          linear_combination hz0-h1
      · right
        apply Prod.ext
        · change x.1=u+t
          linear_combination hzt
        · change x.2=v+t
          linear_combination hzt-h1
    · rintro (rfl|rfl)
      · exact ⟨rfl,rfl⟩
      · constructor <;> dsimp
        · ring
        · linear_combination ht2
  have he :
      Finset.univ.filter (fun x : R×R =>
        x.1-x.2=u-v ∧ x.1+x.2=u+v) =
        {(u,v),(u+t,v+t)} := by
    ext x
    simp [hclass]
  rw [he]
  have hne : (u,v)≠(u+t,v+t) := by
    intro hh
    have hh' : u=u+t := congrArg Prod.fst hh
    apply ht
    linear_combination -hh'
  simp [hne]

end D5.S3.Arith.CyclotomicFields.TraceFibreRefinement
