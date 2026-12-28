/- GID: D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenFalseTateProduct
   mirror-E: none(waiver:reflection-and-ramification-arithmetic)
   anchors: []
   utility: none
   digest: Opposite-reflection splitting of actual finite additive groups and exact mixed radical conductor arithmetic. -/

import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.GoldenFalseTateProduct

/-- Explicit recovery by twice the half integer in the odd residue group. -/
theorem odd_double_recover (M k : ℕ) (hM : M=2*k+1)
    (x : ZMod M) : (k+1) • (x+x)=x := by
  rw [nsmul_eq_mul]
  push_cast
  calc
    ((k : ZMod M)+1)*(x+x) =
        (((2*k+1:ℕ):ZMod M)+1)*x := by push_cast; ring
    _ = ((M:ZMod M)+1)*x := by rw [← hM]
    _ = x := by simp

/-- Exact subgroup product criterion for a finite reflection-invariant
p-primary product in literal ZMod coordinates. -/
theorem reflection_product (M N k l : ℕ) (hM : M=2*k+1) (hN : N=2*l+1)
    (H : AddSubgroup (ZMod M × ZMod N))
    (href : ∀ x y, (x,y)∈H → (x,-y)∈H)
    (x:ZMod M) (y:ZMod N) :
    (x,y)∈H ↔ (x,0)∈H ∧ (0,y)∈H := by
  constructor
  · intro h
    have hp : (x+x,0)∈H := by simpa using H.add_mem h (href x y h)
    have hm : (0,y+y)∈H := by simpa [sub_neg_eq_add] using H.sub_mem h (href x y h)
    have hx := H.nsmul_mem hp (k+1)
    have hy := H.nsmul_mem hm (l+1)
    change ((k+1)•(x+x),(k+1)•(0:ZMod N))∈H at hx
    change ((l+1)•(0:ZMod M),(l+1)•(y+y))∈H at hy
    rw [odd_double_recover M k hM x,nsmul_zero] at hx
    rw [odd_double_recover N l hN y,nsmul_zero] at hy
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    simpa using H.add_mem hx hy

/-- Two opposite sign readouts cannot both annihilate an odd coefficient
group element unless both coordinate contributions vanish. -/
theorem paired_sign_noncancellation (M k : ℕ) (hM : M=2*k+1)
    (x y : ZMod M) (hp : x+y=0) (hm : x-y=0) :
    x=0 ∧ y=0 := by
  have hx : x+x=0 := by linear_combination hp+hm
  have hy : y+y=0 := by linear_combination hp-hm
  constructor
  · rw [← odd_double_recover M k hM x,hx,nsmul_zero]
  · rw [← odd_double_recover M k hM y,hy,nsmul_zero]

open scoped BigOperators

/-- Consecutive uniformizer discriminant rows force the fractional break
one integer later than the depth-one-unit formula. -/
theorem uniformizer_row_inverts (p : ℚ) (hp : 1<p)
    (b : ℕ → ℚ) (j : ℕ)
    (h0 : (∑ i ∈ Finset.range j,(p-1)*p^i*b (i+1))=(j:ℚ)*p^j)
    (h1 : (∑ i ∈ Finset.range (j+1),(p-1)*p^i*b (i+1))=
        ((j+1:ℕ):ℚ)*p^(j+1)) :
    b (j+1)=(j:ℚ)+1+1/(p-1) := by
  rw [Finset.sum_range_succ,h0] at h1
  push_cast at h1
  rw [pow_succ] at h1
  have hs : p^j*((p-1)*b (j+1)) =
      p^j*(((j:ℚ)+1)*(p-1)+1) := by linear_combination h1
  have hp0 : p≠0 := by linarith
  have hx := mul_left_cancel₀ (pow_ne_zero j hp0) hs
  have hpm : p-1≠0 := by linarith
  have he : b (j+1)-((j:ℚ)+1)=1/(p-1) := by
    apply (eq_div_iff hpm).2
    linear_combination hx
  linarith

/-- Exact square-scaled upper-to-upper reparametrization sum, with no
division in the statement. -/
theorem mixed_herbrand_closed (p : ℚ) (j : ℕ) :
    (p+1)*(1+∑ i ∈ Finset.range j,2*(p-1)*p^(2*i)) =
      p-1+2*p^(2*j) := by
  induction j with
  | zero => simp; ring
  | succ j ih =>
    rw [Finset.sum_range_succ]
    rw [← add_assoc,mul_add,ih]
    rw [show 2*(j+1)=2*j+2 by omega,pow_add]
    ring

/-- Geometric-series denominator-free identity yielding the mixed
relative discriminant after multiplication by 2/(p+1). -/
theorem mixed_discriminant_closed (p : ℚ) (m : ℕ) :
    (p^2+p+1)*(∑ i ∈ Finset.range m,(p-1)*p^i*(p^(2*i)+p)) =
      p^(3*m)-1 + (p^2+p+1)*p*(p^m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    rw [show 3*(m+1)=3*m+3 by omega,pow_add,pow_succ p m]
    have h : p^(2*m)*p^m=p^(3*m) := by rw [← pow_add]; congr 1; omega
    linear_combination (p^3-1)*h

end D5.S3.Arith.CyclotomicFields.GoldenFalseTateProduct
