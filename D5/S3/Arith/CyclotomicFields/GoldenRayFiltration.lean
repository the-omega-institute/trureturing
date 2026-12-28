/- GID: D5/S3/Arith/CyclotomicFields/GoldenRayFiltration
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenRayFiltration
   mirror-E: none(waiver:finite-ray-exponent-arithmetic)
   anchors: []
   utility: none
   digest: Exact shear and divisibility cardinality for the prescribed-twist split golden ray filtration. -/

import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.GoldenRayFiltration

/-- An explicit Bézout witness and a proposed shear slope identify the
actual modular cancellation equation, without division of an unknown residue. -/
theorem cancellation_congruence_shear (m a e lam r c u : ℤ)
    (hunit : m ∣ lam*u-1) (hr : m ∣ lam*r-c) :
    m ∣ lam*a-c*e ↔ m ∣ a-r*e := by
  constructor
  · intro h
    have hprod := dvd_mul_of_dvd_left hr e
    have hs : m ∣ lam*(a-r*e) := by
      convert dvd_sub h hprod using 1
      ring
    have hm := dvd_mul_of_dvd_left hs u
    have hc := dvd_mul_of_dvd_left hunit (a-r*e)
    convert dvd_sub hm hc using 1
    ring
  · intro h
    have hm := dvd_mul_of_dvd_right h lam
    have he := dvd_mul_of_dvd_left hr e
    convert dvd_add hm he using 1
    ring

/-- The intermediate conductor grade is a product after shearing: the
remaining original-coordinate constraint becomes a constraint on the
other coordinate only. -/
theorem mixed_grade_shear (d m a e r : ℤ) (hd : d ∣ m) :
    (d ∣ a ∧ m ∣ a-r*e) ↔ (m ∣ a-r*e ∧ d ∣ r*e) := by
  constructor
  · rintro ⟨ha,hm⟩
    have hs := dvd_trans hd hm
    refine ⟨hm, ?_⟩
    convert dvd_sub ha hs using 1
    ring
  · rintro ⟨hm,he⟩
    have hs := dvd_trans hd hm
    refine ⟨?_,hm⟩
    convert dvd_add hs he using 1
    ring

/-- Actual finite coordinate shear over any commutative ring. -/
def shearEquiv {R : Type*} [CommRing R] (r : R) : R × R ≃ R × R where
  toFun z := (z.1-r*z.2,z.2)
  invFun z := (z.1+r*z.2,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- An exact finite tilted rectangle has the product cardinality. -/
theorem sheared_rectangle_card {R : Type*} [CommRing R] [DecidableEq R]
    (r : R) (A B : Finset R) :
    ((A.product B).map (shearEquiv r).symm.toEmbedding).card = A.card*B.card := by
  simp

/-- Complete digit enumeration for residues divisible by a fixed radix:
not merely an asymptotic or probability statement. -/
def divisibleFinEquiv (d q : ℕ) (hd : 0<d) :
    {x : Fin (d*q) // d ∣ x.val} ≃ Fin q where
  toFun x := ⟨x.val.val / d, (Nat.div_lt_iff_lt_mul hd).2 (by simp [Nat.mul_comm])⟩
  invFun y := ⟨⟨d*y.val, Nat.mul_lt_mul_of_pos_left y.isLt hd⟩, dvd_mul_right d y.val⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change d*(x.val.val/d)=x.val.val
    rw [Nat.mul_comm, Nat.div_mul_cancel x.property]
  right_inv y := by
    apply Fin.ext
    exact Nat.mul_div_cancel_left y.val hd

/-- The exact cardinality of a fixed-power exponent interval written as
the actual product radix, avoiding any assumptions about ray class fields. -/
theorem divisible_fin_card (d q : ℕ) (hd : 0<d) :
    Fintype.card {x : Fin (d*q) // d ∣ x.val}=q := by
  rw [Fintype.card_congr (divisibleFinEquiv d q hd), Fintype.card_fin]

/-- Literal exponent count at the ray valuation threshold. -/
theorem power_digit_card (p k t : ℕ) (hp : 0<p) (ht : t≤k) :
    Fintype.card {x : Fin (p^k) // p^t ∣ x.val}=p^(k-t) := by
  have h : p^t*p^(k-t)=p^k := by rw [← pow_add, Nat.add_sub_of_le ht]
  rw [← h]
  exact divisible_fin_card _ _ (pow_pos hp _)

/-- Quotient counts multiply in the two independent transformed
coordinates of the split ray exponent chart. -/
theorem ray_rectangle_count (p k s t : ℕ) (hp : 0<p) (hs : s≤k) (ht : t≤k) :
    Fintype.card ({x : Fin (p^k) // p^s ∣ x.val} × {y : Fin (p^k) // p^t ∣ y.val})=
      p^(k-s)*p^(k-t) := by
  rw [Fintype.card_prod, power_digit_card p k s hp hs, power_digit_card p k t hp ht]

/-- Exact removal of a unit and a known prime-power factor from the
remaining conductor congruence. -/
theorem scaled_unit_dvd (p s d u e : ℕ) (hp : 0<p)
    (hpu : p.Coprime u) :
    p^s ∣ (p^d*u)*e ↔ p^(s-d) ∣ e := by
  by_cases h : s≤d
  · have ha : p^s ∣ (p^d*u)*e :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h) u) e
    simp [Nat.sub_eq_zero_of_le h, ha]
  · have hs : p^s=p^d*p^(s-d) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt (lt_of_not_ge h))]
    rw [hs, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hp _)]
    constructor
    · exact (hpu.pow_left (s-d)).dvd_of_dvd_mul_left
    · intro he
      exact dvd_mul_of_dvd_right he u

end D5.S3.Arith.CyclotomicFields.GoldenRayFiltration
