/- GID: D5/S3/Arith/CyclotomicFields/GoldenAntiNormSaturation
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenAntiNormSaturation
   mirror-E: none(waiver:conditional-split-anti-layer)
   anchors: []
   utility: none
   digest: Saturated opposite-depth unit norm locks the signed ambiguity and computes exact capitulation of lower marked classes. -/
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation

/-- Signed ambiguity budget at an existing upper layer. Once the unit defect has
reached the opposite-depth ceiling, there is no anti-invariant marked class. -/
theorem saturated_budget (n v a b d : ℕ) (hv : v≤n)
    (sum : a+b+d=n) (genus : n-v≤a) (lower : v≤d) :
    a=n-v ∧ b=0 ∧ d=v := by omega

/-- Monotonicity of anti marked order carries triviality down from a later
saturated layer. Excess lower plus order is forced to be the missing unit digit. -/
theorem lower_capitulation_size (j v a b d B : ℕ)
    (sum : a+b+d=j) (genus : j-v≤a) (minusNorm : b≤B) (upperMinus : B=0) :
    b=0 ∧ a-(j-v)=min j v-d := by omega

/-- Conditional lift of the signed budget to a pair of layers: one saturated
anchor controls all subsequent genuinely available layers. -/
theorem saturation_persists (m n v a b d A B D : ℕ)
    (hv : v≤m) (hmn : m≤n) (h₁ : a+b+d=m) (h₂ : A+B+D=n)
    (g₁ : m-v≤a) (g₂ : n-v≤A) (sat : v≤d) (nest : d≤D) :
    a=m-v ∧ b=0 ∧ d=v ∧ A=n-v ∧ B=0 ∧ D=v := by omega

/-- Exact kernel of marked extension into a saturated layer. Extending
ramified ideals multiplies their distinguished generator by p to the n-j. -/
theorem marked_extension_kernel (p n j v k : ℕ)
    (hp : 0<p) (hj : j≤n) (hv : v≤n) :
    p^(n-v) ∣ p^(n-j)*k ↔ p^(j-v) ∣ k := by
  by_cases h : j≤v
  · have hh : n-j=(n-v)+(v-j) := by omega
    rw [Nat.sub_eq_zero_of_le h,pow_zero,hh,pow_add]
    exact iff_of_true ⟨p^(v-j)*k, Nat.mul_assoc _ _ _⟩ (one_dvd k)
  · have hh : n-v=(n-j)+(j-v) := by omega
    rw [hh,pow_add]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      rw [Nat.mul_assoc] at hz
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) hz
    · rintro ⟨z,rfl⟩
      exact ⟨z,(Nat.mul_assoc _ _ _).symm⟩

/-- Raw anti S-unit exponent lattice when anti-prime principalization has
removed the valuation-index obstruction. -/
def NormLattice (m t x y : ℤ) : Prop := m ∣ x-t*y

/-- Inclusion of full anti norm lattices is equivalent to two explicit
integer checks, one on each actual generator. -/
theorem lattice_incl_iff (m t M T : ℤ) :
    (∀ x y, NormLattice M T x y → NormLattice m t x y) ↔
      m∣M ∧ m∣T-t := by
  constructor
  · intro h
    constructor
    · have hh : NormLattice M T M 0 := by simp [NormLattice]
      simpa [NormLattice] using h M 0 hh
    · have hh : NormLattice M T T 1 := by simp [NormLattice]
      simpa [NormLattice] using h T 1 hh
  · rintro ⟨hd,hs⟩ x y h
    unfold NormLattice at *
    obtain ⟨w,hw⟩:=hd
    obtain ⟨z,hz⟩:=hs
    obtain ⟨q,hq⟩:=h
    refine ⟨w*q+z*y,?_⟩
    calc
      x-t*y = (x-T*y)+(T-t)*y := by ring
      _ = m*(w*q+z*y) := by rw [hq,hw,hz]; ring

theorem lattice_equal_when_index_equal (m t T : ℤ)
    (h : ∀ x y, NormLattice m T x y → NormLattice m t x y) :
    ∀ x y, NormLattice m T x y ↔ NormLattice m t x y := by
  have hs := ((lattice_incl_iff m t m T).mp h).2
  have hneg : m ∣ t-T := by
    have h' : t-T=-(T-t) := by omega
    rw [h']
    obtain ⟨z,hz⟩:=hs
    exact ⟨-z,by rw [hz]; ring⟩
  exact fun x y => ⟨h x y, (lattice_incl_iff m T m t).mpr ⟨dvd_rfl,hneg⟩ x y⟩

/-- Removing the upper slope generator leaves a pure unit exponent in the
lower step. This constructs the cyclic quotient representative. -/
theorem lattice_quotient_representative (m t M T x y : ℤ)
    (inc : ∀ x y, NormLattice M T x y → NormLattice m t x y)
    (low : NormLattice m t x y) :
    m ∣ x-T*y ∧ NormLattice M T (x-(x-T*y)) y := by
  have hs := ((lattice_incl_iff m t M T).mp inc).2
  obtain ⟨q,hq⟩ := low
  obtain ⟨z,hz⟩ := hs
  constructor
  · refine ⟨q-z*y,?_⟩
    calc
      x-T*y = (x-t*y)-(T-t)*y := by ring
      _ = m*(q-z*y) := by rw [hq,hz]; ring
  · unfold NormLattice
    simp

end D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation

#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.saturated_budget
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.lower_capitulation_size
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.saturation_persists
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.marked_extension_kernel
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.lattice_incl_iff
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.lattice_equal_when_index_equal
#print axioms D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.lattice_quotient_representative
