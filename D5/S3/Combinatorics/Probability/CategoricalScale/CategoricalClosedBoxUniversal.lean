/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal
   mirror-E: none(waiver:closed-box-universal-lcm-spectrum)
   anchors: []
   utility: none
   digest: Exact universal closed-box determinant spectrum from the actual boundary period conductor. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
import D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
import Mathlib.Algebra.GCDMonoid.Finset
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalClosedBoxUniversal
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor

/-- Divisibility by every positive denominator up to the bound, equivalently
divisibility by their least common multiple. -/
def UniversalDivisorScale (B m : ℕ) : Prop :=
  ∀ t,0<t→t≤B→t∣m

/-- The denominator divisibility condition is exactly a least common
multiple divisibility test, with no asymptotic loss. -/
theorem universal_divisor_iff_lcm (B m : ℕ) :
    UniversalDivisorScale B m ↔ (Finset.Icc 1 B).lcm id ∣ m := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro H t ht
    exact H t (by have H' := Finset.mem_Icc.mp ht; omega) (Finset.mem_Icc.mp ht).2
  · intro H t ht htB
    exact H t (Finset.mem_Icc.mpr ⟨by omega,htB⟩)

/-- On passing to the boundary period d, the normalized scale is divisible
by every positive integer up to floor(B/d), and exceeds the actual
sharp normalized positive conductor. -/
theorem divisible_scale_normalized_conductor (B m d : ℕ) (hd : 0<d) (hdB : d≤B)
    (hm : 0<m) (hdiv : UniversalDivisorScale B m) :
    ∃ q : ℕ,0<q ∧ m=d*q ∧ positiveConductor (B/d)≤(q:ℤ) := by
  obtain ⟨q,hq⟩ := hdiv d hd hdB
  have hq0 : 0<q := by
    by_contra H
    have hz : q=0 := by omega
    simp [hz] at hq
    omega
  let a := B/d
  have ha : 1≤a := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdB)
  have H (t : ℕ) (ht : 0<t) (ht' : t≤a) : t∣q := by
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [←hq]
    apply hdiv
    · positivity
    · exact (Nat.mul_le_mul_left d ht').trans (Nat.mul_div_le B d)
  refine ⟨q,hq0,hq,?_⟩
  change positiveConductor a≤(q:ℤ)
  unfold positiveConductor
  apply max_le
  · exact_mod_cast hq0
  by_cases hsmall : a≤2
  · have hA : (1:ℤ)≤a := by exact_mod_cast ha
    have hB : (a:ℤ)≤2 := by exact_mod_cast hsmall
    have hqZ : (0:ℤ)<q := by exact_mod_cast hq0
    interval_cases a <;> norm_num
  · have hC : (a-1).Coprime a := by
      have E : 1+(a-1)=a := by omega
      have H : (a-1).Coprime (1+(a-1)) := Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
      rwa [E] at H
    have hD := hC.mul_dvd_of_dvd_of_dvd
      (H (a-1) (by omega) (by omega)) (H a (by omega) le_rfl)
    have hqA := Nat.le_of_dvd hq0 hD
    have hqZ : ((a:ℤ)-1)*(a:ℤ)≤q := by exact_mod_cast hqA
    have hA : (1:ℤ)≤a := by exact_mod_cast ha
    nlinarith

/-- The universal closed-box scale property over the actual surjective
intrinsic integer matrices and arbitrary finite caps. -/
def UniversalClosedBoxScale (B m : ℕ) : Prop :=
  ∀ (r : ℕ) (I : Type) [Fintype I] (D : Matrix (Fin r) I ℤ)
    (_hD : Function.Surjective D.mulVec),
    (∀ f : Fin r→I,(D.submatrix id f).det.natAbs≤B) →
    ∀ (y : Fin r→ℤ) (cap : I→ℤ),
      (∃ x,BoxFibre D y cap x) →
      ∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧ D*ᵥz=(m:ℤ) • y

/-- Every common multiple of the positive denominators up to the cap
works for every closed box, even on its proper coordinate faces. -/
theorem universal_closed_box_of_divisors (B m : ℕ) (hB : 0<B) (hm : 0<m)
    (hf : UniversalDivisorScale B m) : UniversalClosedBoxScale B m := by
  intro r I _ D hD hminor y cap hbox
  obtain ⟨d,hd,hdB,_,_,htail⟩ := original_closed_box_period_conductor D hD B hB hminor y cap hbox
  obtain ⟨q,hq0,hq,hcond⟩ := divisible_scale_normalized_conductor B m d hd hdB hm hf
  obtain ⟨z,hz,hDz⟩ := htail q hcond
  have hqZ : (m:ℤ)=(d:ℤ)*(q:ℤ) := by exact_mod_cast hq
  exact ⟨z,by simpa only [hqZ] using hz,by simpa only [hqZ] using hDz⟩

/-- Missing any denominator has an exact-cap closed-box counterexample
on the exposed boundary face of the actual sharp matrix. -/
theorem universal_closed_box_divisors (B m : ℕ) (_hB : 0<B) (hm : 0<m)
    (H : UniversalClosedBoxScale B m) : UniversalDivisorScale B m := by
  intro t ht htB
  obtain ⟨x,hx,hx0,hx0',hx1,hx1',hx2,hx3,hx4⟩ := boundary_positive_relative_witness B t ht htB
  have hbox : BoxFibre (boundaryMatrix B t) boundaryTarget (fun _=>1) x := by
    refine ⟨hx,?_⟩
    intro i
    fin_cases i
    · exact ⟨hx0.le,by simpa using hx0'.le⟩
    · exact ⟨hx1.le,by simpa using hx1'.le⟩
    · simp [hx2]
    · simp [hx3]
    · simp [hx4]
  have H' := H 2 (Fin 5) (boundaryMatrix B t) (boundary_matrix_surjective B t)
    (boundary_matrix_full_minor_cap B t ht htB) boundaryTarget (fun _=>1) ⟨x,hbox⟩
  have H'' : ∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤(m:ℤ))∧
      boundaryMatrix B t *ᵥ z=(m:ℤ) • boundaryTarget := by simpa using H'
  exact Int.natCast_dvd_natCast.mp (boundary_period_necessary B t ht htB m (by positivity) H'')

/-- Exact universal spectrum for the full closed-box class. -/
theorem universal_closed_box_divisor_spectrum (B m : ℕ) (hB : 0<B) (hm : 0<m) :
    UniversalClosedBoxScale B m ↔ UniversalDivisorScale B m :=
  ⟨universal_closed_box_divisors B m hB hm,universal_closed_box_of_divisors B m hB hm⟩

#print axioms universal_divisor_iff_lcm
#print axioms divisible_scale_normalized_conductor
#print axioms universal_closed_box_of_divisors
#print axioms universal_closed_box_divisors
#print axioms universal_closed_box_divisor_spectrum
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalClosedBoxUniversal
