/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBoundedQuotientQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBoundedQuotientQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pin the eventual number of fixed queries for rational decoders whose numerator and denominator degrees are polynomially bounded, on a quadratic input-bit promise. The matching upper bound is a pole-free linear VP circuit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalQueryBarrier
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedQuotientQueries
open MvPolynomial Filter
open KleinOctantSATRationalQueryBarrier (Reads)
open KleinOctantSATRationalBoardClearing (inputBits)
set_option autoImplicit false

theorem eventually_many (r : ℕ → ℕ) (t : (k : ℕ) → Fin (r k) → ℚ)
    (p q : (k : ℕ) → MvPolynomial (Fin (r k)) ℚ) (ht : ∀ k j,t k j≠ -1)
    (correct : ∀ k (A : Matrix (Fin k) (Fin k) ℚ),inputBits A≤2*k^2 → Reads (t k) (p k) (q k) A)
    (degree : ∃ a : ℕ,∀ k,max (p k).totalDegree (q k).totalDegree≤k^a+a) :
    ∀ᶠ k : ℕ in atTop, k+1≤r k := by
  obtain ⟨a,ha⟩ := degree
  filter_upwards [KleinOctantSATScalarDecoderVP.eventually_pow_add_lt_two_pow (a+1),eventually_ge_atTop 1]
    with k growth hk
  by_contra! few
  have lb := KleinOctantSATRationalQueryBarrier.bit_lower (h:=k) hk hk
    (by ring_nf; rfl : k*k+k*k≤2*k^2) (t k) (by omega) (ht k) (p k) (q k) (correct k)
  have next : k^a≤k^(a+1) := Nat.pow_le_pow_right hk (Nat.le_succ a)
  have bounds := max_le_iff.mp (ha k)
  omega

theorem upper :
    ∃ (t : (k : ℕ) → Fin (k+1) → ℚ) (p : (k : ℕ) → MvPolynomial (Fin (k+1)) ℚ),
      KleinOctantSATScalarDecoderVP.family (·+1) p∈Statement.VP ℚ ∧ ∀ k,
        (∀ i,0≤t k i) ∧ Nc.CSize (p k) (4*(k+1)+1) 1 ∧
          ∀ A : Matrix (Fin k) (Fin k) ℚ,Reads (t k) (p k) 1 A := by
  obtain ⟨t,p,vp,H⟩ := KleinOctantSATScalarDecoderVP.vp_upper
  refine ⟨t,p,vp,fun k => ⟨(H k).1,(H k).2.1,fun A => ?_⟩⟩
  exact ⟨by simp,by simpa only [map_one,div_one] using (H k).2.2 A⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedQuotientQueries
