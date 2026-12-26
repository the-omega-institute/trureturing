/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential
   mirror-E: none(waiver:exact-hyperideal-angle-numerator-identities)
   anchors: []
   utility: none
   digest: Exact factorization and stable normalization of the physical angle derivative numerators. -/

/- Exact cancellation of small-angle factors in the literal hyperideal
   angle derivative formula. Native algebra; the geometric derivatives,
   row interval certification and Banach-cover argument are separate. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalCorner

namespace CFMPPhysicalAngleDifferential
open CFMPPhysicalCorner Real
noncomputable section

/-- The four adjacent raw derivative numerator polynomials share the
same vanishing factor x²−1 as the opposite-edge numerator. -/
theorem adjacent_numerator_factors (x o a b d e : ℝ) :
    linkQ x a b * (d+x*e) - linP x o a b d e * (a+x*b) =
      (x^2-1)*(a*b*e+a*o-b^2*d+b*o*x+d+e*x) ∧
    linkQ x a b * (e+x*d) - linP x o a b d e * (b+x*a) =
      (x^2-1)*(-a^2*e+a*b*d+a*o*x+b*o+d*x+e) ∧
    linkQ x d e * (a+x*b) - linP x o a b d e * (d+x*e) =
      (x^2-1)*(-a*e^2+a+b*d*e+b*x+d*o+e*o*x) ∧
    linkQ x d e * (b+x*a) - linP x o a b d e * (e+x*d) =
      (x^2-1)*(a*d*e+a*x-b*d^2+b+d*o*x+e*o) := by
  unfold linkQ linP
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- On positive physical length, the angular sine denominator exactly
splits into the positive sinh factor and the Gram square root. -/
theorem sinh_gram_cancellation (x o a b d e s : ℝ)
    (hs : 0≤s) (hsq : s^2=x^2-1)
    (hG : 0≤gramMinus x o a b d e) :
    Real.sqrt (linkQ x a b * linkQ x d e - (linP x o a b d e)^2) =
      s*Real.sqrt (gramMinus x o a b d e) := by
  have h := cosine_gap_eq_scaled_gram x o a b d e
  unfold gap at h
  norm_num at h
  rw [h,←hsq,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]

/-- A positive target sinh cancels exactly once from a normalized adjacent
numerator; this is the certified stable expression used for the derivative. -/
private theorem cancel_factor (s t Q G F : ℝ) (hs : 0<s) (hQ : Q≠0) (hG : 0<G) :
    (s^2*F)*t/(Q*(s*Real.sqrt G))=s*t*F/(Q*Real.sqrt G) := by
  have hg := (Real.sqrt_pos.2 hG).ne'
  field_simp [hs.ne',hQ,hg]

/-- Exact six-slot stable derivative-numerator expressions. The adjacent
factors are divided by positive face determinants; the opposite factor
does not require a face determinant. This is algebraic normalization of
the chain-rule numerators, not a statement supplying differentiability. -/
theorem normalized_adjacent_factors (x o a b d e s t : ℝ)
    (hs : 0<s) (hsq : s^2=x^2-1)
    (hQ1 : 0<linkQ x a b) (hQ2 : 0<linkQ x d e)
    (hG : 0<gramMinus x o a b d e) :
    let D := Real.sqrt (linkQ x a b * linkQ x d e - (linP x o a b d e)^2)
    let G := Real.sqrt (gramMinus x o a b d e)
    ((linkQ x a b * (d+x*e) - linP x o a b d e * (a+x*b))*t/
       (linkQ x a b * D) =
      s*t*(a*b*e+a*o-b^2*d+b*o*x+d+e*x)/(linkQ x a b*G)) ∧
    ((linkQ x a b * (e+x*d) - linP x o a b d e * (b+x*a))*t/
       (linkQ x a b * D) =
      s*t*(-a^2*e+a*b*d+a*o*x+b*o+d*x+e)/(linkQ x a b*G)) ∧
    ((linkQ x d e * (a+x*b) - linP x o a b d e * (d+x*e))*t/
       (linkQ x d e * D) =
      s*t*(-a*e^2+a+b*d*e+b*x+d*o+e*o*x)/(linkQ x d e*G)) ∧
    ((linkQ x d e * (b+x*a) - linP x o a b d e * (e+x*d))*t/
       (linkQ x d e * D) =
      s*t*(a*d*e+a*x-b*d^2+b+d*o*x+e*o)/(linkQ x d e*G)) := by
  obtain ⟨h1,h2,h3,h4⟩ := adjacent_numerator_factors x o a b d e
  dsimp only
  rw [h1,h2,h3,h4,←hsq,sinh_gram_cancellation x o a b d e s hs.le hsq hG.le]
  refine ⟨?_,?_,?_,?_⟩
  · exact cancel_factor s t _ _ _ hs hQ1.ne' hG
  · exact cancel_factor s t _ _ _ hs hQ1.ne' hG
  · exact cancel_factor s t _ _ _ hs hQ2.ne' hG
  · exact cancel_factor s t _ _ _ hs hQ2.ne' hG

#print axioms adjacent_numerator_factors
#print axioms sinh_gram_cancellation
#print axioms normalized_adjacent_factors
end
end CFMPPhysicalAngleDifferential
