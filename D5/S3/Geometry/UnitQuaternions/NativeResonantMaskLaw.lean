/- GID: D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four native projections identify both rate resonances, where full-mask variation measures exactly the third-moment difference. -/
import D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
open MeasureTheory
open WrongTurnParitySeparation
open PrimeFlipMountIdentification
open PrimeFlipMountIdentification.Orientation
open PrimeFlipMountIdentification.PrimeMixture
open PrimeFlipMountIdentification.ChartGate
open D5.S3.TotalVariation.Pinsker (totalVariation)

private def iRead (a b c m s : ℝ) : Reading :=
  ⟨a*m, (a+c)*m-2*a*c*s, (a+b)*m-2*a*b*s, c*m⟩

private def jRead (a b c n t : ℝ) : Reading :=
  ⟨(b+c)*n-2*b*c*t, b*n, (a+b)*n-2*a*b*t, c*n⟩

private theorem coordinates (e : Comparison)
    (hi : admissible e.firstLaw) (hj : admissible e.secondLaw) :
    observation e true = iRead e.rates.fixed e.rates.first e.rates.second
      (M1 e.firstLaw id) (M2 e.firstLaw id) ∧
    observation e false = jRead e.rates.fixed e.rates.first e.rates.second
      (M1 e.secondLaw id) (M2 e.secondLaw id) := by
  let E : Experiment := ⟨e.firstLaw,e.rates,.i⟩
  let F : Experiment := ⟨e.secondLaw,⟨e.rates.first,e.rates.second,e.rates.fixed⟩,.j⟩
  have i := ((prime_flip_mount_identification E).2.2.2 hi.1 hi.2).1
  have j := ((prime_flip_mount_identification F).2.2.2 hj.1 hj.2).1
  have par := wrong_turn_parity_separation e hi hj
  constructor
  · change Reading.mk (mountRead E true).fixed (mountRead E true).first
      (mountRead E true).second (observation e true).parity = _
    rw [i,par.1]
    unfold iRead turned firstMoment secondMoment
    dsimp [E]
  · change Reading.mk (mountRead F true).second (mountRead F true).fixed
      (mountRead F true).first (observation e false).parity = _
    rw [j,par.2.1]
    unfold jRead turned firstMoment secondMoment
    dsimp [F]
    congr 1
    ring

private theorem resonance {a b c m s n t : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hm : m≠0) :
    iRead a b c m s = jRead a b c n t ↔
      m=n ∧ s=t ∧ (a+b)*s=m ∧ (a=b ∨ c=a+b) := by
  constructor
  · intro h
    have hz := congrArg Reading.parity h
    change c*m=c*n at hz
    have hmn := mul_left_cancel₀ hc.ne' hz
    subst n
    have hk := congrArg Reading.k h
    change (a+b)*m-2*a*b*s=(a+b)*m-2*a*b*t at hk
    have hst : s=t := mul_left_cancel₀ (show 2*a*b≠0 by positivity) (by linarith only [hk])
    subst t
    have h₁ := congrArg Reading.i h
    have h₂ := congrArg Reading.j h
    change a*m=(b+c)*m-2*b*c*s at h₁
    change (a+c)*m-2*a*c*s=b*m at h₂
    have zero : (a-b)*(a+b-c)*m=0 := by linear_combination a*h₁ + b*h₂
    rcases (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right hm)) with diff | sum
    · have equal := sub_eq_zero.mp diff
      subst b
      have e : c*((a+a)*s-m)=0 := by linear_combination h₁
      exact ⟨rfl,rfl,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne'),Or.inl rfl⟩
    · have equal := (sub_eq_zero.mp sum).symm
      subst c
      have e : (2*b)*((a+b)*s-m)=0 := by linear_combination h₁
      exact ⟨rfl,rfl,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity)),Or.inr rfl⟩
  · rintro ⟨rfl,rfl,hs,h | h⟩
    · subst b
      unfold iRead jRead
      rw [←hs]
      congr 1 <;> ring
    · subst c
      unfold iRead jRead
      rw [←hs]
      congr 1 <;> ring

/-- Under the two native charts and positive rates, the four-event collision locus is exactly
the two rate resonances and two shared moment constraints. -/
private theorem four_readings_equal_iff (e : Comparison) (hi : admissible e.firstLaw) (hj : admissible e.secondLaw)
    (ha : 0<e.rates.fixed) (hb : 0<e.rates.first) (hc : 0<e.rates.second)
    (hm : M1 e.firstLaw id ≠ 0) :
    observation e true = observation e false ↔
      M1 e.firstLaw id = M1 e.secondLaw id ∧ M2 e.firstLaw id = M2 e.secondLaw id ∧
      (e.rates.fixed+e.rates.first)*M2 e.firstLaw id = M1 e.firstLaw id ∧
      (e.rates.fixed=e.rates.first ∨ e.rates.second=e.rates.fixed+e.rates.first) := by
  rw [(coordinates e hi hj).1,(coordinates e hi hj).2]
  exact resonance ha hb hc hm


private def base (v : Bool) : ℝ := if v then 0 else 1
private def slope (v : Bool) (r : ℝ) := if v then r else -r

private def atMoments (a b c m s h : ℝ) (z : Bits) : ℝ :=
  let u := base z.1
  let v := base z.2.1
  let w := base z.2.2
  let U := slope z.1 a
  let V := slope z.2.1 b
  let W := slope z.2.2 c
  u*v*w + (U*v*w+u*V*w+u*v*W)*m + (U*V*w+U*v*W+u*V*W)*s + U*V*W*h

private theorem coeff (r x : ℝ) (b : Bool) :
    PrimeFlipMountIdentification.bitCoefficient (r*x) b = base b + slope b r * x := by
  cases b <;> simp [PrimeFlipMountIdentification.bitCoefficient,
    D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF,
    Polynomial.coeff_one, base, slope]
  ring

private theorem as_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c : ℝ)
    (h₁ : Integrable (id : ℝ → ℝ) μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (h₃ : Integrable (fun x : ℝ => x^3) μ) (z : Bits) :
    (∫ x : ℝ, blockWeight (a*x) (b*x) (c*x) z ∂μ) =
      atMoments a b c (M1 μ id) (M2 μ id) (∫ x : ℝ,x^3 ∂μ) z := by
  let u := base z.1
  let v := base z.2.1
  let w := base z.2.2
  let U := slope z.1 a
  let V := slope z.2.1 b
  let W := slope z.2.2 c
  let A := u*v*w
  let B := U*v*w+u*V*w+u*v*W
  let C := U*V*w+U*v*W+u*V*W
  let D := U*V*W
  have expand (x : ℝ) : blockWeight (a*x) (b*x) (c*x) z = A+B*id x+C*x^2+D*x^3 := by
    simp only [blockWeight,coeff,id_eq]
    dsimp [A,B,C,D,U,V,W,u,v,w]
    ring
  simp_rw [expand]
  have hA : Integrable (fun _ : ℝ => A) μ := integrable_const A
  have hB := h₁.const_mul B
  have hC := h₂.const_mul C
  have hD := h₃.const_mul D
  have hAB : Integrable (fun x : ℝ => A+B*id x) μ := hA.add hB
  have hABC : Integrable (fun x : ℝ => A+B*id x+C*x^2) μ := hAB.add hC
  rw [integral_add hABC hD, integral_add hAB hC, integral_add hA hB]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul,M1,M2,id_eq]
  rw [show (∫ x : ℝ, B*x ∂μ) = B * ∫ x : ℝ, x ∂μ from integral_const_mul B (fun x : ℝ => x)]
  rfl

def nativeLaw (ax : HalfTurnAxis) (μ : Measure ℝ) (a b c : ℝ) (z : Bits) : ℝ :=
  ∫ x : ℝ, blockWeight (a*x) (b*x) (c*x) (differenceMap ax z) ∂μ

private theorem residual (a b c m s h g : ℝ) (hs : (a+b)*s=m)
    (hr : a=b ∨ c=a+b) (z : Bits) :
    atMoments a b c m s h (differenceMap .i z) -
        atMoments a b c m s g (differenceMap .j z) =
      if z.1 ^^ z.2.1 ^^ z.2.2 then a*b*c*(h-g) else -(a*b*c*(h-g)) := by
  rw [← hs]
  rcases z with ⟨i,j,k⟩
  rcases hr with rfl | rfl <;> cases i <;> cases j <;> cases k <;>
    simp [atMoments,base,slope,differenceMap] <;> ring

/-- All eight signed mass gaps alternate in parity at matched first and second moments
on either native resonance, leaving only the difference between third moments. -/
private theorem native_resonance_tv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν)
    (sμ : Integrable (fun x : ℝ => x^2) μ) (sν : Integrable (fun x : ℝ => x^2) ν)
    (gμ : Integrable (fun x : ℝ => x^3) μ) (gν : Integrable (fun x : ℝ => x^3) ν)
    (hm : M1 μ id = M1 ν id) (hs : M2 μ id = M2 ν id)
    (scale : (a+b)*M2 μ id = M1 μ id) (hr : a=b ∨ c=a+b) :
    (∀ z : Bits, nativeLaw .i μ a b c z - nativeLaw .j ν a b c z =
      if z.1 ^^ z.2.1 ^^ z.2.2 then a*b*c*((∫ x : ℝ,x^3 ∂μ) - (∫ x : ℝ,x^3 ∂ν))
      else -(a*b*c*((∫ x : ℝ,x^3 ∂μ) - (∫ x : ℝ,x^3 ∂ν)))) ∧
    totalVariation (nativeLaw .i μ a b c) (nativeLaw .j ν a b c) =
      4*a*b*c*|(∫ x : ℝ,x^3 ∂μ) - (∫ x : ℝ,x^3 ∂ν)| := by
  let δ := (∫ x : ℝ,x^3 ∂μ) - (∫ x : ℝ,x^3 ∂ν)
  have signed (z : Bits) : nativeLaw .i μ a b c z - nativeLaw .j ν a b c z =
      if z.1 ^^ z.2.1 ^^ z.2.2 then a*b*c*δ else -(a*b*c*δ) := by
    unfold nativeLaw
    rw [as_integral μ a b c hμ sμ gμ, as_integral ν a b c hν sν gν, ←hm, ←hs]
    exact residual _ _ _ _ _ _ _ scale hr z
  refine ⟨signed, ?_⟩
  have each (z : Bits) : |nativeLaw .i μ a b c z - nativeLaw .j ν a b c z| = a*b*c*|δ| := by
    rw [signed]
    split <;> simp only [abs_neg,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  unfold totalVariation
  simp_rw [each]
  simp [δ]
  ring


/-- The comparison uses the four parent readings in global coordinate order. A collision
forces an exact constraint on the two moment pairs and one of two rate resonances. -/
def resonantLaw (e : Comparison) (read : Bool → Reading) : Prop :=
  Integrable (fun x : ℝ => x ^ 2) e.firstLaw → admissible e.secondLaw →
  0 < e.rates.fixed → 0 < e.rates.first → 0 < e.rates.second → M1 e.firstLaw id ≠ 0 →
    ((read true = read false) ↔
      M1 e.firstLaw id = M1 e.secondLaw id ∧ M2 e.firstLaw id = M2 e.secondLaw id ∧
      (e.rates.fixed+e.rates.first)*M2 e.firstLaw id = M1 e.firstLaw id ∧
      (e.rates.fixed=e.rates.first ∨ e.rates.second=e.rates.fixed+e.rates.first)) ∧
    (read true = read false → IsProbabilityMeasure e.firstLaw → IsProbabilityMeasure e.secondLaw →
      Integrable (fun x : ℝ => x^3) e.firstLaw → Integrable (fun x : ℝ => x^3) e.secondLaw →
      (∀ z : Bits,
        nativeLaw .i e.firstLaw e.rates.fixed e.rates.first e.rates.second z -
        nativeLaw .j e.secondLaw e.rates.fixed e.rates.first e.rates.second z =
          let gap := e.rates.fixed*e.rates.first*e.rates.second*
            ((∫ x : ℝ,x^3 ∂e.firstLaw) - (∫ x : ℝ,x^3 ∂e.secondLaw))
          if z.1 ^^ z.2.1 ^^ z.2.2 then gap else -gap) ∧
      totalVariation (nativeLaw .i e.firstLaw e.rates.fixed e.rates.first e.rates.second)
        (nativeLaw .j e.secondLaw e.rates.fixed e.rates.first e.rates.second) =
        4*e.rates.fixed*e.rates.first*e.rates.second*
          |(∫ x : ℝ,x^3 ∂e.firstLaw) - (∫ x : ℝ,x^3 ∂e.secondLaw)|)

/-- On the four-readout collision locus the signed i-minus-j mask gaps alternate with parity.
Half the sum of their absolute values is four times the rate product times the absolute cubic gap. -/
theorem native_resonant_mask_law (e : Comparison) : resonantLaw e (observation e) := by
  intro hs hj ha hb hc hm
  have hi : admissible e.firstLaw := by
    refine ⟨?_, hs⟩
    by_contra h
    apply hm
    exact integral_undef h
  have collision := four_readings_equal_iff e hi hj ha hb hc hm
  refine ⟨collision,?_⟩
  intro he p q gi gj
  obtain ⟨mean,second,scale,resonance⟩ := collision.mp he
  exact native_resonance_tv e.firstLaw e.secondLaw _ _ _ ha.le hb.le hc.le
    hi.1 hj.1 hi.2 hj.2 gi gj mean second scale resonance

end D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
