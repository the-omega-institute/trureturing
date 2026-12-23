/- GID: D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four native readings identify the two rate resonances. At a collision, the eight mask gaps retain the total-mass difference and the signed cubic-moment difference. -/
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

private def atMoments (mass a b c m s h : ℝ) (z : Bits) : ℝ :=
  let u := base z.1
  let v := base z.2.1
  let w := base z.2.2
  let U := slope z.1 a
  let V := slope z.2.1 b
  let W := slope z.2.2 c
  mass*(u*v*w) + (U*v*w+u*V*w+u*v*W)*m + (U*V*w+U*v*W+u*V*W)*s + U*V*W*h

private theorem coeff (r x : ℝ) (b : Bool) :
    PrimeFlipMountIdentification.bitCoefficient (r*x) b = base b + slope b r * x := by
  cases b <;> simp [PrimeFlipMountIdentification.bitCoefficient,
    D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF,
    Polynomial.coeff_one, base, slope]
  ring

private theorem as_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (a b c : ℝ)
    (h₁ : Integrable (id : ℝ → ℝ) μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (h₃ : Integrable (fun x : ℝ => x^3) μ) (z : Bits) :
    (∫ x : ℝ, blockWeight (a*x) (b*x) (c*x) z ∂μ) =
      atMoments (μ.real Set.univ) a b c (M1 μ id) (M2 μ id) (∫ x : ℝ,x^3 ∂μ) z := by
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
  simp only [integral_const,smul_eq_mul,integral_const_mul,M1,M2,id_eq]
  rw [show (∫ x : ℝ, B*x ∂μ) = B * ∫ x : ℝ, x ∂μ from integral_const_mul B (fun x : ℝ => x)]
  rfl

def nativeLaw (ax : HalfTurnAxis) (μ : Measure ℝ) (a b c : ℝ) (z : Bits) : ℝ :=
  ∫ x : ℝ, blockWeight (a*x) (b*x) (c*x) (differenceMap ax z) ∂μ

private theorem residual (p q a b c m s h g : ℝ) (hs : (a+b)*s=m)
    (hr : a=b ∨ c=a+b) (z : Bits) :
    atMoments p a b c m s h (differenceMap .i z) -
        atMoments q a b c m s g (differenceMap .j z) =
      (if z = (false, false, false) then p-q else 0) +
        (if z.1 ^^ z.2.1 ^^ z.2.2 then a*b*c*(h-g) else -(a*b*c*(h-g))) := by
  rw [← hs]
  rcases z with ⟨i,j,k⟩
  rcases hr with rfl | rfl <;> cases i <;> cases j <;> cases k <;>
    simp [atMoments,base,slope,differenceMap] <;> ring

/-- Unequal total masses contribute at the zero mask. All seven other gaps depend only
on the signed third-moment gap when the first two moments match at a resonance. -/
private theorem finite_resonance_tv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b c : ℝ)
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν)
    (sμ : Integrable (fun x : ℝ => x^2) μ) (sν : Integrable (fun x : ℝ => x^2) ν)
    (gμ : Integrable (fun x : ℝ => x^3) μ) (gν : Integrable (fun x : ℝ => x^3) ν)
    (hm : M1 μ id = M1 ν id) (hs : M2 μ id = M2 ν id)
    (scale : (a+b)*M2 μ id = M1 μ id) (hr : a=b ∨ c=a+b) :
    let d := μ.real Set.univ - ν.real Set.univ
    let g := a*b*c*((∫ x : ℝ, x^3 ∂μ) - (∫ x : ℝ, x^3 ∂ν))
    (∀ z : Bits, nativeLaw .i μ a b c z - nativeLaw .j ν a b c z =
      (if z = (false, false, false) then d else 0) +
        (if z.1 ^^ z.2.1 ^^ z.2.2 then g else -g)) ∧
      totalVariation (nativeLaw .i μ a b c) (nativeLaw .j ν a b c) =
        (|d-g|+7*|g|)/2 := by
  let d := μ.real Set.univ - ν.real Set.univ
  let g := a*b*c*((∫ x : ℝ, x^3 ∂μ) - (∫ x : ℝ, x^3 ∂ν))
  change (∀ z : Bits, _ = (if z = (false,false,false) then d else 0) +
    (if z.1 ^^ z.2.1 ^^ z.2.2 then g else -g)) ∧ _ = (|d-g|+7*|g|)/2
  have signed (z : Bits) := residual (μ.real Set.univ) (ν.real Set.univ) a b c
    (M1 μ id) (M2 μ id) (∫ x : ℝ, x^3 ∂μ) (∫ x : ℝ, x^3 ∂ν) scale hr z
  have cells (z : Bits) : nativeLaw .i μ a b c z - nativeLaw .j ν a b c z =
      (if z = (false,false,false) then d else 0) +
        (if z.1 ^^ z.2.1 ^^ z.2.2 then g else -g) := by
    unfold nativeLaw
    rw [as_integral μ a b c hμ sμ gμ, as_integral ν a b c hν sν gν, ←hm, ←hs]
    exact signed z
  refine ⟨cells, ?_⟩
  unfold totalVariation
  simp_rw [cells]
  simp [Fintype.sum_prod_type, sub_eq_add_neg]
  ring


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
  obtain ⟨signed, tv⟩ := finite_resonance_tv μ ν a b c hμ hν sμ sν gμ gν hm hs scale hr
  constructor
  · intro z
    simpa only [probReal_univ, sub_self, ite_self, zero_add] using signed z
  · rw [tv]
    simp only [probReal_univ, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hb, abs_of_nonneg hc]
    ring

private def component (k : Fin 4) (r : Reading) : ℝ := ![r.i,r.j,r.k,r.parity] k

/-- Each reading integrates the same component of a point-duration experiment. -/
private theorem mixture_coordinates (e : Comparison) (k : Fin 4) :
    component k (observation e true) =
      ∫ x : ℝ, component k (iRead e.rates.fixed e.rates.first e.rates.second x (x^2)) ∂e.firstLaw ∧
    component k (observation e false) =
      ∫ x : ℝ, component k (jRead e.rates.fixed e.rates.first e.rates.second x (x^2)) ∂e.secondLaw := by
  let point (x : ℝ) : Comparison := ⟨e.rates, Measure.dirac x, Measure.dirac x⟩
  have both (x : ℝ) := coordinates (point x)
    ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
    ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  have first (x : ℝ) : observation (point x) true =
      iRead e.rates.fixed e.rates.first e.rates.second x (x^2) := by
    simpa [M1, M2, point] using (both x).1
  have second (x : ℝ) : observation (point x) false =
      jRead e.rates.fixed e.rates.first e.rates.second x (x^2) := by
    simpa [M1, M2, point] using (both x).2
  simp_rw [←first, ←second]
  fin_cases k <;> simp [component, point, observation, mountRead, mixedEvent]

private theorem integrable_square_of_quadratic (μ : Measure ℝ) (r s : ℝ)
    (rs : 2*r*s ≠ 0) (linear : Integrable (id : ℝ → ℝ) μ)
    (signal : (∫ x : ℝ,(r+s)*x-2*r*s*x^2 ∂μ) ≠ 0) :
    Integrable (fun x : ℝ => x^2) μ := by
  have quadratic := Integrable.of_integral_ne_zero signal
  have recover := (linear.const_mul (r+s)).sub quadratic
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr rs) (fun x : ℝ => x^2)).mp
  convert recover using 1
  funext x
  simp [Pi.sub_apply]

private theorem admissible_of_collision (e : Comparison)
    (ha : 0 < e.rates.fixed) (hb : 0 < e.rates.first) (hc : 0 < e.rates.second)
    (hm : M1 e.firstLaw id ≠ 0) (hit : observation e true = observation e false) :
    admissible e.firstLaw ∧ admissible e.secondLaw := by
  have eq (k : Fin 4) := (mixture_coordinates e k).1.symm.trans
    ((congrArg (component k) hit).trans (mixture_coordinates e k).2)
  have parity := eq 3
  change (∫ x : ℝ, e.rates.second * x ∂e.firstLaw) =
    ∫ x : ℝ, e.rates.second * x ∂e.secondLaw at parity
  have linear_mean (μ : Measure ℝ) (r : ℝ) : (∫ x : ℝ, r*x ∂μ) = r*M1 μ id :=
    integral_const_mul r id
  rw [linear_mean, linear_mean] at parity
  have means : M1 e.firstLaw id = M1 e.secondLaw id := mul_left_cancel₀ hc.ne' parity
  have hn : M1 e.secondLaw id ≠ 0 := means ▸ hm
  have left : Integrable (id : ℝ → ℝ) e.firstLaw := Integrable.of_integral_ne_zero hm
  have right : Integrable (id : ℝ → ℝ) e.secondLaw := Integrable.of_integral_ne_zero hn
  have i := eq 0
  have j := eq 1
  change (∫ x : ℝ, e.rates.fixed*x ∂e.firstLaw) = _ at i
  change _ = ∫ x : ℝ, e.rates.first*x ∂e.secondLaw at j
  rw [linear_mean] at i j
  refine ⟨⟨left, integrable_square_of_quadratic _ e.rates.fixed e.rates.second (by positivity) left ?_⟩,
    ⟨right, integrable_square_of_quadratic _ e.rates.first e.rates.second (by positivity) right ?_⟩⟩
  · exact j.trans_ne (mul_ne_zero hb.ne' hn)
  · exact i.symm.trans_ne (mul_ne_zero ha.ne' hm)

/-- The comparison uses the four parent readings in global coordinate order. A collision
forces an exact constraint on the two moment pairs and one of two rate resonances. -/
def resonantLaw (e : Comparison) (read : Bool → Reading) : Prop :=
  0 < e.rates.fixed → 0 < e.rates.first → 0 < e.rates.second → M1 e.firstLaw id ≠ 0 →
    ((read true = read false) ↔
      M1 e.firstLaw id = M1 e.secondLaw id ∧ M2 e.firstLaw id = M2 e.secondLaw id ∧
      (e.rates.fixed+e.rates.first)*M2 e.firstLaw id = M1 e.firstLaw id ∧
      (e.rates.fixed=e.rates.first ∨ e.rates.second=e.rates.fixed+e.rates.first)) ∧
    (read true = read false →
      (IsFiniteMeasure e.firstLaw → IsFiniteMeasure e.secondLaw →
        Integrable (fun x : ℝ => x^3) e.firstLaw → Integrable (fun x : ℝ => x^3) e.secondLaw →
        let d := e.firstLaw.real Set.univ - e.secondLaw.real Set.univ
        let g := e.rates.fixed*e.rates.first*e.rates.second*
          ((∫ x : ℝ, x^3 ∂e.firstLaw) - (∫ x : ℝ, x^3 ∂e.secondLaw))
        (∀ z : Bits,
          nativeLaw .i e.firstLaw e.rates.fixed e.rates.first e.rates.second z -
            nativeLaw .j e.secondLaw e.rates.fixed e.rates.first e.rates.second z =
            (if z = (false,false,false) then d else 0) +
              (if z.1 ^^ z.2.1 ^^ z.2.2 then g else -g)) ∧
          totalVariation (nativeLaw .i e.firstLaw e.rates.fixed e.rates.first e.rates.second)
            (nativeLaw .j e.secondLaw e.rates.fixed e.rates.first e.rates.second) =
            (|d-g|+7*|g|)/2) ∧
      (IsProbabilityMeasure e.firstLaw → IsProbabilityMeasure e.secondLaw →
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
          |(∫ x : ℝ,x^3 ∂e.firstLaw) - (∫ x : ℝ,x^3 ∂e.secondLaw)|))

/-- At a collision, unequal finite masses contribute only to the zero-mask gap. The signed cubic
residual alternates with parity and determines the half-L1 distance for equal masses. -/
theorem native_resonant_mask_law (e : Comparison) : resonantLaw e (observation e) := by
  intro ha hb hc hm
  have forward (hit : observation e true = observation e false) := by
    obtain ⟨hi,hj⟩ := admissible_of_collision e ha hb hc hm hit
    exact (four_readings_equal_iff e hi hj ha hb hc hm).mp hit
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro h
    rcases h with ⟨mean, second, scale, rate⟩
    have sq : M2 e.firstLaw id ≠ 0 := by
      intro zero
      exact hm (by rw [←scale, zero, mul_zero])
    have hi : admissible e.firstLaw :=
      ⟨Integrable.of_integral_ne_zero hm, Integrable.of_integral_ne_zero sq⟩
    have hn : M1 e.secondLaw id ≠ 0 := mean ▸ hm
    have ht : M2 e.secondLaw id ≠ 0 := second ▸ sq
    have hj : admissible e.secondLaw :=
      ⟨Integrable.of_integral_ne_zero hn, Integrable.of_integral_ne_zero ht⟩
    exact (four_readings_equal_iff e hi hj ha hb hc hm).mpr ⟨mean, second, scale, rate⟩
  · intro hit
    obtain ⟨hi,hj⟩ := admissible_of_collision e ha hb hc hm hit
    obtain ⟨mean,second,scale,resonance⟩ := forward hit
    constructor
    · intro p q gi gj
      exact finite_resonance_tv e.firstLaw e.secondLaw _ _ _ hi.1 hj.1 hi.2 hj.2 gi gj
        mean second scale resonance
    · intro p q gi gj
      exact native_resonance_tv e.firstLaw e.secondLaw _ _ _ ha.le hb.le hc.le
        hi.1 hj.1 hi.2 hj.2 gi gj mean second scale resonance

end D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
