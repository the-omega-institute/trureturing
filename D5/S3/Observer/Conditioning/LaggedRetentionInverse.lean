/- GID: D5/S3/Observer/Conditioning/LaggedRetentionInverse
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/LaggedRetentionInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two lagged covariances identify the ordered installation and height retention rates and determine the normalized third-order readouts. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.LaggedRetentionInverse

abbrev Rates := ℝ × ℝ

def physical (p : Rates) := 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

def lag (a b : ℝ) (p : Rates) (k : ℕ) := p.1 ^ k * (a + b * p.2 ^ k)

def cubic (h₀ h₁ h₂ x y : ℝ) := h₀ * x ^ 2 + 2 * h₁ * x * y + h₂ * y ^ 2

def third (h₀ h₁ h₂ : ℝ) (p : Rates) := p.1 ^ 2 * cubic h₀ h₁ h₂ (1-p.2) p.2

def span (a b X Y : ℝ) := Real.sqrt (((a+b)*Y-X^2)/(a*b))

def fit (a b X Y : ℝ) : Rates :=
  ((X+b*span a b X Y)/(a+b), (X-a*span a b X Y)/(X+b*span a b X Y))

def feasible (a b X Y : ℝ) :=
  0 < X ∧ X^2 ≤ (a+b)*Y ∧ a*span a b X Y ≤ X ∧ X+b*span a b X Y ≤ a+b

private theorem span_forward (a b : ℝ) (p : Rates) (ha : 0 < a) (hb : 0 < b)
    (hp : physical p) : span a b (lag a b p 1) (lag a b p 2) = p.1*(1-p.2) := by
  have den : a*b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  have sqr : ((a+b)*lag a b p 2 - (lag a b p 1)^2)/(a*b) = (p.1*(1-p.2))^2 := by
    unfold lag
    field_simp
    ring
  rw [span, sqr, Real.sqrt_sq (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.2.2))]

private theorem forwards (a b : ℝ) (p : Rates) (ha : 0 < a) (hb : 0 < b) (hp : physical p) :
    let X := lag a b p 1
    let Y := lag a b p 2
    feasible a b X Y ∧ fit a b X Y = p := by
  dsimp only
  obtain ⟨pos, upper, lo, hi⟩ := hp
  have h := span_forward a b p ha hb ⟨pos,upper,lo,hi⟩
  have first : 0 < lag a b p 1 := by
    simp only [lag,pow_one]
    exact mul_pos pos (by positivity)
  have low : lag a b p 1-a*span a b (lag a b p 1) (lag a b p 2) = (a+b)*(p.1*p.2) := by
    rw [h]; unfold lag; ring
  have high : lag a b p 1+b*span a b (lag a b p 1) (lag a b p 2) = (a+b)*p.1 := by
    rw [h]; unfold lag; ring
  have mass : 0<a+b := add_pos ha hb
  have equality : (a+b)*lag a b p 2-(lag a b p 1)^2=a*b*(p.1*(1-p.2))^2 := by
    unfold lag; ring
  refine ⟨⟨first,?_,?_,?_⟩,?_⟩
  · nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (p.1*(1-p.2)))]
  · linarith [mul_nonneg mass.le (mul_nonneg pos.le lo)]
  · rw [high]; simpa using mul_le_mul_of_nonneg_left upper mass.le
  · unfold fit
    rw [high, low]
    apply Prod.ext <;> dsimp only
    · field_simp
    · field_simp

private theorem backwards (a b X Y : ℝ) (ha : 0<a) (hb : 0<b) (h : feasible a b X Y) :
    physical (fit a b X Y) ∧ lag a b (fit a b X Y) 1 = X ∧ lag a b (fit a b X Y) 2 = Y := by
  obtain ⟨hX,disc,lo,hi⟩ := h
  let D := span a b X Y
  have nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hrad : 0 ≤ ((a+b)*Y-X^2)/(a*b) := div_nonneg (sub_nonneg.mpr disc) (mul_pos ha hb).le
  have sqr : D^2=( (a+b)*Y-X^2)/(a*b) := Real.sq_sqrt hrad
  have hD : a*b*D^2 = (a+b)*Y-X^2 := by rw [sqr]; field_simp
  have mass : 0<a+b := add_pos ha hb
  have total : 0<X+b*D := by positivity
  change a*D ≤ X at lo
  change X+b*D ≤ a+b at hi
  change physical ((X+b*D)/(a+b), (X-a*D)/(X+b*D)) ∧ _
  constructor
  · exact ⟨div_pos total mass, (div_le_one mass).2 hi, div_nonneg (sub_nonneg.mpr lo) total.le,
      (div_le_one total).2 (by linarith [mul_nonneg ha.le nonneg,mul_nonneg hb.le nonneg])⟩
  · change ((X+b*D)/(a+b))^1*(a+b*((X-a*D)/(X+b*D))^1)=X ∧
      ((X+b*D)/(a+b))^2*(a+b*((X-a*D)/(X+b*D))^2)=Y
    constructor
    · field_simp; ring
    · field_simp
      linear_combination (norm := ring_nf) (a+b)*hD

/-- The physical image of the first two lagged covariances, their unique inverse,
and the normalized third central and third-lag readouts of that fit. -/
theorem lagged_inverse (a b X Y h₀ h₁ h₂ : ℝ) (ha : 0<a) (hb : 0<b) :
    ((∃ p : Rates, physical p ∧ lag a b p 1 = X ∧ lag a b p 2 = Y) ↔ feasible a b X Y) ∧
    (∀ p : Rates, physical p → lag a b p 1 = X → lag a b p 2 = Y → fit a b X Y = p) ∧
    (feasible a b X Y →
      let p := fit a b X Y
      let z := span a b X Y/X
      let r := (1+b*z)/(a+b)
      let s := (1-a*z)/(a+b)
      physical p ∧ lag a b p 1 = X ∧ lag a b p 2 = Y ∧
        Y/X^2=1/(a+b)+(a*b/(a+b))*z^2 ∧ p.1=X*r ∧ p.2=s/r ∧
        third h₀ h₁ h₂ p/X^2=cubic h₀ h₁ h₂ z s ∧ lag a b p 3/X^3=a*r^3+b*s^3) := by
  constructor
  · constructor
    · rintro ⟨p,hp,rfl,rfl⟩; exact (forwards a b p ha hb hp).1
    · intro h; exact ⟨_,backwards a b X Y ha hb h⟩
  constructor
  · rintro p hp rfl rfl; exact (forwards a b p ha hb hp).2
  · intro h
    obtain ⟨hp,hX,hY⟩ := backwards a b X Y ha hb h
    let p := fit a b X Y
    have pos := h.1
    have mass := add_pos ha hb
    have hs : span a b X Y=p.1*(1-p.2) := by
      change span a b X Y=(fit a b X Y).1*(1-(fit a b X Y).2)
      have eq := span_forward a b _ ha hb hp
      rw [hX, hY] at eq
      exact eq
    let z := span a b X Y/X
    let r := (1+b*z)/(a+b)
    let s := (1-a*z)/(a+b)
    have xr : X*r=p.1 := by dsimp [r,z,p,fit]; field_simp
    have x₁ : p.1*(a+b*p.2)=X := by simpa [lag,p] using hX
    have xs : X*s=p.1*p.2 := by
      dsimp [s,z]; rw [hs]; field_simp; linarith only [x₁]
    have rp : 0 < r := by
      apply pos_of_mul_pos_right (a := X) _ pos.le
      rw [xr]
      exact hp.1
    have diff : X*z=p.1*(1-p.2) := by dsimp [z]; rw [hs]; field_simp
    refine ⟨hp,hX,hY,?_,xr.symm,?_,?_,?_⟩
    · have d := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h.2.1) (mul_pos ha hb).le)
      change (span a b X Y)^2 = ((a+b)*Y-X^2)/(a*b) at d
      change Y/X^2=1/(a+b)+(a*b/(a+b))*(span a b X Y/X)^2
      field_simp at d ⊢
      linarith
    · change p.2=s/r
      apply (eq_div_iff rp.ne').2
      apply mul_left_cancel₀ pos.ne'
      calc X*(p.2*r) = (X*r)*p.2 := by ring
           _ = X*s := by rw [xr,xs]
    · change third h₀ h₁ h₂ p/X^2=cubic h₀ h₁ h₂ z s
      apply (div_eq_iff (pow_ne_zero _ pos.ne')).2
      calc third h₀ h₁ h₂ p = cubic h₀ h₁ h₂ (X*z) (X*s) := by
             rw [diff,xs]; unfold third cubic; ring
           _ = _ := by unfold cubic; ring
    · change lag a b p 3/X^3=a*r^3+b*s^3
      apply (div_eq_iff (pow_ne_zero _ pos.ne')).2
      calc lag a b p 3 = a*(X*r)^3+b*(X*s)^3 := by rw [xr,xs]; unfold lag; ring
           _ = _ := by ring

end D5.S3.Observer.Conditioning.LaggedRetentionInverse
