import NativePrimeEnvelope
namespace NativePrimeOrderNoise
open NativePrimeEnvelope NativePrimeSigned NativePrimeSignedOrder Real NativeWords NativeGainRH Filter
noncomputable section

def obs (p : Quaternion ℝ) : Fin 5 → ℝ :=
  ![tag p,(leftRead p).1,(leftRead p).2,(rightRead p).1,(rightRead p).2]

def overlap (x y ε : ℝ) :=
  ∃ z : Fin 5 → ℝ, ∀ i, |obs (rotor x y) i-z i| ≤ ε ∧ |obs (rev x y) i-z i| ≤ ε

theorem midpoint (x y ε : ℝ) : overlap x y ε ↔
    ∀ i, |obs (rotor x y) i-obs (rev x y) i| ≤ 2*ε := by
  constructor
  · rintro ⟨z,h⟩ i
    obtain ⟨a,b⟩ := h i
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  · intro h
    refine ⟨fun i => (obs (rotor x y) i+obs (rev x y) i)/2,fun i => ?_⟩
    have a := abs_le.mp (h i)
    simp only [abs_le]
    constructor <;> constructor <;> linarith

theorem atten (x y : ℝ) (hy : |y| ≤ 1/2) :
    |signed x-signed x*cos (2*y)| ≤ |signed x*signed y| := by
  have h : 0 ≤ cos (2*y) := cos_nonneg_of_mem_Icc (by
    obtain ⟨u,v⟩ := abs_le.mp hy
    constructor <;> linarith [pi_gt_three])
  rw [← mul_one_sub,abs_mul,abs_mul,formula y]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  nlinarith [sin_sq_add_cos_sq (2*y),cos_le_one (2*y)]

theorem sharp (x y ε : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    overlap x y ε ↔ |signed x*signed y| ≤ 2*ε := by
  rw [midpoint]
  constructor
  · intro h
    have a := h 0
    change |tag (rotor x y)-tag (rev x y)| ≤ 2*ε at a
    simpa [NativePrimeSignedOrder.forward,backward] using a
  · intro h i
    have l : leftRead (rotor x y) = (signed x,signed y) := splitRead x y
    have a := (atten x y hy).trans h
    have b := atten y x hx
    rw [mul_comm (signed y) (signed x)] at b
    have b := b.trans h
    unfold obs
    rw [l,reverseRead,(cross x y).1,(cross x y).2,NativePrimeSignedOrder.forward,backward]
    fin_cases i
    · simpa using h
    · exact a
    · exact b
    · exact (abs_sub_comm _ _).le.trans a
    · exact (abs_sub_comm _ _).le.trans b

theorem fixedNoise (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, overlap (squareError n) (squareError n) ε := by
  have t := (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)
  filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2)),
    (t.mul t).abs.eventually (gt_mem_nhds
      (by simp; positivity : |sin (2*(0:ℝ))*sin (2*0)| < 2*ε))] with n h b
  rw [sharp _ _ _ (le_of_lt h) (le_of_lt h),formula]
  exact le_of_lt b

theorem overlapRH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      overlap (squareError n) (squareError n) ((C*windowRate n)^2/2)) ↔
    RiemannHypothesis := by
  have t : ∀ᶠ n in atTop, |squareError n| ≤ 1/2 :=
    (vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))).mono
      (fun _ h => le_of_lt h)
  rw [← signedRH]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [t,h] with n a b
    rw [sharp _ _ _ a a,← sq,abs_of_nonneg (sq_nonneg _)] at b
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs]
    linarith
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [t,h] with n a b
    rw [sharp _ _ _ a a,← sq,abs_of_nonneg (sq_nonneg _)]
    have d := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at d
    linarith

#print axioms overlapRH
#print axioms fixedNoise
#print axioms sharp
end
end NativePrimeOrderNoise
