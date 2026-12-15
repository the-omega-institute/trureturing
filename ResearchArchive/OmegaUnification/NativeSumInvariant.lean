import NativeGainRH
namespace NativeSumInvariant
open NativeGainRH NativeWords Real Filter
noncomputable section

def invariant (A : ℝ → ℝ → ℝ) :=
  ∀ x y t, A (x+t) (y-t) = A x y

theorem factor (A : ℝ → ℝ → ℝ) :
    invariant A ↔ ∃! f : ℝ → ℝ, ∀ x y, A x y = f (x+y) := by
  constructor
  · intro h
    refine ⟨fun s => A s 0,fun x y => ?_,fun f e => ?_⟩
    · simpa using (h x y y).symm
    · funext s
      simpa using (e s 0).symm
  · rintro ⟨f,e,_⟩ x y t
    rw [e,e,show x+t+(y-t) = x+y by ring]

theorem complete (A : ℝ → ℝ → ℝ) :
    (∀ x y u v, A x y = A u v ↔ x+y = u+v) ↔
    ∃ f : ℝ → ℝ, Function.Injective f ∧ ∀ x y, A x y = f (x+y) := by
  constructor
  · intro h
    refine ⟨fun s => A s 0,?_,fun x y => (h _ _ _ _).mpr (by ring)⟩
    intro x y e
    simpa using (h x 0 y 0).mp e
  · rintro ⟨f,h,e⟩ x y u v
    rw [e,e,h.eq_iff]

theorem calibrated (A : ℝ → ℝ → ℝ) (a : ℝ) :
    (invariant A ∧ ∀ x y t, A (x+t) (y+t) = A x y + 2*a*t) ↔
    ∀ x y, A x y = a*(x+y)+A 0 0 := by
  constructor
  · rintro ⟨h,e⟩ x y
    have z := h ((x+y)/2) ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2 = x by ring,show (x+y)/2-(x-y)/2 = y by ring] at z
    have w := e 0 0 ((x+y)/2)
    rw [zero_add] at w
    linarith
  · intro h
    constructor
    · intro x y t
      rw [h (x+t),h x]; ring
    · intro x y t
      rw [h (x+t),h x]; ring

theorem scaleTest (X : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (h : test X) :
    test (fun n => a*X n+b) := by
  obtain ⟨C,hC,c⟩ := h
  refine ⟨√a*C,by positivity,?_⟩
  filter_upwards [c] with i u
  obtain ⟨j,hj,e⟩ := u
  refine ⟨j,hj,?_⟩
  rw [mul_assoc,mul_assoc (√a) C (windowRate j),mul_pow (√a),mul_pow (√a),sq_sqrt ha.le]
  linarith [mul_le_mul_of_nonneg_left e ha.le]

theorem transport (A : ℝ → ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hi : invariant A)
    (hc : ∀ x y t, A (x+t) (y+t) = A x y + 2*a*t) (x y : ℕ → ℝ) :
    test (fun n => A (x n) (y n)) ↔ test (fun n => x n+y n) := by
  have e := (calibrated A a).mp ⟨hi,hc⟩
  constructor
  · intro h
    have z := scaleTest _ a⁻¹ (-(a⁻¹*A 0 0)) (by positivity) h
    have w (n : ℕ) : a⁻¹*A (x n) (y n) + -(a⁻¹*A 0 0) = x n+y n := by
      rw [e (x n),mul_add,inv_mul_cancel_left₀ ha.ne']; ring
    simpa only [w] using z
  · intro h
    simpa only [e (x _) (y _)] using scaleTest _ a (A 0 0) ha h

#print axioms factor
#print axioms complete
#print axioms calibrated
#print axioms transport
end
end NativeSumInvariant
