import NativeHopfConsecutive
namespace NativeHopfGap
open NativeHopfOrbit NativeHopfConsecutive
noncomputable section

def obs (m j : ℕ) (x e : ℝ) :=
  (point (x+m*e),point (x+(m+j:ℝ)*e))

theorem collision (m j : ℕ) (hj : 0 < j) :
    obs m j (m*(256/j:ℝ)) 0 = obs m j 0 (256/j) := by
  have h : (j:ℝ) * (256/j) = 256 := mul_div_cancel₀ _ (by positivity)
  rw [obs,obs,Prod.mk.injEq]
  constructor
  · simp
  · symm
    apply (same _ _).mpr
    refine ⟨1,?_⟩
    rw [Int.cast_one]
    linarith

theorem signal (m j : ℕ) (hj : 0 < j) :
    (∃ D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ, ∀ x e, D (obs m j x e) = point x) ↔
      j ∣ m := by
  constructor
  · rintro ⟨D,h⟩
    have u := congrArg D (collision m j hj)
    rw [h,h,same] at u
    obtain ⟨k,hk⟩ := u
    have p : (j:ℝ) ≠ 0 := by positivity
    field_simp at hk
    have eq : (m:ℝ) = j*(k:ℝ) := by linarith
    have e : (m:ℤ) = (j:ℤ)*k := by exact_mod_cast eq
    exact Int.natCast_dvd_natCast.mp ⟨k,e⟩
  · rintro ⟨k,rfl⟩
    refine ⟨fun w => peel k w.1 (mul w.2 (invPoint w.1)),fun x e => ?_⟩
    simp only [obs,neg,add,Nat.cast_mul]
    rw [show x+(j*k+j:ℝ)*e + -(x+j*k*e) = j*e by ring,
      show x+(j:ℝ)*k*e = x+k*(j*e) by ring,remove]

theorem both (m j : ℕ) (hj : 0 < j) :
    (∃ D : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ),
      ∀ x e, D (obs m j x e) = (point x,point e)) ↔ j = 1 := by
  constructor
  · rintro ⟨D,h⟩
    have u := congrArg D (collision m j hj).symm
    rw [h,h,Prod.mk.injEq] at u
    obtain ⟨k,hk⟩ := (same _ _).mp u.2
    have p : (j:ℝ) ≠ 0 := by positivity
    field_simp at hk
    have eq : (1:ℝ) = j*(k:ℝ) := by linarith
    have e : ((1:ℕ):ℤ) = (j:ℤ)*k := by exact_mod_cast eq
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨k,e⟩)
  · rintro rfl
    exact ⟨decode m,fun x e => by simpa [obs,NativeHopfConsecutive.read] using recover m x e⟩

#print axioms signal
#print axioms both
end
end NativeHopfGap
