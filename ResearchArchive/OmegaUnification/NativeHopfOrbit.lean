import NativeHopfArcMetric
namespace NativeHopfOrbit
open NativeHopfQuadrature NativeHopfArcMetric Real Quaternion
noncomputable section

def point (x : ℝ) := sample 0 1 x

def mul (u v : ℝ × ℝ) := (u.1*v.1-u.2*v.2,u.2*v.1+u.1*v.2)

theorem add (x y : ℝ) : mul (point x) (point y) = point (x+y) := by
  simp only [point,coordinates _ _ (map_one _),mul,← cos_add,← sin_add]
  rw [mul_add,add_div]

theorem same (x y : ℝ) : point x = point y ↔ ∃ k : ℤ, x = y+256*k :=
  fibers _ _ _ _ (map_one _) (map_one _) x y

theorem orbit (x y u v : ℝ) :
    mul (point x) (point y) = mul (point u) (point v) ↔
      ∃ t : ℝ, point (x+t) = point u ∧ point (y-t) = point v := by
  rw [add,add,same]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨u-x,by rw [add_sub_cancel],(same _ _).mpr ⟨k,by linarith⟩⟩
  · rintro ⟨t,h,q⟩
    obtain ⟨k,hk⟩ := (same _ _).mp h
    obtain ⟨l,hl⟩ := (same _ _).mp q
    exact ⟨k+l,by rw [Int.cast_add]; linarith⟩

theorem universal {α : Type*} (F : ℝ × ℝ → ℝ × ℝ → α) :
    (∀ x y t, F (point (x+t)) (point (y-t)) = F (point x) (point y)) ↔
      ∃ D : ℝ × ℝ → α, ∀ x y, F (point x) (point y) = D (mul (point x) (point y)) := by
  constructor
  · intro h
    refine ⟨fun z => F z (point 0),fun x y => ?_⟩
    rw [add]
    simpa only [sub_self] using (h x y y).symm
  · rintro ⟨D,h⟩ x y t
    rw [h,h,add,add,show x+t+(y-t) = x+y by ring]

def pair (x e : ℝ) := mul (point (x+e)) (point (x-e))

theorem ambiguity (x y e r : ℝ) :
    pair x e = pair y r ↔ ∃ k : ℤ, x = y+128*k := by
  rw [pair,pair,add,add,same]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by linarith⟩

theorem localUnique (x y e r : ℝ) (h : |x-y| < 128) (q : pair x e = pair y r) : x = y := by
  obtain ⟨k,hk⟩ := (ambiguity _ _ _ _).mp q
  have a : (-1:ℝ) < k := by linarith [(abs_lt.mp h).1]
  have b : (k:ℝ) < 1 := by linarith [(abs_lt.mp h).2]
  have a' : -1 < k := by exact_mod_cast a
  have b' : k < 1 := by exact_mod_cast b
  rw [show k = 0 by omega] at hk
  simpa using hk

#print axioms orbit
#print axioms universal
#print axioms ambiguity
#print axioms localUnique
end
end NativeHopfOrbit
