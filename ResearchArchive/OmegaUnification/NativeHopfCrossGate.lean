import NativeHopfPairChord
namespace NativeHopfCrossGate
open NativeWords NativeHopfOriented NativeHopfFullArc NativeHopfChord
open NativeHopfRectangleRH Filter Real
noncomputable section

def distance (g h : Fin 64) (u v : Quaternion ℝ) :=
  √((area g u - area h v)^2 + (NativeHopfFullArc.inner g u - NativeHopfFullArc.inner h v)^2)

theorem exact_distance (g h : Fin 64) (x y : ℝ) :
    distance g h (output g x) (output h y) = chord g x y := by
  rw [distance,oriented,oriented,cosine,cosine,chord,squared]
  congr 1
  have t := cos_sub (π*x/128) (π*y/128)
  rw [show π*x/128 - π*y/128 = 2*(π*(x-y)/256) by ring,cos_two_mul'] at t
  linarith [sin_sq_add_cos_sq (π*x/128),sin_sq_add_cos_sq (π*y/128),
    sin_sq_add_cos_sq (π*(x-y)/256)]

theorem winding (g h : Fin 64) (x y : ℝ) (k l : ℤ) :
    distance g h (output g (x+256*k)) (output h (y+256*l)) = chord g x y := by
  rw [distance,oriented,oriented,cosine,cosine,
    show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    show π*(y+256*l)/128 = π*y/128 + l*(2*π) by ring,
    sin_add_int_mul_two_pi,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi,cos_add_int_mul_two_pi]
  simpa only [distance,oriented,cosine] using exact_distance g h x y

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n)
    (g h : ℕ → Fin 64) (k l : ℕ → ℤ) :
    RiemannHypothesis ↔ controlled (fun n => distance (g n) (h n)
      (output (g n) (obs S n (a n+1) (b n)+256*k n))
      (output (h n) (obs S (2*n) (a n) (b n)+256*l n))) := by
  simp only [winding]
  exact NativeHopfPairChord.criterion S a b hb g

#print axioms exact_distance
#print axioms winding
#print axioms criterion
end
end NativeHopfCrossGate
