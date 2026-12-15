import NativeSlotObserved
namespace NativeSlotContrast
open Real Filter NativeSlotObserved NativeSlotWindow NativeSlotSign NativeSlotLag NativeSlotTail NativeSlotZero
open scoped Topology
noncomputable section

def raw (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  let U := shifted T D θ
  boundary * (24*π*M (U n)*U n*weight (M (U n)) (samples U D n) 6) - θ

def groupSum (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range 6, raw T D (θ+k*π/3) n

def sine (a b : ℝ) := (a-b)/2
def cosine (a b c : ℝ) := b-(a+c)/2

theorem common (a b c u : ℝ) :
    sine (a+u) (c+u) = sine a c ∧ cosine (a+u) (b+u) (c+u) = cosine a b c := by
  unfold sine cosine
  constructor <;> ring

theorem noise (a b c u v w : ℝ) :
    (sine (a+u) (c+w) - sine a c)^2 +
    (cosine (a+u) (b+v) (c+w) - cosine a b c)^2 ≤
    3/2*(u^2+v^2+w^2) := by
  unfold sine cosine
  nlinarith [sq_nonneg (u+v+w),sq_nonneg (u-w)]

theorem sharp (t : ℝ) :
    (sine t t)^2 + (cosine t (-2*t) t)^2 = 3/2*(t^2+(-2*t)^2+t^2) := by
  unfold sine cosine
  ring

theorem shift (T D : ℕ → ℝ) (n : ℕ) (p : 0 < D n) :
    ∃ u : ℝ, ∀ θ, groupSum T D θ n = six T D θ n + u := by
  let z := boundary*(xi (T n) (D n)-log boundary-1+log (2*π))
  have e (x : ℝ) : raw T D x n = reading T D x n + z := by
    have q := NativeSlotWindow.pos
    have t : xi (shifted T D x n) (D n) = xi (T n) (D n) + x/boundary := by
      unfold xi shifted
      rw [add_mul,div_mul_cancel₀ _ p.ne']
      ring
    simp only [raw,reading,t,z]
    field_simp
    ring
  refine ⟨∑ _k ∈ Finset.range 6, z,?_⟩
  intro θ
  simp only [groupSum,six,e,Finset.sum_add_distrib]

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))
include hd hD hT r

theorem contrast :
    Tendsto (fun n =>
      let a := groupSum T D 0 n
      let b := groupSum T D (π/12) n
      let c := groupSum T D (π/6) n
      (sine a c - sin (6*(D n*T n)))^2 +
      (cosine a b c - cos (6*(D n*T n)))^2) atTop (𝓝 0) := by
  have a := recover T D hd hD hT r 0 le_rfl
  have b := recover T D hd hD hT r (π/12) (by positivity)
  have c := recover T D hd hD hT r (π/6) (by positivity)
  have v := (((a.sub c).div_const 2).pow 2).add ((b.sub ((a.add c).div_const 2)).pow 2)
  norm_num at v
  apply v.congr'
  filter_upwards [hd] with n p
  obtain ⟨u,h⟩ := shift T D n p
  simp only [h,show 6*(D n*T n+π/12) = 6*(D n*T n)+π/2 by ring,
    show 6*(D n*T n+π/6) = 6*(D n*T n)+π by ring,sin_add_pi_div_two,sin_add_pi]
  unfold sine cosine
  ring

#print axioms noise
#print axioms sharp
#print axioms common
#print axioms shift
#print axioms contrast
end
end NativeSlotContrast
