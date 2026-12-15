import NativeSlotContrast
import NativeSlotTriangle
namespace NativeSlotBalanced
open Real Filter NativeSlotObserved NativeSlotWindow NativeSlotSign NativeSlotContrast NativeSlotTriangle
open scoped Topology
noncomputable section

def residual (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  six T D θ n - sin (6*(D n*T n+θ))

def loss (T D : ℕ → ℝ) (n : ℕ) :=
  let a := groupSum T D 0 n
  let b := groupSum T D (π/9) n
  let c := groupSum T D (2*π/9) n
  (X a b c - sin (6*(D n*T n)))^2 + (Y a b c - cos (6*(D n*T n)))^2

theorem identity (T D : ℕ → ℝ) (n : ℕ) (d : 0 < D n) :
    let u := residual T D 0 n
    let v := residual T D (π/9) n
    let w := residual T D (2*π/9) n
    loss T D n = 2/3*(u^2+v^2+w^2) - 2/9*(u+v+w)^2 := by
  obtain ⟨z,h⟩ := NativeSlotContrast.shift T D n d
  have e (θ : ℝ) : groupSum T D θ n =
      z + sin (6*(D n*T n)+6*θ) + residual T D θ n := by
    rw [h,residual,mul_add]
    ring
  unfold loss
  simp only [e,mul_zero,show 6*(π/9) = 2*π/3 by ring,show 6*(2*π/9) = 4*π/3 by ring]
  exact noisy _ _ _ _ _

theorem limit (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary)) :
    Tendsto (loss T D) atTop (𝓝 0) := by
  have f (θ : ℝ) (p : 0 ≤ θ) : Tendsto (residual T D θ) atTop (𝓝 0) :=
    NativeSlotObserved.recover T D hd hD hT r θ p
  have a := f 0 le_rfl
  have b := f (π/9) (by positivity)
  have c := f (2*π/9) (by positivity)
  have v := ((((a.pow 2).add (b.pow 2)).add (c.pow 2)).const_mul (2/3)).sub
    ((((a.add b).add c).pow 2).const_mul (2/9))
  norm_num at v
  apply v.congr'
  filter_upwards [hd] with n p
  exact (identity T D n p).symm

def total (u : ℕ → ℝ) := ∑ i ∈ Finset.range 6, u i
def power (u : ℕ → ℝ) := ∑ i ∈ Finset.range 6, (u i)^2

theorem aggregate (u : ℕ → ℝ) : total u ^ 2 ≤ 6 * power u := by
  have h : 0 ≤ ∑ i ∈ Finset.range 6, (6*u i - total u)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at h
  unfold power total at *
  norm_num at h
  nlinarith

theorem rawBound (u v w : ℕ → ℝ) :
    X (total u) (total v) (total w) ^ 2 + Y (total u) (total v) (total w) ^ 2 ≤
      4 * (power u + power v + power w) := by
  refine (NativeSlotTriangle.bound _ _ _).trans ?_
  linarith [aggregate u,aggregate v,aggregate w]

theorem sharp (t : ℝ) :
    let u := fun _ : ℕ => t
    let v := fun _ : ℕ => -t
    let w := fun _ : ℕ => (0:ℝ)
    X (total u) (total v) (total w) ^ 2 + Y (total u) (total v) (total w) ^ 2 =
      4 * (power u + power v + power w) := by
  dsimp only
  rw [energy]
  simp [total,power]
  ring

#print axioms sharp
#print axioms aggregate
#print axioms rawBound
#print axioms identity
#print axioms limit
end
end NativeSlotBalanced
