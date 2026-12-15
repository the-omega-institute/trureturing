import NativeSlotCircle
namespace NativeSlotStereo
open NativeSlotCircle NativeSlotHorizontal NativeSlotGauge
noncomputable section

def den (x y : ℝ) := 1+x^2+y^2
def unit (x y : ℝ) : V :=
  let t := Real.sqrt (2*den x y)
  ((1+x)/t,y/t,y/t,(x-1)/t)
def out (x y : ℝ) : Y := (2*x/den x y,(x^2+y^2-1)/den x y,-2*y/den x y)
def err (p : Y) (u v : ℝ) := (p.1-u)^2+p.2.1^2+(p.2.2+v)^2

theorem pos (x y : ℝ) : 0 < den x y := by unfold den; positivity

theorem realizes (x y : ℝ) : cost (unit x y) = 1 ∧ H (unit x y) = out x y := by
  let t := Real.sqrt (2*den x y)
  have h := pos x y
  have ht : 0 < t := by unfold t; positivity
  have e : t^2 = 2*den x y := Real.sq_sqrt (by positivity)
  simp only [unit,cost,H,NativeSlotVertical.hopf,out,Prod.mk.injEq]
  unfold t at ht e
  generalize Real.sqrt (2*den x y) = z at *
  have hz : 0 < z := ht
  have ez : z^2 = 2*den x y := e
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [ez] <;> unfold den <;> ring

theorem exactError (x y u v : ℝ) (h : u^2+v^2 = 1) :
    err (out x y) u v = 2*((x-u)^2+(y-v)^2)/den x y := by
  have p := pos x y
  simp only [err,out]
  field_simp
  unfold den
  linear_combination ((1+x^2+y^2)^2-2*(1+x^2+y^2))*h

def Gain (f : ℝ → ℝ → Y) (K : ℝ) :=
  (∀ x y, norm3 (f x y) = 1) ∧ ∀ x y u v : ℝ, u^2+v^2 = 1 →
    err (f x y) u v ≤ K*((x-u)^2+(y-v)^2)

theorem sharp : IsLeast {K : ℝ | ∃ f, Gain f K} 2 := by
  constructor
  · refine ⟨out,?_,?_⟩
    · intro x y
      have p := pos x y
      simp only [norm3,out]
      field_simp
      unfold den
      ring
    · intro x y u v h
      rw [exactError x y u v h]
      exact div_le_self (by positivity) (by unfold den; nlinarith [sq_nonneg x,sq_nonneg y])
  · rintro k ⟨f,h,b⟩
    have i := b 0 0 1 0 (by norm_num)
    have j := b 0 0 (-1) 0 (by norm_num)
    have l := h 0 0
    unfold norm3 at l
    unfold err at i j
    linarith

open Filter
open scoped Topology

theorem transfer (x y u v : ℕ → ℝ) (h : ∀ n, u n ^ 2 + v n ^ 2 = 1)
    (e : Tendsto (fun n => (x n-u n)^2+(y n-v n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => err (H (unit (x n) (y n))) (u n) (v n)) atTop (𝓝 0) := by
  have l := e.const_mul (2:ℝ)
  rw [mul_zero] at l
  refine squeeze_zero (fun n => ?_) (fun n => ?_) l
  · unfold err
    positivity
  · rw [(realizes _ _).2,exactError _ _ _ _ (h n)]
    exact div_le_self (by positivity) (by unfold den; nlinarith [sq_nonneg (x n),sq_nonneg (y n)])

#print axioms transfer
#print axioms realizes
#print axioms exactError
#print axioms sharp
end
end NativeSlotStereo
