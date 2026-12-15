import NativeSlotHopfFan
namespace NativeSlotHopfCenter
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotHopfDefect
open NativeSlotHopfComplex NativeSlotHopfTriangle NativeSlotHopfFan
noncomputable section

def pole (t : ℝ) : H :=
  let r := Real.sqrt (1+t^2)
  ⟨1/r,0,t/r,0⟩

theorem unitPole (t : ℝ) : dot (pole t) (pole t) = 1 := by
  have p : 0 < 1+t^2 := by positivity
  have r := Real.sqrt_pos.mpr p
  simp [dot,pole]
  field_simp
  nlinarith [Real.sq_sqrt p.le]

def forbidden (x : H) := (x.b*x.d-x.a*x.c)/(x.c^2+x.d^2)

theorem excluded (t : ℝ) (x : H) (h : dot x x = 1)
    (z : edge (hopf (pole t)) (hopf x) = 0) : t = forbidden x := by
  rw [← edgeFormula _ _ (unitPole t) h] at z
  have l : link (pole t) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp z)
  have a := congrArg Complex.re l
  have b := congrArg Complex.im l
  have r : 0 < Real.sqrt (1+t^2) := by positivity
  simp [link,pole,J,dot] at a b
  field_simp at a b
  have nz : x.c^2+x.d^2 ≠ 0 := by
    intro e
    have c : x.c = 0 := by nlinarith [sq_nonneg x.d]
    have d : x.d = 0 := by nlinarith [sq_nonneg x.c]
    simp [c,d] at a b
    simp [dot,a,b,c,d] at h
  apply (eq_div_iff nz).mpr
  linear_combination x.c * a - x.d * b

def faces (u : Base) (p : ℕ → Base) (n : ℕ) :=
  ∏ k ∈ Finset.range n, triangle u (p k) (p (k+1))
def spokes (u : Base) (p : ℕ → Base) (n : ℕ) :=
  ∏ k ∈ Finset.range n, (edge u (p k) : ℂ)

theorem path (a : H) (ha : dot a a = 1) (x : ℕ → H)
    (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    faces (hopf a) (hopf ∘ x) n * link a (x 0) =
    amp x n * link a (x n) * spokes (hopf a) (hopf ∘ x) n := by
  induction n with
  | zero => simp [faces,amp,spokes]
  | succ n ih =>
    unfold faces amp spokes at ih ⊢
    simp only [Finset.prod_range_succ,Function.comp_apply] at ih ⊢
    rw [mul_right_comm, ih, three _ _ _ ha (h _) (h _), ← back a (x n) ha (h n)]
    ring

theorem closed (a : H) (ha : dot a a = 1) (x : ℕ → H)
    (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    faces (hopf a) (hopf ∘ x) n * triangle (hopf a) (hopf (x n)) (hopf (x 0)) =
    recoverC (hopf ∘ x) n * spokes (hopf a) (hopf ∘ x) (n+1) := by
  rw [three _ _ _ ha (h n) (h 0), NativeSlotHopfComplex.recover x h n]
  have e := path a ha x h n
  unfold spokes at e ⊢
  rw [Finset.prod_range_succ]
  simp only [Function.comp_apply] at e ⊢
  rw [← back a (x n) ha (h n)]
  linear_combination (link (x n) a * link (x 0) (x n)) * e

theorem finiteSearch (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    ∃ j : ℕ, j < n+2 ∧
      let u := hopf (pole j)
      let p := hopf ∘ x
      spokes u p (n+1) ≠ 0 ∧
      recoverC p n = faces u p n * triangle u (p n) (p 0) / spokes u p (n+1) := by
  let bad := (Finset.range (n+1)).image (forbidden ∘ x)
  have ex : ∃ j : ℕ, j < n+2 ∧ (j : ℝ) ∉ bad := by
    by_contra! he
    have sub : (Finset.range (n+2)).image (Nat.cast : ℕ → ℝ) ⊆ bad := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact he j (Finset.mem_range.mp hj)
    have le := (Finset.card_le_card sub).trans (Finset.card_image_le (s := Finset.range (n+1)) (f := forbidden ∘ x))
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range,Finset.card_range] at le
    omega
  obtain ⟨j,hj,good⟩ := ex
  have nz : spokes (hopf (pole j)) (hopf ∘ x) (n+1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply Complex.ofReal_ne_zero.mpr
    intro z
    exact good (Finset.mem_image.mpr ⟨k,hk,(excluded j (x k) (h k) z).symm⟩)
  exact ⟨j,hj,nz,(eq_div_iff nz).mpr (closed _ (unitPole j) x h n).symm⟩

#print axioms closed
#print axioms finiteSearch
end
end NativeSlotHopfCenter
