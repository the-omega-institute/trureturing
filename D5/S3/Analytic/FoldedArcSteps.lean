/- GID: D5/S3/Analytic/FoldedArcSteps
   generality: G
   mirror-B: D5/B/S3/Analytic/FoldedArcSteps
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: classify the steps of an unordered unsigned arithmetic progression -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Analytic.FoldedArcSteps

open scoped BigOperators

/-- Unsigned observations indexed by distance from the largest signed endpoint. -/
def angle (L h : ℝ) (j : ℕ) : ℝ := |L-(j:ℝ)*h|

/-- A mirrored progression with nonnegative center, N intervals, and N+1 samples. -/
theorem endpoint_maximum (N : ℕ) (c h : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    let L := c+(N:ℝ)*h/2
    angle L h 0 = L ∧ ∀ j ≤ N, angle L h j ≤ L := by
  dsimp only
  have hN : 0 ≤ (N:ℝ)*h := by positivity
  constructor
  · simp [angle,abs_of_nonneg (by linarith : 0 ≤ c+(N:ℝ)*h/2)]
  · intro j hj
    have hj' : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
    have h₁ := mul_le_mul_of_nonneg_right hj' hh
    have h₂ : 0 ≤ (j:ℝ)*h := by positivity
    rw [angle,abs_le]
    constructor <;> linarith

def sampleMoment (k n : ℕ) (L h : ℝ) := ∑ j ∈ Finset.range n, (angle L h j)^k

noncomputable def sum2 (n L h : ℝ) :=
  n*L^2 - n*(n-1)*L*h + n*(n-1)*(2*n-1)*h^2/6

noncomputable def sum4 (n L h : ℝ) :=
  n*L^4 - 2*n*(n-1)*L^3*h + n*(n-1)*(2*n-1)*L^2*h^2 -
    n^2*(n-1)^2*L*h^3 + n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*h^4/30

theorem second_moment (n : ℕ) (L h : ℝ) : sampleMoment 2 n L h = sum2 n L h := by
  induction n with
  | zero => simp [sampleMoment,sum2]
  | succ n ih =>
    unfold sampleMoment at ih ⊢
    rw [Finset.sum_range_succ,ih]
    simp only [angle,sq_abs,Nat.cast_succ,sum2]
    ring

theorem fourth_moment (n : ℕ) (L h : ℝ) : sampleMoment 4 n L h = sum4 n L h := by
  induction n with
  | zero => simp [sampleMoment,sum4]
  | succ n ih =>
    unfold sampleMoment at ih ⊢
    rw [Finset.sum_range_succ,ih]
    have habs (x : ℝ) : |x|^4 = x^4 := by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]
    simp only [angle,habs,Nat.cast_succ,sum4]
    ring

/-- With a common endpoint, the second and fourth sample moments force the unique speed alias. -/
theorem step_rigidity (n : ℕ) (hn : 3 ≤ n) {L x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₂ : sampleMoment 2 n L x = sampleMoment 2 n L y)
    (h₄ : sampleMoment 4 n L x = sampleMoment 4 n L y) :
    x = y ∨ ((2*(n:ℝ)-1)*(x+y) = 6*L ∧ (x = 2*y ∨ y = 2*x)) := by
  by_cases he : x = y
  · exact Or.inl he
  right
  simp only [second_moment] at h₂
  simp only [fourth_moment] at h₄
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have f₂ : ((n:ℝ)*(n-1)*(x-y))*((2*n-1)*(x+y)-6*L) = 0 := by
    unfold sum2 at h₂
    linear_combination 6*h₂
  have nz : (n:ℝ)*(n-1)*(x-y) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (sub_ne_zero.mpr he)
  have sumEq := (mul_eq_zero.mp f₂).resolve_left nz
  refine ⟨sub_eq_zero.mp sumEq,?_⟩
  have hL : L = (2*(n:ℝ)-1)*(x+y)/6 := by linarith
  rw [hL] at h₄
  have f₄ : ((n:ℝ)*(n-2)*(n-1)*(n+1)*(2*n-1)*(x-y)*(x+y))*((x-2*y)*(2*x-y)) = 0 := by
    unfold sum4 at h₄
    linear_combination 270*h₄
  have nz' : (n:ℝ)*(n-2)*(n-1)*(n+1)*(2*n-1)*(x-y)*(x+y) ≠ 0 := by
    apply mul_ne_zero _ (by linarith)
    apply mul_ne_zero _ (sub_ne_zero.mpr he)
    have hn0 : (0:ℝ) < n := by linarith
    have hn1 : 0 < (n:ℝ)-1 := by linarith
    have hn2 : 0 < (n:ℝ)-2 := by linarith
    have hn3 : 0 < 2*(n:ℝ)-1 := by linarith
    positivity
  rcases mul_eq_zero.mp ((mul_eq_zero.mp f₄).resolve_left nz') with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith)

private def foldIndex (n : ℕ) (j : Fin n) : Fin n :=
  if h : 2*j.val < n then ⟨2*j.val,by omega⟩ else ⟨2*n-1-2*j.val,by omega⟩

private theorem fold_injective (n : ℕ) : Function.Injective (foldIndex n) := by
  intro j k eq
  have hv := congrArg Fin.val eq
  unfold foldIndex at hv
  split_ifs at hv <;> apply Fin.ext <;> dsimp at hv <;> omega

/-- Doubling the step folds the odd grid back onto itself by an explicit permutation. -/
theorem odd_grid (n : ℕ) (a : ℝ) :
    ∃ p : Equiv.Perm (Fin n), ∀ j : Fin n,
      angle ((2*(n:ℝ)-1)*a) (4*a) j = angle ((2*(n:ℝ)-1)*a) (2*a) (p j) := by
  let p := Equiv.ofBijective (foldIndex n) ⟨fold_injective n,
    Finite.injective_iff_surjective.mp (fold_injective n)⟩
  refine ⟨p,fun j => ?_⟩
  change |(2*(n:ℝ)-1)*a-(j.val:ℝ)*(4*a)| =
    |(2*(n:ℝ)-1)*a-((foldIndex n j).val:ℝ)*(2*a)|
  unfold foldIndex
  split_ifs with h
  · dsimp
    push_cast
    congr 1
    ring
  · dsimp
    have hn : 1 ≤ 2*n := by omega
    have hn' : 2*j.val ≤ 2*n-1 := by omega
    rw [Nat.cast_sub hn',Nat.cast_sub hn]
    push_cast
    rw [← abs_neg ((2*(n:ℝ)-1)*a-(j.val:ℝ)*(4*a))]
    congr 1
    ring

private theorem moment_of_permutation {n : ℕ} {L M x y : ℝ} (p : Equiv.Perm (Fin n))
    (eq : ∀ j : Fin n, angle L x j = angle M y (p j)) (k : ℕ) :
    sampleMoment k n L x = sampleMoment k n M y := by
  unfold sampleMoment
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp_rw [eq]
  exact Equiv.sum_comp p (fun j : Fin n => (angle M y j.val)^k)

/-- An unordered record determines the step except for the double-speed odd grid. -/
theorem unordered_rigidity (N : ℕ) (hn : 2 ≤ N) {c e x y : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hx : 0 < x) (hy : 0 < y) (p : Equiv.Perm (Fin (N+1)))
    (eq : ∀ j : Fin (N+1), angle (c+(N:ℝ)*x/2) x j = angle (e+(N:ℝ)*y/2) y (p j)) :
    (c = e ∧ x = y) ∨ ∃ a : ℝ, 0 < a ∧
      ((c = (N+1:ℕ)*a ∧ x = 2*a ∧ e = a ∧ y = 4*a) ∨
       (e = (N+1:ℕ)*a ∧ y = 2*a ∧ c = a ∧ x = 4*a)) := by
  let L := c+(N:ℝ)*x/2
  let M := e+(N:ℝ)*y/2
  have maxL := endpoint_maximum N c x hc hx.le
  have maxM := endpoint_maximum N e y he hy.le
  dsimp only at maxL maxM
  have same : L = M := by
    apply le_antisymm
    · calc
        L = angle L x (0 : Fin (N+1)) := maxL.1.symm
        _ = angle M y (p 0) := eq 0
        _ ≤ M := maxM.2 _ (by have := (p 0).isLt; omega)
    · obtain ⟨k,hk⟩ := p.surjective 0
      calc
        M = angle M y (0 : Fin (N+1)) := maxM.1.symm
        _ = angle L x k := by rw [← hk]; exact (eq k).symm
        _ ≤ L := maxL.2 _ (by have := k.isLt; omega)
  have hm (k : ℕ) : sampleMoment k (N+1) L x = sampleMoment k (N+1) L y := by
    calc
      _ = sampleMoment k (N+1) M y := moment_of_permutation p eq k
      _ = _ := by rw [same]
  have result := step_rigidity (N+1) (by omega) hx hy (hm 2) (hm 4)
  change c+(N:ℝ)*x/2 = e+(N:ℝ)*y/2 at same
  rcases result with h | ⟨hs,hd⟩
  · left
    rw [h] at same
    exact ⟨by linarith,h⟩
  · dsimp [L] at hs
    push_cast at hs
    rcases hd with h | h
    · refine Or.inr ⟨y/2,by positivity,Or.inr ?_⟩
      rw [h] at hs same ⊢
      push_cast
      constructor <;> [nlinarith; constructor <;> [ring; constructor <;> nlinarith]]
    · refine Or.inr ⟨x/2,by positivity,Or.inl ?_⟩
      rw [h] at hs same ⊢
      push_cast
      constructor <;> [nlinarith; constructor <;> [ring; constructor <;> nlinarith]]

/-- The maximum observation alone decides the radius restriction for every sample. -/
theorem within_arc (N : ℕ) {c h R : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    (∀ j ≤ N, angle (c+(N:ℝ)*h/2) h j ≤ R) ↔ c+(N:ℝ)*h/2 ≤ R := by
  obtain ⟨first,bound⟩ := endpoint_maximum N c h hc hh
  constructor
  · intro all
    simpa only [first] using all 0 (Nat.zero_le _)
  · intro hR j hj
    exact (bound j hj).trans hR

/-- Changing the sign of the center reverses the sample indices. -/
theorem mirrored_center (N j : ℕ) (hj : j ≤ N) (c h : ℝ) :
    |(-c)+h*((j:ℝ)-(N:ℝ)/2)| = |c+h*(((N-j:ℕ):ℝ)-(N:ℝ)/2)| := by
  rw [Nat.cast_sub hj,← abs_neg (c+h*(((N:ℝ)-(j:ℝ))-(N:ℝ)/2))]
  congr 1
  ring

end D5.S3.Analytic.FoldedArcSteps
