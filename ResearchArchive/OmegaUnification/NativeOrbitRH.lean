import NativeExpandingRH
namespace NativeOrbitRH
open NativeWords NativeExpandingRH Real Filter
noncomputable section

def edgeGap (i j : ℕ) := |squareError i ^ 2 - squareError j ^ 2|

def path (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i = j
  | k+1, i, j => i = j ∨ ∃ m, i ≤ m ∧ R i m ∧ path R k m j

theorem chain (R : ℕ → ℕ → Prop) (B : ℝ) (hb : 0 ≤ B) (n : ℕ)
    (h : ∀ i ≥ n, ∀ j ≥ i, R i j → edgeGap i j ≤ B)
    (k i j : ℕ) (hi : n ≤ i) (p : path R k i j) : edgeGap i j ≤ k*B := by
  induction k generalizing i with
  | zero =>
    change i = j at p
    simp [edgeGap,p]
  | succ k ih =>
    rw [path] at p
    rcases p with rfl|⟨m,hm,e,t⟩
    · simp only [edgeGap,sub_self,abs_zero]; positivity
    have a := h i hi m hm e
    have b := ih m (hi.trans hm) t
    unfold edgeGap at *
    rw [Nat.cast_succ]
    linarith [abs_sub_le (squareError i ^ 2) (squareError m ^ 2) (squareError j ^ 2)]

theorem criterion (R : ℕ → ℕ → Prop) (K : ℕ)
    (reach : ∀ᶠ n in atTop, ∃ j, 2*n ≤ j ∧ path R K n j) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ j ≥ i, R i j →
      edgeGap i j ≤ (C*windowRate i)^2) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨N,u⟩ := eventually_atTop.mp (reach.and h)
    have e (n : ℕ) : ∃ j, N ≤ n → 2*n ≤ j ∧ path R K n j := by
      by_cases hn : N ≤ n
      · obtain ⟨j,w⟩ := (u n hn).1
        exact ⟨j,fun _ => w⟩
      exact ⟨0,fun a => (hn a).elim⟩
    choose F hf using e
    have f : ∀ᶠ n in atTop, 2*n ≤ F n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hf n hn).1
    apply NativeExpandingRH.fromSquares F f (√K*C) (by positivity)
    filter_upwards [eventually_ge_atTop N,decreasing] with n hn d
    rw [mul_assoc,mul_pow (√K),sq_sqrt (by positivity : (0:ℝ) ≤ K)]
    refine chain R _ (sq_nonneg _) n ?_ K n (F n) le_rfl (hf n hn).2
    intro i hi j hj r
    apply ((u i (hn.trans hi)).2 j hj r).trans
    exact pow_le_pow_left₀ (by unfold windowRate; positivity)
      (mul_le_mul_of_nonneg_left (d i hi) hC) 2
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    obtain ⟨N,u⟩ := eventually_atTop.mp h
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop N,decreasing] with i hi d
    intro j hj _
    have a := pow_le_pow_left₀ (abs_nonneg _) (u i hi) 2
    have b := pow_le_pow_left₀ (abs_nonneg _) ((u j (hi.trans hj)).trans
      (mul_le_mul_of_nonneg_left (d j hj) hC)) 2
    rw [sq_abs] at a b
    rw [edgeGap,abs_le]
    constructor <;> linarith [sq_nonneg (squareError i),sq_nonneg (squareError j)]

def nextIndex (i : ℕ) := (3*i+1)/2

theorem threeHalves :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, edgeGap i (nextIndex i) ≤ (C*windowRate i)^2) ↔
      RiemannHypothesis := by
  let R := fun i j => j = nextIndex i
  have h : ∀ᶠ n in atTop, ∃ j, 2*n ≤ j ∧ path R 2 n j := by
    filter_upwards with n
    refine ⟨nextIndex (nextIndex n),by unfold nextIndex; omega,?_⟩
    rw [path]
    refine Or.inr ⟨nextIndex n,by unfold nextIndex; omega,rfl,?_⟩
    rw [path]
    exact Or.inr ⟨nextIndex (nextIndex n),by unfold nextIndex; omega,rfl,rfl⟩
  rw [← criterion R 2 h]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with i a
    intro j _ e
    exact (show j = nextIndex i from e).symm ▸ a
  · rintro ⟨C,hC,c⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with i a
    exact a (nextIndex i) (by unfold nextIndex; omega) rfl

#print axioms threeHalves
#print axioms chain
#print axioms criterion
end
end NativeOrbitRH
