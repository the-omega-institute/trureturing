import NativePrimeSparse
namespace NativePrimeMoment
open NativePrimeSparse NativeWords Real Filter Finset
noncomputable section

structure Kernel where
  support : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ j ∈ support, 0 ≤ w j
  mass : ∑ j ∈ support, w j = 1

def avg (A : Kernel) (f : ℕ → ℝ) := ∑ j ∈ A.support, A.w j * f j

theorem compare (A : Kernel) (f g : ℕ → ℝ) (h : ∀ j ∈ A.support, f j ≤ g j) :
    avg A f ≤ avg A g :=
  sum_le_sum fun j t => mul_le_mul_of_nonneg_left (h j t) (A.pos j t)

theorem affine (A : Kernel) (a b : ℝ) (f : ℕ → ℝ) :
    avg A (fun j => a+b*f j) = a+b*avg A f := by
  simp only [avg,mul_add,sum_add_distrib,← sum_mul,A.mass,one_mul]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

def localMean (A : Kernel) (n : ℕ) (K : ℝ) :=
  (∀ j ∈ A.support, n ≤ 2*j ∧ j ≤ 2*n) ∧
  avg A (fun j => |(j:ℝ)-n|) ≤ K*log n^2

theorem cost (n i j : ℕ) (p : 2 ≤ n) (l : n ≤ 2*i) (u : i ≤ j) :
    squareError i ≤ squareError j + (4/(n:ℝ))*((j:ℝ)-i) := by
  have a : 0 < i := by omega
  have b : 0 < n := by omega
  apply (drift _ _ a u).trans
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have d : (n:ℝ) ≤ 2*i := by exact_mod_cast l
  have e : (0:ℝ) ≤ j-(i:ℝ) := sub_nonneg.mpr (by exact_mod_cast u)
  linarith [mul_le_mul_of_nonneg_left d e]

theorem squeeze (n : ℕ) (p : 2 ≤ n) (K : ℝ) (A B : Kernel)
    (a : localMean A n K) (b : localMean B n K)
    (l : ∀ j ∈ A.support, j ≤ n) (r : ∀ j ∈ B.support, n ≤ j) :
    avg A squareError - 4*K*windowRate n ≤ squareError n ∧
    squareError n ≤ avg B squareError + 4*K*windowRate n := by
  let f := fun j : ℕ => |(j:ℝ)-n|
  have d (T : Kernel) (h : localMean T n K) :
      4/(n:ℝ)*avg T f ≤ 4*K*windowRate n := by
    apply (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 4/(n:ℝ))).trans
    unfold windowRate
    exact le_of_eq (by ring)
  have x := compare A squareError (fun j => squareError n + 4/(n:ℝ)*f j) (by
    intro j t
    unfold f
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (l j t)))]
    exact cost n j n p (a.1 j t).1 (l j t))
  have y := compare B (fun j => squareError n + (-(4/(n:ℝ)))*f j) squareError (by
    intro j t
    unfold f
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (r j t)))]
    linarith [cost n n j p (by omega) (r j t)])
  rw [affine] at x y
  constructor <;> linarith [d A a,d B b]

theorem momentRH (P : ℕ → Prop) (A B : ℕ → Kernel) (K : ℝ) (k : 0 ≤ K)
    (grid : mesh P K)
    (h : ∀ᶠ n in atTop, P n → localMean (A n) n K ∧ localMean (B n) n K ∧
      (∀ j ∈ (A n).support, j ≤ n) ∧ (∀ j ∈ (B n).support, n ≤ j)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      -(C*windowRate n) ≤ avg (A n) squareError ∧
      avg (B n) squareError ≤ C*windowRate n) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    apply (sparse P K k grid).mp
    refine ⟨C+4*K,by positivity,?_⟩
    filter_upwards [c,h,eventually_ge_atTop 2] with n t u p
    intro hn
    obtain ⟨a,b,l,r⟩ := u hn
    obtain ⟨x,y⟩ := squeeze n p K _ _ a b l r
    apply abs_le.mpr
    constructor <;> linarith [t hn]
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨N,g⟩ := eventually_atTop.mp c
    refine ⟨8*C,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop (2*N+2)] with n u p
    intro hn
    obtain ⟨a,b,_,_⟩ := u hn
    have d (T : Kernel) (v : localMean T n K) (j : ℕ) (t : j ∈ T.support) :
        |squareError j| ≤ 8*C*windowRate n := by
      obtain ⟨l,r⟩ := v.1 j t
      have z := (g j (by omega)).trans (mul_le_mul_of_nonneg_left
        (comparable n j (by omega) l r) hC)
      linarith
    have x := compare (A n) (fun _ => -(8*C*windowRate n)) squareError
      (fun j t => (abs_le.mp (d _ a j t)).1)
    have y := compare (B n) squareError (fun _ => 8*C*windowRate n)
      (fun j t => (abs_le.mp (d _ b j t)).2)
    simpa only [avg,← sum_mul,Kernel.mass,one_mul] using And.intro x y

#print axioms momentRH
#print axioms squeeze
end
end NativePrimeMoment
