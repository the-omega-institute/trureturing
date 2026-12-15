import NativePrimeBlocks
namespace NativePrimeCover
open NativePrimeBlocks NativePrimeSparse NativePrimeMoment NativeWords Real Filter
noncomputable section

def cover (P : ℕ → Prop) (G : ℝ) :=
  ∀ᶠ n in atTop, ∃ m : ℕ, P m ∧ n ≤ 2*m ∧ m ≤ 2*n ∧ |(m:ℝ)-n| ≤ G*log n^2

theorem sparseCover (P : ℕ → Prop) (G : ℝ) (h : mesh P G) : cover P G := by
  filter_upwards [h] with n t
  obtain ⟨a,b,p,_,l,m,u,_,v⟩ := t
  refine ⟨a,p,l,by omega,?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr m))]
  linarith [show (n:ℝ) ≤ b by exact_mod_cast u]

theorem chooseSample (P : ℕ → Prop) (G : ℝ) (g : 0 ≤ G) (h : cover P G) :
    ∃ f : ℕ → ℕ, (∀ n, P n → f n = n) ∧ ∀ᶠ n in atTop,
      P (f n) ∧ n ≤ 2*f n ∧ f n ≤ 2*n ∧ |(f n:ℝ)-n| ≤ G*log n^2 := by
  classical
  obtain ⟨N,t⟩ := eventually_atTop.mp h
  choose m b using t
  let f := fun n => if P n then n else if a : N ≤ n then m n a else n
  refine ⟨f,fun n p => by simp [f,p],?_⟩
  filter_upwards [eventually_ge_atTop N] with n u
  by_cases p : P n
  · rw [show f n = n by simp [f,p]]
    refine ⟨p,by omega,by omega,?_⟩
    rw [sub_self,abs_zero]
    positivity
  · simpa only [f,ite_eq_right p,dite_eq_left u] using b n u

theorem sparseMeanRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (g : 0 ≤ G)
    (k : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |avg (A n) squareError| ≤ C*windowRate n)
      ↔ RiemannHypothesis := by
  obtain ⟨f,idf,b⟩ := chooseSample P G g h
  have top : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [b,eventually_ge_atTop (2*N)] with n t p
    have := t.2.1
    omega
  have d : narrow (fun n => A (f n)) (4*K+G) := by
    filter_upwards [b,top.eventually s,eventually_ge_atTop 2] with n t u p
    obtain ⟨a,l,r,w⟩ := t
    intro j v
    apply (abs_sub_le _ (f n:ℝ) _).trans
    linarith [u a j v,mul_le_mul_of_nonneg_left (nearby n (f n) p l r) k]
  rw [← singleRH _ _ (by positivity : 0 ≤ 4*K+G) d]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨8*C,by positivity,?_⟩
    filter_upwards [b,top.eventually c,eventually_ge_atTop 2] with n t u p
    have w := (u t.1).trans (mul_le_mul_of_nonneg_left
      (comparable n (f n) p t.2.1 t.2.2.1) hC)
    linarith
  · rintro ⟨C,hC,c⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with n t
    intro p
    rwa [idf n p] at t

#print axioms sparseCover
#print axioms sparseMeanRH
end
end NativePrimeCover
