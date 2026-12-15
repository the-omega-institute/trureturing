import NativePrimeCover
namespace NativePrimeArcEnergy
open NativePrimeCover NativePrimeBlocks NativePrimeMoment NativePrimeSparse NativeWords Real Filter
open scoped Topology
noncomputable section

def energy (A : Kernel) (k : ℕ → ℤ) :=
  avg A (fun j => circular (squareError j + 256*(k j:ℝ)) ^ 2)

theorem localArc : ∀ᶠ j in atTop, |squareError j| ≤ 128 := by
  filter_upwards [(square_converges ∅).abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))] with j h
  rw [square_identity ∅ j (by simp),sub_neg_eq_add] at h
  exact h.le

theorem bound (A : Kernel) (k : ℕ → ℤ) (h : ∀ j ∈ A.support, |squareError j| ≤ 128) :
    (avg A squareError)^2 ≤ energy A k := by
  let m := avg A squareError
  have u := compare A (fun j => -(m^2)+2*m*squareError j)
    (fun j => circular (squareError j + 256*(k j:ℝ)) ^ 2) (by
      intro j t
      rw [circular_shift,circular_small _ (h j t),sq_abs]
      nlinarith [sq_nonneg (squareError j-m)])
  rw [affine] at u
  unfold energy
  unfold m at u
  linarith

theorem arcRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (g : 0 ≤ G)
    (k : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2)
    (turns : ℕ → ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      energy (A n) (turns n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  have loc : ∀ᶠ n in atTop, P n → localMean (A n) n K := by
    filter_upwards [small K,s] with n b a
    intro p
    exact radius _ _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (a p)
  obtain ⟨N,v⟩ := eventually_atTop.mp localArc
  constructor
  · rintro ⟨C,hC,c⟩
    apply (sparseMeanRH P A G K g k h s).mp
    refine ⟨C,hC,?_⟩
    filter_upwards [loc,c,eventually_ge_atTop (2*N)] with n b a p
    intro t
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs]
    apply (bound _ _ _).trans (a t)
    intro j u
    have := ((b t).1 j u).1
    exact v j (by omega)
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨M,u⟩ := eventually_atTop.mp c
    refine ⟨8*C,by positivity,?_⟩
    filter_upwards [loc,eventually_ge_atTop (2*N+2*M+2)] with n b p
    intro t
    have w := compare (A n) (fun j => circular (squareError j + 256*(turns n j:ℝ))^2)
      (fun _ => (8*C*windowRate n)^2) (by
        intro j r
        obtain ⟨l,d⟩ := (b t).1 j r
        rw [circular_shift,circular_small _ (v j (by omega))]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have z := (u j (by omega)).trans (mul_le_mul_of_nonneg_left
          (comparable n j (by omega) l d) hC)
        linarith)
    simpa only [energy,avg,← Finset.sum_mul,Kernel.mass,one_mul] using w

#print axioms bound
#print axioms arcRH
end
end NativePrimeArcEnergy
