import NativePrimeDistinct
namespace NativePrimePairs
open NativeWords NativePrimeDistinct Finset ArithmeticFunction
noncomputable section
variable {p : ℕ} {L : ℝ →ₗ[ℚ] ℚ}
theorem strictMass (hp : p.Prime)
    (h : ∀ q : ℕ, q.Prime → L (Real.log q) = if q = p then 1 else 0) (N : ℕ) :
    let a := L (∑ d ∈ Ioc 0 N, vonMangoldt d / (d:ℝ))
    0 ≤ a ∧ a < 1 := by
  let S := (Ioc 0 N).filter fun d => IsPrimePow d ∧ d.minFac = p
  have e : L (∑ d ∈ Ioc 0 N, vonMangoldt d / (d:ℝ)) = ∑ d ∈ S, (1:ℚ)/d := by
    unfold S
    rw [map_sum,sum_filter]
    apply sum_congr rfl
    intro d hd
    rw [show vonMangoldt d / (d:ℝ) = (1/(d:ℚ)) • vonMangoldt d by
      rw [Rat.smul_def]; push_cast; ring, map_smul,vonMangoldt_apply]
    by_cases t : IsPrimePow d
    · rw [ite_eq_left t,h _ (Nat.minFac_prime (by have := t.one_lt; omega))]
      by_cases b : d.minFac = p <;> simp [t,b]
    · simp [t]
  dsimp only
  rw [e]
  refine ⟨sum_nonneg (fun d _ => by positivity),?_⟩
  have sub : S ⊆ (range N).image (fun i => p^(i+1)) := by
    intro d hd
    obtain ⟨r,t,b⟩ := mem_filter.mp hd
    obtain ⟨a,c⟩ := mem_Ioc.mp r
    have f := t.minFac_pow_factorization_eq
    rw [b] at f
    have z : d.factorization p ≠ 0 := by
      intro z
      rw [z,pow_zero] at f
      have := t.one_lt
      omega
    have := Nat.factorization_lt p a.ne'
    exact mem_image.mpr ⟨d.factorization p - 1,mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel (by omega),f]⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans_lt
  rw [sum_image (by
    intro i _ j _ eq
    have := (pow_right_strictMono₀ hp.one_lt).injective eq
    omega)]
  push_cast
  have := hp.pos
  exact (geom hp N).trans_lt (sub_lt_self _ (by positivity))

theorem window (hp : p.Prime)
    (h : ∀ q : ℕ, q.Prime → L (Real.log q) = if q = p then 1 else 0)
    (n : ℕ) (hn : n ≠ 0) :
    let a := L (squareError n) - L Real.eulerMascheroniConstant + 2*(n.factorization p:ℚ)
    0 ≤ a ∧ a < 1 := by
  unfold squareError Mertens.E₁Λ
  rw [← Nat.cast_pow,Nat.floor_natCast,Nat.cast_pow,Real.log_pow,map_add,map_sub,
    ← nsmul_eq_mul,map_nsmul,coeff h n hn,nsmul_eq_mul]
  norm_num
  have t := strictMass hp h (n^2)
  dsimp only at t
  simpa only [map_sum] using t

theorem product (i j k l : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (e : squareError i + squareError j = squareError k + squareError l) : i*j = k*l := by
  apply Nat.factorization_inj (mul_ne_zero hi hj) (mul_ne_zero hk hl)
  ext p
  by_cases hp : p.Prime
  · obtain ⟨F,h⟩ := extract p
    have a := window hp h i hi
    have b := window hp h j hj
    have c := window hp h k hk
    have d := window hp h l hl
    dsimp only at a b c d
    have t := congrArg F e
    rw [map_add,map_add] at t
    rw [Nat.factorization_mul hi hj,Nat.factorization_mul hk hl,Finsupp.add_apply,Finsupp.add_apply]
    rcases lt_trichotomy (i.factorization p+j.factorization p)
      (k.factorization p+l.factorization p) with u|u|u
    · have v : (i.factorization p:ℚ)+j.factorization p+1 ≤
          (k.factorization p:ℚ)+l.factorization p := by exact_mod_cast u
      linarith
    · exact u
    · have v : (k.factorization p:ℚ)+l.factorization p+1 ≤
          (i.factorization p:ℚ)+j.factorization p := by exact_mod_cast u
      linarith
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem absoluteTail : ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → j ≠ 0 →
    (|squareError i| = |squareError j| ↔ i = j) := by
  suffices t : ∃ N : ℕ, 0 < N ∧ ∀ i j : ℕ, N ≤ i → j ≠ 0 →
      squareError i + squareError j ≠ 0 by
    obtain ⟨N,hN,r⟩ := t
    refine ⟨N,fun i j hi hj => ⟨fun e => ?_,fun e => by rw [e]⟩⟩
    rcases abs_eq_abs.mp e with a|a
    · exact NativePrimeDistinct.injective i j (by omega) hj a
    · exact (r i j hi hj (eq_neg_iff_add_eq_zero.mp a)).elim
  by_cases h : ∃ k l : ℕ, k ≠ 0 ∧ l ≠ 0 ∧ squareError k + squareError l = 0
  · obtain ⟨k,l,hk,hl,z⟩ := h
    refine ⟨k*l+1,by omega,fun i j hi hj e => ?_⟩
    have f := product i j k l (by omega) hj hk hl (e.trans z.symm)
    have g : i ≤ i*j := Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hj)
    omega
  · exact ⟨1,by decide,fun i j hi hj e => h ⟨i,j,by omega,hj,e⟩⟩

#print axioms product
#print axioms absoluteTail
end
end NativePrimePairs
