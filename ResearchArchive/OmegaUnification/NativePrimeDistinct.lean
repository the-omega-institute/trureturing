import NativePrimeLimit
import D5.S3.Weil.PrimeAddress.PrimeLogIndependence
namespace NativePrimeDistinct
open NativeWords Finset Real ArithmeticFunction
open D5.S3.Weil.PrimeAddress.PrimeLogIndependence
noncomputable section

theorem extract (p : ℕ) : ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ q : ℕ, q.Prime →
    L (Real.log q) = if q = p then 1 else 0 := by
  let f := Finsupp.linearCombination ℚ (fun q : Nat.Primes => Real.log q)
  obtain ⟨g,h⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr prime_log_rational_independence)
  let b : Nat.Primes → ℚ := fun q => if q.val = p then 1 else 0
  refine ⟨(Finsupp.linearCombination ℚ b).comp g,fun q hq => ?_⟩
  have e := LinearMap.congr_fun h (Finsupp.single (⟨q,hq⟩ : Nat.Primes) 1)
  rw [LinearMap.comp_apply,LinearMap.id_apply] at e
  unfold f at e
  erw [Finsupp.linearCombination_single,one_smul] at e
  erw [LinearMap.comp_apply,e,Finsupp.linearCombination_single,one_smul]

variable {p : ℕ} {L : ℝ →ₗ[ℚ] ℚ}
theorem coeff (h : ∀ q : ℕ, q.Prime → L (Real.log q) = if q = p then 1 else 0)
    (n : ℕ) (hn : n ≠ 0) : L (Real.log n) = n.factorization p := by
  have e : (n:ℝ) = ∏ q ∈ n.primeFactors, (q:ℝ)^n.factorization q := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [e,Real.log_prod (by
    intro q hq
    have := (Nat.mem_primeFactors.mp hq).1.pos
    positivity),map_sum]
  rw [Finset.sum_eq_single p]
  · by_cases hp : p.Prime
    · rw [Real.log_pow,← nsmul_eq_mul,map_nsmul,h p hp,ite_eq_left rfl,nsmul_eq_mul,mul_one]
    · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  · intro q hq ne
    rw [Real.log_pow,← nsmul_eq_mul,map_nsmul,h q (Nat.mem_primeFactors.mp hq).1,ite_eq_right ne,smul_zero]
  · intro a
    have z : n.factorization p = 0 := by
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d => a (Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩))
      exact Nat.factorization_eq_zero_of_not_prime n hp
    simp [z]

theorem geom (hp : p.Prime) (N : ℕ) :
    ∑ i ∈ range N, (1:ℚ) / (p:ℚ)^(i+1) ≤ 1-1/(p:ℚ)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have a : (0:ℚ) < p := by linarith
    have b : 2/((p:ℚ)^n*p) ≤ 1/(p:ℚ)^n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ (p:ℚ)^n)]
    rw [show (2:ℚ) = 1+1 by norm_num,add_div] at b
    linarith

theorem mass (hp : p.Prime)
    (h : ∀ q : ℕ, q.Prime → L (Real.log q) = if q = p then 1 else 0) (N : ℕ) :
    let a := L (∑ d ∈ Ioc 0 N, vonMangoldt d / (d:ℝ))
    0 ≤ a ∧ a ≤ 1 := by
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
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
  rw [sum_image (by
    intro i _ j _ eq
    have := (pow_right_strictMono₀ hp.one_lt).injective eq
    omega)]
  push_cast
  exact (geom hp N).trans (sub_le_self _ (by positivity))

theorem injective (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0)
    (e : squareError i = squareError j) : i = j := by
  unfold squareError Mertens.E₁Λ at e
  simp only [add_left_inj,← Nat.cast_pow,Nat.floor_natCast] at e
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at e
  apply Nat.factorization_inj hi hj
  ext p
  by_cases hp : p.Prime
  · obtain ⟨F,h⟩ := extract p
    have a := mass hp h (i^2)
    have b := mass hp h (j^2)
    dsimp only at a b
    have t := congrArg F e
    rw [map_sub,map_sub,← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul,map_nsmul,
      coeff h i hi,coeff h j hj,nsmul_eq_mul,nsmul_eq_mul] at t
    rcases lt_trichotomy (i.factorization p) (j.factorization p) with u|u|u
    · have v : (i.factorization p:ℚ)+1 ≤ j.factorization p := by exact_mod_cast u
      linarith
    · exact u
    · have v : (j.factorization p:ℚ)+1 ≤ i.factorization p := by exact_mod_cast u
      linarith
  · rw [Nat.factorization_eq_zero_of_not_prime i hp,Nat.factorization_eq_zero_of_not_prime j hp]

#print axioms injective
#print axioms mass
end
end NativePrimeDistinct
