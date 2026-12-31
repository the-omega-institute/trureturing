/- GID: D5/S3/Quantum/Matrix/Orthostochastic/PrimeQuantumReturnGram
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/PrimeQuantumReturnGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Odd-state real-basis exclusion by actual stochastic return diagonals and conditional complex unitary realization. -/
import D5.S3.QuadraticForms.BalancedMarkovGram
import D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped Matrix
set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.Matrix.Orthostochastic.PrimeQuantumReturnGram

open D5.S3.QuadraticForms.BalancedMarkovGram

variable {β : Type*} [Fintype β] [DecidableEq β]

def flat : ℝ := 1/(Fintype.card β:ℝ)

def NearFlat (Q : Matrix β β ℝ) (δ : ℝ) : Prop :=
  ∀ i j, |Q i j-flat (β:=β)| < δ

omit [DecidableEq β] in
theorem row_centered_sq (Q : Matrix β β ℝ) (hr : RowsOne Q)
    (hD : (Fintype.card β:ℝ) ≠ 0) (i : β) :
    ∑ j, (Q i j-flat (β:=β))^2 =
      (Q*Q.transpose) i i-flat (β:=β) := by
  have h : ∀ j, (Q i j-flat (β:=β))^2 =
      Q i j*Q i j-2*flat (β:=β)*Q i j+(flat (β:=β))^2 := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr i,
    Matrix.mul_apply, Matrix.transpose_apply, flat, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rw [Finset.card_univ]
  ring

omit [DecidableEq β] in
theorem return_diag_near_flat (Q K : Matrix β β ℝ) (hr : RowsOne Q)
    (hD : (Fintype.card β:ℝ) ≠ 0) (hK : Q*Q.transpose=K)
    (δ : ℝ) (hδ : 0 < δ) (hd : ∀ i, K i i-flat (β:=β) < δ^2) :
    NearFlat Q δ := by
  intro i j
  have hh := Finset.single_le_sum (f := fun k => (Q i k-flat (β:=β))^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [row_centered_sq Q hr hD i,hK] at hh
  have hs := lt_of_le_of_lt hh (hd i)
  exact (sq_lt_sq.mp hs).trans_eq (abs_of_pos hδ)

def rowSign (x : ℝ) : ℤ := if 0 ≤ x then 1 else -1

theorem rowSign_value (x : ℝ) :
    (rowSign x:ℝ) * |x| = x := by
  by_cases h : 0 ≤ x
  · simp [rowSign,h,abs_of_nonneg h]
  · simp [rowSign,h,abs_of_neg (lt_of_not_ge h)]

theorem rowSign_abs (x : ℝ) : |(rowSign x:ℝ)| = 1 := by
  unfold rowSign
  split <;> norm_num

omit [DecidableEq β] in
theorem odd_sign_sum_nonzero (x : β → ℝ) (hn : Odd (Fintype.card β)) :
    ∑ j, rowSign (x j) ≠ 0 := by
  let g : β → ℤ := fun j => if 0 ≤ x j then 1 else 0
  have he (j : β) : rowSign (x j) = 2*g j-1 := by
    unfold rowSign g
    split <;> norm_num
  intro h
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at h
  obtain ⟨a,ha⟩ := hn
  have hh : (Fintype.card β:ℤ) = 2*(a:ℤ)+1 := by exact_mod_cast ha
  omega

omit [DecidableEq β] in
theorem odd_sign_sum_lower (x : β → ℝ) (hn : Odd (Fintype.card β)) :
    1 ≤ |∑ j, (rowSign (x j):ℝ)| := by
  have h := odd_sign_sum_nonzero x hn
  have hi : 1 ≤ |∑ j, rowSign (x j)| := by
    by_cases hp : 0 ≤ ∑ j, rowSign (x j)
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg (lt_of_not_ge hp)]; omega
  exact_mod_cast hi

theorem product_abs_near (a b u δ : ℝ) (hu : δ < u) (hδ : 0 < δ)
    (ha : |a^2-u|<δ) (hb : |b^2-u|<δ) :
    abs (abs (a*b) - u) < δ := by
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  have hL : 0 < u-δ := by linarith
  have hU : 0 < u+δ := by linarith
  have h1 : u-δ < a^2 := by linarith
  have h2 : u-δ < b^2 := by linarith
  have h3 : a^2 < u+δ := by linarith
  have h4 : b^2 < u+δ := by linarith
  have hlo : (u-δ)^2 < (a*b)^2 := by
    rw [mul_pow,pow_two]
    exact mul_lt_mul h1 h2.le hL (by positivity)
  have hhi : (a*b)^2 < (u+δ)^2 := by
    calc
      _ = a^2*b^2 := by ring
      _ < (u+δ)*(u+δ) := mul_lt_mul h3 h4.le (lt_trans hL h2) hU.le
      _ = _ := by ring
  have ll := sq_lt_sq.mp hlo
  have hh := sq_lt_sq.mp hhi
  rw [abs_of_pos hL] at ll
  rw [abs_of_pos hU] at hh
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

omit [DecidableEq β] in
theorem sign_row_orthogonality_impossible (x : β → ℝ)
    (hn : Odd (Fintype.card β)) (u δ : ℝ) (hu : 0 < u) (_hδ : 0 < δ)
    (hsmall : (Fintype.card β:ℝ)*δ < u)
    (hnear : ∀ j, abs (abs (x j) - u)<δ) :
    ∑ j, x j ≠ 0 := by
  intro hz
  have hs : ∀ j, |(rowSign (x j):ℝ)*u-x j| ≤ δ := by
    intro j
    calc
      _ = abs ((rowSign (x j):ℝ)*u-(rowSign (x j):ℝ)* abs (x j)) := by rw [rowSign_value]
      _ = abs (u - abs (x j)) := by rw [← mul_sub,abs_mul,rowSign_abs,one_mul]
      _ ≤ δ := by rw [abs_sub_comm]; exact (hnear j).le
  have hsum : |∑ j, ((rowSign (x j):ℝ)*u-x j)| ≤
      (Fintype.card β:ℝ)*δ := by
    calc
      _ ≤ ∑ j, |(rowSign (x j):ℝ)*u-x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : β, δ := Finset.sum_le_sum (fun j _ => hs j)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hz,sub_zero,abs_mul,abs_of_pos hu] at hsum
  have hl := mul_le_mul_of_nonneg_right (odd_sign_sum_lower x hn) hu.le
  linarith

/-- Actual real orthogonal matrices cannot have all entrywise squared
norms this close to the flat matrix in odd dimension above one. -/
theorem real_near_flat_impossible (O : Matrix β β ℝ)
    (hO : O ∈ Matrix.orthogonalGroup β ℝ) (hn : Odd (Fintype.card β))
    (hcard : 1 < Fintype.card β) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : (Fintype.card β:ℝ)*δ < flat (β:=β))
    (hnear : NearFlat (RHLinalg.normSqMatrix O) δ) : False := by
  let u := flat (β:=β)
  have hD : 0 < (Fintype.card β:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card β)
  have hDone : 1 ≤ (Fintype.card β:ℝ) := by exact_mod_cast hcard.le
  have hu : 0 < u := by unfold u flat; positivity
  have hud : δ < u := lt_of_le_of_lt (by nlinarith) hsmall
  have hnon : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp hcard
  let _ := hnon
  obtain ⟨i,j,hij⟩ := exists_pair_ne β
  have hprod : ∀ k, abs (abs (O i k*O j k) - u)<δ := by
    intro k
    apply product_abs_near _ _ u δ hud hδ
    · simpa [NearFlat,u,RHLinalg.normSqMatrix,Real.norm_eq_abs,sq_abs] using hnear i k
    · simpa [NearFlat,u,RHLinalg.normSqMatrix,Real.norm_eq_abs,sq_abs] using hnear j k
  have hsum : ∑ k, O i k*O j k = 0 := by
    have hh := congrArg (fun M : Matrix β β ℝ => M i j)
      ((Matrix.mem_orthogonalGroup_iff β ℝ).mp hO)
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,hij] using hh
  exact sign_row_orthogonality_impossible (fun k => O i k*O j k) hn u δ hu hδ hsmall hprod hsum

/-- Actual two-basis return kernels, with entrywise squared norms from
protected RHLinalg rather than a surrogate probability matrix. -/
def RealReturn (K : Matrix β β ℝ) : Prop :=
  ∃ O ∈ Matrix.orthogonalGroup β ℝ,
    RHLinalg.normSqMatrix O * (RHLinalg.normSqMatrix O).transpose = K

def ComplexReturn (K : Matrix β β ℝ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup β ℂ,
    RHLinalg.normSqMatrix U * (RHLinalg.normSqMatrix U).transpose = K

theorem unitary_rows {𝕜 : Type*} [RCLike 𝕜] (U : Matrix β β 𝕜)
    (hU : U ∈ Matrix.unitaryGroup β 𝕜) : RowsOne (RHLinalg.normSqMatrix U) := by
  have hh := RHLinalg.normSqMatrix_mem_doublyStochastic_of_unitary hU
  rw [mem_doublyStochastic_iff_sum] at hh
  exact hh.2.1

theorem odd_return_no_real (K : Matrix β β ℝ) (hn : Odd (Fintype.card β))
    (hcard : 1 < Fintype.card β) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : (Fintype.card β:ℝ)*δ < flat (β:=β))
    (hd : ∀ i, K i i-flat (β:=β)<δ^2) :
    ¬ RealReturn K := by
  rintro ⟨O,hO,hK⟩
  have hD : (Fintype.card β:ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card β ≠ 0)
  have hr : RowsOne (RHLinalg.normSqMatrix O) := unitary_rows O hO
  have hnear := return_diag_near_flat _ _ hr hD hK δ hδ hd
  exact real_near_flat_impossible O hO hn hcard δ hδ hsmall hnear

theorem actual_orthostochastic_return_excluded (n : ℕ) (K Q : Matrix (Fin n) (Fin n) ℝ)
    (hn : Odd n) (hcard : 1 < n) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : (n:ℝ)*δ < 1/(n:ℝ))
    (hd : ∀ i, K i i-1/(n:ℝ)<δ^2)
    (hK : Q*Q.transpose=K) :
    ¬ D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive.IsOrthostochastic Q := by
  rintro ⟨O,hO,hQ⟩
  have ho : RealReturn K := ⟨O,hO,by rwa [← hQ]⟩
  exact (odd_return_no_real K (by simpa using hn) (by simpa using hcard) δ hδ
    (by simpa [flat] using hsmall) (by simpa [flat] using hd)) ho


theorem complex_return_psd_rows (K : Matrix β β ℝ) (h : ComplexReturn K) :
    K.PosSemidef ∧ RowsOne K := by
  obtain ⟨U,hU,hK⟩ := h
  let Q := RHLinalg.normSqMatrix U
  have hDS := RHLinalg.normSqMatrix_mem_doublyStochastic_of_unitary hU
  rw [mem_doublyStochastic_iff_sum] at hDS
  have hr : RowsOne Q := hDS.2.1
  have hc : RowsOne Q.transpose := hDS.2.2
  rw [← hK]
  refine ⟨?_,rows_mul Q Q.transpose hr hc⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose Q

/-- The analytic Fourier ball is an explicit premise: this theorem
uses it for the actual centered PSD root, not as a proof of the ball. -/
theorem root_complex_return
    (K S : Matrix β β ℝ) (hS : S.PosSemidef) (he : S*S=K-uMatrix β)
    (hr : RowsOne K) (hD : (Fintype.card β:ℝ) ≠ 0)
    (b : β → ℝ) (hb : ∀ i, (S*S) i i = (b i)^2)
    (δ : ℝ) (hsmall : ∀ i, |b i|<δ) (hδ : δ < flat (β:=β))
    (hball : ∀ Q : Matrix β β ℝ, Q ∈ doublyStochastic ℝ β → NearFlat Q δ →
      ∃ U ∈ Matrix.unitaryGroup β ℂ, Q=RHLinalg.normSqMatrix U) :
    ComplexReturn K := by
  have hSsym := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hsmall' : ∀ i, |b i|<1/(Fintype.card β:ℝ) :=
    fun i => lt_trans (hsmall i) hδ
  obtain ⟨hp,hps,hpr,hpc,hpos,hpq⟩ :=
    root_markov_psd S K hS he hr hD b hb hsmall'
  let P : Matrix β β ℝ := uMatrix β+S
  have hDS : P ∈ doublyStochastic ℝ β := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j => (hpos i j).le,hpr,hpc⟩
  have hn : NearFlat P δ := by
    intro i j
    have hh := root_entry_bound S hSsym b hb i j
    change |(uMatrix (K:=ℝ) β+S : Matrix β β ℝ) i j-flat (β:=β)|<δ
    simp only [Matrix.add_apply,uMatrix,flat,add_sub_cancel_left]
    exact lt_of_le_of_lt hh (hsmall i)
  obtain ⟨U,hU,hP⟩ := hball P hDS hn
  refine ⟨U,hU,?_⟩
  rw [← hP,hps.eq]
  exact hpq

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- Actual protected balanced Markov Gram consumer: all real
orthostochastic return representatives are excluded by the literal
lifted diagonal, regardless of the unobserved entries. -/
theorem balanced_no_real (c : α → ℝ) (ell : ℝ) (X : Matrix ι ι ℝ)
    (hdiag : ∀ i, X i i=1) (hn : Odd (Fintype.card (ι×α)))
    (hcard : 1 < Fintype.card (ι×α)) (δ : ℝ) (hδ : 0<δ)
    (hsmall : (Fintype.card (ι×α):ℝ)*δ<flat (β:=ι × α))
    (hb : ∀ a, |ell*c a|<δ) :
    ¬ RealReturn (balancedGram c ell X) := by
  apply odd_return_no_real _ hn hcard δ hδ hsmall
  intro v
  have h : (ell*c v.2)^2 < δ^2 := by
    apply sq_lt_sq.mpr
    simpa [abs_of_pos hδ] using hb v.2
  simp only [balancedGram, uMatrix, hdiag, mul_one, flat, add_sub_cancel_left]
  simpa [mul_pow,pow_two,mul_assoc,mul_left_comm,mul_comm] using h



theorem prime_return_no_real (p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (K : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : (p:ℝ)*δ < 1/(p:ℝ))
    (hd : ∀ i, K i i-1/(p:ℝ)<δ^2) :
    ¬ RealReturn K := by
  apply odd_return_no_real K (by simpa using hp.odd_of_ne_two hne)
    (by simpa using hp.one_lt) δ hδ
  · simpa [flat] using hsmall
  · simpa [flat] using hd

theorem relabeled_return_no_real (K : Matrix β β ℝ) (e : β ≃ β)
    (hn : Odd (Fintype.card β)) (hcard : 1 < Fintype.card β) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : (Fintype.card β:ℝ)*δ < flat (β:=β))
    (hd : ∀ i, K i i-flat (β:=β)<δ^2) :
    ¬ RealReturn (K.submatrix e e) := by
  apply odd_return_no_real _ hn hcard δ hδ hsmall
  intro i
  exact hd (e i)

section CyclicDerivative
variable {A : Type*} [AddCommGroup A]

/-- Exact finite sum along a complete cyclic group. -/
theorem sum_zmod_nat (n : ℕ) (f : ZMod (n+1) → A) :
    ∑ j, f j = ∑ t ∈ Finset.range (n+1), f (t : ZMod (n+1)) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv (n+1)).toEquiv f, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  rw [dite_eq_left (Finset.mem_range.mp ht)]
  congr 1
  exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (n+1)) ⟨t,Finset.mem_range.mp ht⟩)).symm

def cyclePrefix (n : ℕ) (f : ZMod (n+1) → A) (j : ZMod (n+1)) : A :=
  ∑ t ∈ Finset.range j.val, f ((t+1:ℕ) : ZMod (n+1))

theorem cycle_unit_difference (n : ℕ) (f : ZMod (n+1) → A) (hf : ∑ j, f j=0) :
    ∀ j, cyclePrefix n f j-cyclePrefix n f (j-1)=f j := by
  intro j
  by_cases hz : j=0
  · subst j
    simp only [cyclePrefix, ZMod.val_zero, Finset.sum_range_zero,zero_sub,ZMod.val_neg_one]
    have hh := hf
    rw [sum_zmod_nat, Finset.sum_range_succ'] at hh
    simpa [neg_eq_iff_add_eq_zero,add_comm] using hh
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero j).mp h))
    have hj : j-1 = ((j.val-1:ℕ) : ZMod (n+1)) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,Nat.cast_one]
    have hv : (j-1).val=j.val-1 := by
      rw [hj,ZMod.val_natCast_of_lt (by have hh := ZMod.val_lt j; omega)]
    simp only [cyclePrefix,hv]
    have hh := Finset.sum_range_succ
      (fun t : ℕ => f ((t+1:ℕ) : ZMod (n+1))) (j.val-1)
    rw [Nat.sub_add_cancel (by omega : 1≤j.val),ZMod.natCast_zmod_val] at hh
    rw [hh,add_sub_cancel_left]

/-- The nonzero shift in a prime cyclic group is a single cycle. This is
the algebraic zero-sum difference-surjectivity used in the Fourier
derivative right inverse; no analytic inverse-function claim here. -/
theorem prime_cyclic_difference (p : ℕ) [Fact p.Prime] (d : ZMod p)
    (hd : d≠0) (f : ZMod p → A) (hf : ∑ j, f j=0) :
    ∃ h : ZMod p → A, ∀ j, h j-h (j-d)=f j := by
  let g : ZMod p → A := fun j => f (j*d)
  have hg : ∑ j, g j=0 := by
    exact (Equiv.sum_comp (Equiv.mulRight₀ d hd) f).trans hf
  have hh : ∃ h : ZMod p → A, ∀ j, h j-h (j-1)=g j := by
    have hp : p≠0 := (Fact.out : p.Prime).ne_zero
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp
    subst p
    exact ⟨cyclePrefix n g, cycle_unit_difference n g hg⟩
  obtain ⟨h,hh⟩ := hh
  refine ⟨fun j => h (j*d⁻¹), ?_⟩
  intro j
  have he : (j-d)*d⁻¹=j*d⁻¹-1 := by
    rw [sub_mul,mul_inv_cancel₀ hd]
  change h (j*d⁻¹)-h ((j-d)*d⁻¹)=f j
  rw [he,hh]
  simp [g,mul_assoc,inv_mul_cancel₀ hd]

end CyclicDerivative



/-- The conjugate opposite Fourier frequency can be paired consistently
with the solved nonzero prime cycle, giving the anti-Hermitian pairing
used in the linearized unitary perturbation. -/
theorem prime_frequency_pair (p : ℕ) [Fact p.Prime] (d : ZMod p)
    (hd : d≠0) (g : ZMod p → ℂ) (hg : ∑ j, g j=0) :
    ∃ h k : ZMod p → ℂ,
      (∀ j, h j-h (j-d)=g j) ∧
      (∀ j, k j-k (j+d)=star (g j)) ∧
      ∀ j, k j= -star (h (j-d)) := by
  obtain ⟨h,hh⟩ := prime_cyclic_difference p d hd g hg
  let k := fun j => -star (h (j-d))
  refine ⟨h,k,hh,?_,fun j => rfl⟩
  intro j
  change -star (h (j-d)) - -star (h (j+d-d)) = star (g j)
  rw [add_sub_cancel_right,← hh j,star_sub]
  ring

/-- Complete actual balanced quantum return fiber, conditional only on
the analytic unistochastic ball and existence of the supplied PSD root. -/
theorem balanced_complex_completion_iff
    (c : α → ℝ) (ell : ℝ) (K : Matrix (ι × α) (ι × α) ℝ)
    (M : Matrix ι ι ℝ) (E : α → α → Prop) (mask : ι → ι → Prop)
    (port₁ port₂ : ι → ι → α)
    (he : ell ≠ 0) (hc : ∀ a, c a ≠ 0) (hb : ∑ a, c a = 0)
    (hD : (Fintype.card (ι × α):ℝ) ≠ 0) (a₀ : α)
    (hconn : ∀ a, Relation.ReflTransGen E a a₀)
    (δ : ℝ) (hsmall : ∀ a, |ell*c a|<δ) (hδ : δ<flat (β:=ι×α))
    (hroot : ∃ S : Matrix (ι×α) (ι×α) ℝ, S.PosSemidef ∧ S*S=K-uMatrix _)
    (hball : ∀ Q : Matrix (ι×α) (ι×α) ℝ, Q ∈ doublyStochastic ℝ (ι×α) → NearFlat Q δ →
      ∃ U ∈ Matrix.unitaryGroup (ι×α) ℂ, Q=RHLinalg.normSqMatrix U) :
    (ComplexReturn K ∧ BalancedAgrees c ell K M E mask port₁ port₂) ↔
    ∃ X : Matrix ι ι ℝ, X.PosSemidef ∧ (∀ i, X i i=1) ∧
      (∀ i j, mask i j → X i j=M i j) ∧ K=balancedGram c ell X := by
  have hf := balanced_completion_iff c ell K M E mask port₁ port₂ he hc hb hD a₀ hconn
  constructor
  · rintro ⟨hQ,hA⟩
    obtain ⟨hp,hr⟩ := complex_return_psd_rows K hQ
    exact hf.mp ⟨hp,hr,hA⟩
  · intro hX
    obtain ⟨hp,hr,hA⟩ := hf.mpr hX
    obtain ⟨S,hS,hSq⟩ := hroot
    let b := fun v : ι×α => ell*c v.2
    have hdiagS : ∀ v, (S*S) v v=(b v)^2 := by
      intro v
      rw [hSq, Matrix.sub_apply,hA.1 v]
      dsimp [b]
      ring
    exact ⟨root_complex_return K S hS hSq hr hD b hdiagS δ (fun v => hsmall v.2) hδ hball,hA⟩


#print axioms row_centered_sq
#print axioms return_diag_near_flat
#print axioms rowSign_value
#print axioms rowSign_abs
#print axioms odd_sign_sum_nonzero
#print axioms odd_sign_sum_lower
#print axioms product_abs_near
#print axioms sign_row_orthogonality_impossible
#print axioms real_near_flat_impossible
#print axioms unitary_rows
#print axioms odd_return_no_real
#print axioms actual_orthostochastic_return_excluded
#print axioms complex_return_psd_rows
#print axioms root_complex_return
#print axioms balanced_no_real
#print axioms prime_return_no_real
#print axioms relabeled_return_no_real
#print axioms sum_zmod_nat
#print axioms cycle_unit_difference
#print axioms prime_cyclic_difference
#print axioms prime_frequency_pair
#print axioms balanced_complex_completion_iff

end D5.S3.Quantum.Matrix.Orthostochastic.PrimeQuantumReturnGram
