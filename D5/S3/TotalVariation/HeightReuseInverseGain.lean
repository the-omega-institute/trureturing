/- GID: D5/S3/TotalVariation/HeightReuseInverseGain
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeightReuseInverseGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact inverse gain on zero-sum perturbations is witnessed by a single column contrast. -/
import D5.S3.TotalVariation.Pinsker
import Mathlib.Tactic

noncomputable section
open Finset D5.S3.TotalVariation.Pinsker
namespace D5.S3.TotalVariation.HeightReuseInverseGain

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Signed coordinates inferred from a finite observation table. -/
def decode (L : J → I → ℝ) (e : I → ℝ) (j : J) : ℝ := ∑ i, L j i * e i

/-- Total variation of a signed error relative to the zero measure. -/
def errorSize (e : I → ℝ) : ℝ := totalVariation e 0

private theorem mixture_bound (L : J → I → ℝ) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hprob : ∑ i, p i = 1) (hprob' : ∑ i, q i = 1) {C : ℝ}
    (hcols : ∀ a b, totalVariation (fun j => L j a) (fun j => L j b) ≤ C) :
    totalVariation (decode L p) (decode L q) ≤ C := by
  let v (j : J) (a b : I) := p a * q b * (L j a-L j b)
  have av (j : J) : decode L p j - decode L q j = ∑ a, ∑ b, v j a b := by
    unfold decode
    simp only [v, mul_sub, sum_sub_distrib]
    congr 1
    · apply sum_congr rfl
      intro a _
      calc L j a*p a = p a*L j a*(∑ b,q b) := by rw [hprob']; ring
           _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    · rw [sum_comm]
      apply sum_congr rfl
      intro b _
      calc L j b*q b = q b*L j b*(∑ a,p a) := by rw [hprob]; ring
           _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro a _; ring
  have row (j : J) : |∑ a, ∑ b, v j a b| ≤ ∑ a, ∑ b, p a*q b*|L j a-L j b| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b _
    simp [v,abs_mul,abs_of_nonneg (hp a),abs_of_nonneg (hq b)]
  unfold totalVariation
  simp_rw [av]
  calc (1/2:ℝ)*(∑ j, |∑ a, ∑ b, v j a b|) ≤
        (1/2:ℝ)*∑ j, ∑ a, ∑ b, p a*q b*|L j a-L j b| :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => row j) (by norm_num)
       _ = ∑ a, ∑ b, p a*q b*totalVariation (fun j => L j a) (fun j => L j b) := by
          rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
          simp only [totalVariation,mul_sum]
          apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
          apply sum_congr rfl; intro j _; ring
       _ ≤ ∑ a, ∑ b, p a*q b*C := by
          exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hcols a b) (mul_nonneg (hp a) (hq b))
       _ = C := by
          simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hprob, hprob',one_mul]

/-- Testing every signed mass-zero error is equivalent to testing all two-outcome contrasts. -/
theorem signed_gain_iff_columns (L : J → I → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ e : I → ℝ, (∑ i, e i) = 0 →
      totalVariation (decode L e) 0 ≤ C * errorSize e) ↔
      ∀ a b : I, totalVariation (fun j => L j a) (fun j => L j b) ≤ C := by
  classical
  constructor
  · intro h a b
    by_cases hab : a=b
    · subst b; simpa [totalVariation] using hC
    let e (i : I) : ℝ := (if i=a then 1 else 0) - (if i=b then 1 else 0)
    have esum : ∑ i, e i=0 := by simp [e,sum_sub_distrib]
    have out (j : J) : decode L e j=L j a-L j b := by simp [decode,e,mul_sub,sum_sub_distrib]
    have atom (i : I) : |e i| = (if i=a then 1 else 0)+(if i=b then 1 else 0) := by
      by_cases ha : i=a <;> by_cases hb : i=b <;> simp_all [e]
    have en : totalVariation e 0 = 1 := by
      norm_num [totalVariation,atom,sum_add_distrib]
    have z := h e esum
    change totalVariation (decode L e) 0 ≤ C*totalVariation e 0 at z
    rw [en,mul_one] at z
    simpa [totalVariation,out] using z
  · intro cols e he
    let m := totalVariation e 0
    let u (i : I) := max (e i) 0
    let v (i : I) := max (-e i) 0
    have uv (i : I) : u i-v i=e i := by dsimp [u,v]; grind
    have av (i : I) : u i+v i=|e i| := by dsimp [u,v]; grind
    have mass : (∑ i,u i)=m ∧ (∑ i,v i)=m := by
      have diff : (∑ i,u i)-(∑ i,v i)=0 := by rw [←sum_sub_distrib]; simpa only [uv] using he
      have add : (∑ i,u i)+(∑ i,v i)=∑ i, |e i| := by rw [←sum_add_distrib]; simp only [av]
      dsimp [m,totalVariation]; simp only [sub_zero]; constructor <;> linarith
    have non : 0 ≤ m := by rw [←mass.1]; exact sum_nonneg fun i _ => le_max_right _ _
    by_cases hm : m=0
    · have hu := (sum_eq_zero_iff_of_nonneg fun i (_ : i∈univ) => (le_max_right (e i) 0)).mp (mass.1.trans hm)
      have hv := (sum_eq_zero_iff_of_nonneg fun i (_ : i∈univ) => (le_max_right (-e i) 0)).mp (mass.2.trans hm)
      have ez : e=0 := funext fun i => by
        change e i=0
        calc e i=u i-v i := (uv i).symm
             _ = 0 := by rw [show u i = 0 from hu i (mem_univ i),show v i = 0 from hv i (mem_univ i),sub_zero]
      simp [ez,decode,errorSize,totalVariation]
    · let p i := u i/m
      let q i := v i/m
      have bound := mixture_bound L p q (fun i => div_nonneg (le_max_right _ _) non)
        (fun i => div_nonneg (le_max_right _ _) non)
        (by simp [p,←sum_div,mass.1,hm]) (by simp [q,←sum_div,mass.2,hm]) cols
      have scale (j : J) : decode L e j=m*(decode L p j-decode L q j) := by
        simp only [decode,←sum_sub_distrib,mul_sum]
        apply sum_congr rfl; intro i _
        dsimp [p,q]; field_simp [hm]; linear_combination L j i * (uv i).symm
      change totalVariation (decode L e) 0 ≤ C*m
      calc totalVariation (decode L e) 0 = m*totalVariation (decode L p) (decode L q) := by
            simp only [totalVariation,Pi.zero_apply,sub_zero,scale,abs_mul,abs_of_nonneg non,←mul_sum]; ring
           _ ≤ C*m := by simpa [mul_comm] using mul_le_mul_of_nonneg_left bound non

/-- One-bit inverse: observation false means disagreement and true means agreement.
Rows false and true correspond to a refreshed and a reused height, respectively. -/
def inverseBit (r o : Bool) : ℝ :=
  if o then (if r then 2 else -1) else (if r then -2 else 3)

/-- The phase-torus inverse table for independent coordinates. -/
def tensorInverse {n : ℕ} (r o : Fin n → Bool) : ℝ := ∏ k, inverseBit (r k) (o k)

private theorem inverse_norm {n : ℕ} (o : Fin n → Bool) :
    ∑ r : Fin n → Bool, |tensorInverse r o| = ∏ k, (if o k then (3:ℝ) else 5) := by
  simp only [tensorInverse,Finset.abs_prod]
  rw [←Fintype.prod_sum (fun k (r : Bool) => |inverseBit r (o k)|)]
  congr 1; funext k
  cases h : o k <;> norm_num [Fintype.sum_bool,inverseBit,h]

private theorem norm_all {n : ℕ} (o : Fin n → Bool) :
    ∑ r : Fin n → Bool, |tensorInverse r o| ≤ 5^n := by
  rw [inverse_norm]
  calc _ ≤ ∏ _i : Fin n, (5:ℝ) := by
          gcongr with i hi; split <;> norm_num
       _ = 5^n := by simp

private theorem norm_with_agreement {n : ℕ} (o : Fin (n+1) → Bool)
    (k : Fin (n+1)) (hk : o k=true) :
    ∑ r : Fin (n+1) → Bool, |tensorInverse r o| ≤ 3*5^n := by
  rw [inverse_norm,←Finset.mul_prod_erase _ _ (mem_univ k),hk]
  simp only [ite_true]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (∏ i ∈ univ.erase k, if o i then (3:ℝ) else 5) ≤ ∏ _i ∈ univ.erase k, (5:ℝ) := by
          gcongr with i hi; split <;> norm_num
       _ = 5^n := by simp

private theorem col_bound (n : ℕ) (a b : Fin (n+1) → Bool) :
    totalVariation (fun r => tensorInverse r a) (fun r => tensorInverse r b) ≤ 4*5^n := by
  by_cases h : a=b
  · simp [h,totalVariation]
  have tri : (∑ r, |tensorInverse r a-tensorInverse r b|) ≤
      (∑ r, |tensorInverse r a|)+(∑ r, |tensorInverse r b|) := by
    rw [←sum_add_distrib]; exact sum_le_sum fun r _ => by simpa using abs_sub_le (tensorInverse r a) 0 (tensorInverse r b)
  have marked : (∃ k, a k=true) ∨ (∃ k, b k=true) := by
    by_contra! none
    apply h
    funext i
    have ha := none.1 i; have hb := none.2 i
    cases h₁ : a i <;> cases h₂ : b i <;> simp_all
  unfold totalVariation
  rcases marked with ⟨k,hk⟩ | ⟨k,hk⟩
  · have l := norm_with_agreement a k hk
    have r := norm_all b
    rw [pow_succ] at r
    linarith
  · have l := norm_all a
    have r := norm_with_agreement b k hk
    rw [pow_succ] at l
    linarith

/-- For n+1 height decisions the exact gain is four times the nth power of five.
Changing only one of the all-disagreement bits witnesses equality. -/
theorem height_reuse_tensor_gain (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∀ e : (Fin (n+1) → Bool) → ℝ, (∑ i, e i) = 0 →
      totalVariation (decode tensorInverse e) 0 ≤ C * errorSize e) ↔ 4*5^n ≤ C := by
  rw [signed_gain_iff_columns _ hC]
  constructor
  · intro h
    let a : Fin (n+1) → Bool := fun _ => false
    let b : Fin (n+1) → Bool := fun i => decide (i=0)
    have fact (r : Fin (n+1) → Bool) :
        |tensorInverse r a-tensorInverse r b| =
          4 * ∏ i : Fin n, |inverseBit (r i.succ) false| := by
      unfold tensorInverse
      simp only [Fin.prod_univ_succ,a,b,decide_true,Fin.succ_ne_zero,decide_false]
      rw [←sub_mul,abs_mul,Finset.abs_prod]
      cases hbit : r 0 <;> norm_num [inverseBit]
    have z := h a b
    unfold totalVariation at z
    simp_rw [fact] at z
    rw [←mul_sum] at z
    have val : (∑ r : Fin (n+1) → Bool, ∏ k : Fin n, |inverseBit (r k.succ) false|) =
        2*(5:ℝ)^n := by
      let g (i : Fin (n+1)) (r : Bool) : ℝ := if i=0 then 1 else |inverseBit r false|
      have term (r : Fin (n+1) → Bool) : (∏ k : Fin n, |inverseBit (r k.succ) false|) =
          ∏ i, g i (r i) := by simp [Fin.prod_univ_succ,g]
      simp_rw [term]
      rw [←Fintype.prod_sum g,Fin.prod_univ_succ]
      norm_num [g,Fintype.sum_bool,inverseBit]
    linarith
  · exact fun hc a b => (col_bound n a b).trans hc

end D5.S3.TotalVariation.HeightReuseInverseGain
