/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleCountExpansion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleCountExpansion
   mirror-E: none(waiver:actual-literal-count-falling-expansion)
   anchors: []
   utility: none
   digest: Exact count-resolved monic physical schedule polynomial in the falling factorial basis. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalMarkCountShift
import D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalScheduleJet

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalScheduleCountExpansion
open Polynomial ActualDiamondDecoder
open PhysicalSchedulePolynomial PhysicalScheduleJet
open MarkObservationRank PhysicalMarkCountShift
noncomputable section

private def countWeight (m c b a : ℕ) : ℚ :=
  (m.factorial:ℚ)/((c.factorial:ℚ)*(b.factorial:ℚ)*(a.factorial:ℚ)) *
    (2401/256:ℚ)^c*(7/2:ℚ)^b

/-- Count-resolved falling polynomial, with the excess-five, excess-two
and excess-one counts satisfying exactly 5c+2b+a=m. -/
def fallingCountPoly (m : ℕ) : ℚ[X] :=
  ∑ c∈Finset.range (m+1), if 5*c≤m then
    ∑ b∈Finset.range (m-5*c+1), if 2*b≤m-5*c then
      let a := m-5*c-2*b
      C (countWeight m c b a)*descPochhammer ℚ (c+b+a)
    else 0
  else 0

private theorem normalized_weights (m s c b a z : ℕ)
    (hm : 5*c+2*b+a=m) (hs : c+b+a+z=s) :
    (8:ℚ)^c*16^b*8^a*14^z*(7/4)^m =
      14^s*(2401/256)^c*(7/2)^b := by
  calc
    _ = ((8:ℚ)*(7/4)^5)^c*(16*(7/4)^2)^b*(8*(7/4))^a*14^z := by
      rw [←hm]
      simp only [pow_add,pow_mul,mul_pow]
      ring
    _ = ((14:ℚ)*(2401/256))^c*(14*(7/2))^b*14^a*14^z := by norm_num
    _ = _ := by
      rw [←hs]
      simp only [pow_add,mul_pow]
      ring

private theorem normalized_class (m s c b a z : ℕ)
    (hm : 5*c+2*b+a=m) (hs : c+b+a+z=s) :
    ((7/4:ℚ)^m*(m.factorial:ℚ))*countMass s c b a z/14^s =
      countWeight m c b a*(descPochhammer ℚ (c+b+a)).eval (s:ℚ) := by
  rw [countMass_factorial s c b a z hs,descPochhammer_eval_eq_descFactorial]
  have hj : c+b+a≤s := by omega
  have hdf : (z.factorial:ℚ)*(s.descFactorial (c+b+a):ℚ)=(s.factorial:ℚ) := by
    have h := Nat.factorial_mul_descFactorial hj
    rw [show s-(c+b+a)=z by omega] at h
    exact_mod_cast h
  have hp := normalized_weights m s c b a z hm hs
  have hn : (z.factorial:ℚ)≠0 := by positivity
  have hdf' : (s.descFactorial (c+b+a):ℚ)=(s.factorial:ℚ)/(z.factorial:ℚ) := by
    apply (eq_div_iff hn).2
    simpa only [mul_comm] using hdf
  rw [hdf']
  unfold countWeight
  calc
    _ = ((m.factorial:ℚ)*(s.factorial:ℚ)/
          ((c.factorial:ℚ)*(b.factorial:ℚ)*(a.factorial:ℚ)*(z.factorial:ℚ))) *
        ((8:ℚ)^c*16^b*8^a*14^z*(7/4)^m)/14^s := by
          field_simp <;> ring
    _ = _ := by rw [hp]; field_simp <;> ring

private theorem actual_count_sum (s m : ℕ) (hm : m≤s) :
    (totalCoeff s m:ℚ)=
      ∑ c∈Finset.range (m+1), if 5*c≤m then
        ∑ b∈Finset.range (m-5*c+1), if 2*b≤m-5*c then
          let a := m-5*c-2*b
          countMass s c b a (s-(c+b+a))
        else 0
      else 0 := by
  unfold totalCoeff
  rw [physical_inventory_fixed_domain s m hm]
  push_cast
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h5 : 5*c≤m
  · simp only [h5,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h2 : 2*b≤m-5*c
    · simp only [h2,if_true]
      let a := m-5*c-2*b
      have hz : s-c-b-a=s-(c+b+a) := by omega
      change ((s.choose c:ℚ)*8^c)*
        (((s-c).choose b:ℚ)*16^b*(((s-c-b).choose a:ℚ)*8^a*14^(s-c-b-a)))
        = countMass s c b a (s-(c+b+a))
      rw [hz]
      unfold countMass multinomial3
      ring
    · simp [h2]
  · simp [h5]

private theorem falling_eval_nat (m s : ℕ) (hm : m≤s) :
    (monicSize m).eval (s:ℚ)=(fallingCountPoly m).eval (s:ℚ) := by
  unfold monicSize fallingCountPoly
  rw [eval_mul,eval_C,(actual_size_polynomial m).1 s,actual_count_sum s m hm]
  simp only [eval_finsetSum,eval_mul,eval_C,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h5 : 5*c≤m
  · simp only [h5,if_true,Finset.sum_div,Finset.mul_sum,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h2 : 2*b≤m-5*c
    · simp only [h2,if_true,eval_mul,eval_C]
      let a := m-5*c-2*b
      have hma : 5*c+2*b+a=m := by dsimp [a]; omega
      have hsa : c+b+a+(s-(c+b+a))=s := by dsimp [a]; omega
      change ((14/8:ℚ)^m*(m.factorial:ℚ))*
          (countMass s c b a (s-(c+b+a))/14^s) =
        countWeight m c b a*(descPochhammer ℚ (c+b+a)).eval (s:ℚ)
      rw [←mul_div_assoc]
      rw [show (14/8:ℚ)=7/4 by norm_num]
      exact normalized_class m s c b a (s-(c+b+a)) hma hsa
    · simp [h2]
  · simp [h5]

private theorem falling_degree_le (m : ℕ) :
    (fallingCountPoly m).natDegree≤m := by
  unfold fallingCountPoly
  apply natDegree_sum_le_of_forall_le
  intro c hc
  split
  · rename_i h5
    apply natDegree_sum_le_of_forall_le
    intro b hb
    split
    · rename_i h2
      dsimp only
      apply (natDegree_C_mul_le _ _).trans
      rw [descPochhammer_natDegree]
      omega
    · simp
  · simp

/-- Exact polynomial identity: the actual monic schedule normalizer
is the count-resolved falling factorial sum with physical weights
1,7/2,2401/256. The interpolation uses m+1 genuine integer site
counts; consequently it applies at every rational argument, including
negative and odd-half arguments, with no assumption that such sizes
are actual physical site counts. -/
theorem actual_monic_count_expansion (m : ℕ) :
    monicSize m=fallingCountPoly m := by
  apply eq_of_natDegree_lt_card_of_eval_eq (ι:=Fin (m+1))
    (f:=fun i=>((m+i.val:ℕ):ℚ)) _ _ (by
      intro i j hij
      apply Fin.ext
      change ((m+i.val:ℕ):ℚ)=((m+j.val:ℕ):ℚ) at hij
      have h : m+i.val=m+j.val := by exact_mod_cast hij
      omega)
  · intro i
    exact falling_eval_nat m (m+i.val) (by omega)
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le (monicSize_degree m).1.le (falling_degree_le m)) (by omega)

#print axioms actual_monic_count_expansion
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalScheduleCountExpansion
