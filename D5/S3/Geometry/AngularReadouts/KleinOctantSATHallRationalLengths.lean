/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallRationalLengths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallRationalLengths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six shared length variables with rational-function entries admit one simultaneous polynomial denominator. On its nonvanishing locus the Hall value and its real strict thresholds have division-free polynomial formulas with explicit degree and nonuniform circuit bounds. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSixLengths

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRationalLengths
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles KleinOctantSATHallThreshold
open KleinOctantSATMetricParameterVP
variable {n : ℕ}

noncomputable def denominator (q : Cell n → P) : P := ∏ c,q c
noncomputable def numerator (p q : Cell n → P) : P :=
  denominator q - ∑ r ∈ bank n n, ∏ c : Cell n,if c∈cells r then q c-p c else q c

theorem regular {K : Type*} [Field K] [Algebra ℚ K] (x : Fin 6 → K) (q : Cell n → P) :
    aeval x (denominator q)≠0 ↔ ∀ c,aeval x (q c)≠0 := by
  simp [denominator,prod_ne_zero_iff]

theorem clears {K : Type*} [Field K] [Algebra ℚ K] (x : Fin 6 → K) (p q : Cell n → P)
    (h : ∀ c,aeval x (q c)≠0) :
    aeval x (numerator p q) = aeval x (denominator q)*
      aeval (fun c => aeval x (p c)/aeval x (q c)) (polynomial (bank n n)) := by
  simp only [numerator,polynomial,map_sub,map_one,map_sum,map_prod,aeval_X,mul_sub,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  have extend : (∏ c ∈ cells r, (1-aeval x (p c)/aeval x (q c))) =
      ∏ c : Cell n, if c∈cells r then 1-aeval x (p c)/aeval x (q c) else 1 := by
    rw [←prod_filter]; simp
  rw [denominator,map_prod,extend,←prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  by_cases inside : c∈cells r <;> simp [inside]
  field_simp [h c]

noncomputable def test (p q : Cell n → P) (t : ℚ) : P :=
  denominator q*(numerator p q-C t*denominator q)

theorem threshold (x : Fin 6 → ℝ) (p q : Cell n → P) (t : ℚ) (h : ∀ c,aeval x (q c)≠0) :
    (t:ℝ) < aeval (fun c => aeval x (p c)/aeval x (q c)) (polynomial (bank n n)) ↔
      0 < aeval x (test p q t) := by
  simp only [test,map_mul,map_sub,aeval_C,clears x p q h]
  have pos := sq_pos_of_ne_zero ((regular x q).mpr h)
  change _ ↔ 0 < aeval x (denominator q)*(aeval x (denominator q)*_-(t:ℝ)*aeval x (denominator q))
  rw [show ∀ a y : ℝ,a*(a*y-(t:ℝ)*a)=a^2*(y-t) by intros; ring,mul_pos_iff_of_pos_left pos,sub_pos]

theorem degrees (p q : Cell n → P) (d : ℕ) (hp : ∀ c,(p c).totalDegree≤d) (hq : ∀ c,(q c).totalDegree≤d) (t : ℚ) :
    (denominator q).totalDegree≤n*n*d ∧ (numerator p q).totalDegree≤n*n*d ∧
      (test p q t).totalDegree≤2*(n*n*d) := by
  have prod (f : Cell n → P) (hd : ∀ c,(f c).totalDegree≤d) :
      (∏ c,f c).totalDegree≤n*n*d := by
    apply (totalDegree_finsetProd ..).trans
    simpa [Cell] using sum_le_sum (s:=univ) (fun c _ => hd c)
  have den : (denominator q).totalDegree≤n*n*d := prod q hq
  have num : (numerator p q).totalDegree≤n*n*d := by
    apply (totalDegree_sub ..).trans (max_le den _)
    apply (totalDegree_finsetSum ..).trans
    apply Finset.sup_le
    intro r _
    apply prod
    intro c
    split
    · exact (totalDegree_sub ..).trans (max_le (hq c) (hp c))
    · exact hq c
  refine ⟨den,num,(totalDegree_mul ..).trans ?_⟩
  have c : (C t*denominator q).totalDegree≤n*n*d := (totalDegree_mul ..).trans (by simpa using den)
  have z := (totalDegree_sub (numerator p q) (C t*denominator q)).trans (max_le num c)
  exact (Nat.add_le_add den z).trans_eq (by ring)

theorem circuit (p q : Cell n → P) (d : ℕ) (hp : ∀ c,(p c).totalDegree≤d) (hq : ∀ c,(q c).totalDegree≤d) (t : ℚ) :
    let D := 2*(n*n*d)
    Nc.CSize (test p q t) (SharedSlotBoxVP.gates 6 D) D := by
  let D := 2*(n*n*d)
  have deg := (degrees p q d hp hq t).2.2
  have size := (support_six (test p q t)).trans (Nat.pow_le_pow_left (Nat.add_le_add_right deg 1) 6)
  simpa only [Fintype.card_fin] using SharedSlotBoxVP.sparse_size (test p q t) D deg
    (size.trans (Nat.pow_le_pow_right (by omega) (by decide : 6≤36)))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRationalLengths
