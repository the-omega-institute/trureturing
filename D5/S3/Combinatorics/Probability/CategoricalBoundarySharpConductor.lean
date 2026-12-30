/- GID: D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor
   mirror-E: none(waiver:exact-boundary-period-family)
   anchors: []
   utility: none
   digest: Exact joint determinant-period sharp family for closed intrinsic boundary boxes. -/
import D5.S3.Combinatorics.Probability.CategoricalSharpConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalSharpConductor
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor

/-- Reduced consecutive coefficients of the boundary scale family. -/
def boundaryB (Δ t : ℕ) : ℕ := Δ/t
def boundaryA (Δ t : ℕ) : ℕ := max 1 (boundaryB Δ t-1)

theorem boundary_coeff_bounds (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) :
    1≤boundaryB Δ t ∧ 1≤boundaryA Δ t ∧ boundaryA Δ t≤boundaryB Δ t ∧
      t*boundaryA Δ t≤Δ ∧ t*boundaryB Δ t≤Δ := by
  have hb : 1≤boundaryB Δ t := by
    unfold boundaryB
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hΔ)
  have hab : boundaryA Δ t≤boundaryB Δ t := by unfold boundaryA; omega
  have htB : t*boundaryB Δ t≤Δ := by unfold boundaryB; exact Nat.mul_div_le _ _
  exact ⟨hb,le_max_left _ _,hab,(Nat.mul_le_mul_left t hab).trans htB,htB⟩

/-- The actual five-column matrix from “Sharp boundary scale conductor for
intrinsic integer boxes, including literal categorical cactus carriers”,
DAG_BOUNDARY_SCALE_SHARP.md blob b890791a5d4d00434bfd409146262ebb3edcf174,
commit 23771bd61a1501a07417b6b58fd2fbfa4206306d. The height
row exposes the boundary face on the first two columns; the height-one
columns secure surjectivity and attain the full determinant even if the
period does not divide the determinant bound. -/
def boundaryMatrix (Δ t : ℕ) : Matrix (Fin 2) (Fin 5) ℤ :=
  Matrix.of ![![(t:ℤ)*boundaryA Δ t,(t:ℤ)*boundaryB Δ t,0,1,Δ], ![0,0,1,1,1]]

def boundaryTarget : Fin 2→ℤ := ![1,0]

theorem boundary_matrix_surjective (Δ t : ℕ) :
    Function.Surjective (boundaryMatrix Δ t).mulVec := by
  intro y
  refine ⟨![0,0,y 1-y 0,y 0,0],?_⟩
  funext i
  fin_cases i <;> simp [boundaryMatrix,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem boundary_matrix_full_minor_cap (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ)
    (f : Fin 2→Fin 5) :
    (Matrix.of (fun i j=>boundaryMatrix Δ t i (f j)) :
      Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤Δ := by
  obtain ⟨hb,ha,hab,hA,hB⟩ := boundary_coeff_bounds Δ t ht hΔ
  have hA' : (t:ℤ)*(boundaryA Δ t:ℤ)≤Δ := by exact_mod_cast hA
  have hB' : (t:ℤ)*(boundaryB Δ t:ℤ)≤Δ := by exact_mod_cast hB
  have hA0 : 0≤(t:ℤ)*(boundaryA Δ t:ℤ) := by positivity
  have hB0 : 0≤(t:ℤ)*(boundaryB Δ t:ℤ) := by positivity
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  generalize h₀ : f 0=i
  generalize h₁ : f 1=j
  fin_cases i <;> fin_cases j <;> simp [boundaryMatrix] <;> omega

theorem boundary_matrix_full_minor_attained (Δ t : ℕ) :
    ∃ f : Fin 2→Fin 5,
      (Matrix.of (fun i j=>boundaryMatrix Δ t i (f j)) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs=Δ := by
  refine ⟨![2,4],?_⟩
  rw [Matrix.det_fin_two]
  simp [boundaryMatrix]

/-- A literal strict real witness on the free face, with the three height
coordinates fixed at zero; the caps are all one. -/
theorem boundary_positive_relative_witness (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) :
    ∃ x : Fin 5→ℝ,
      (boundaryMatrix Δ t).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(boundaryTarget i:ℝ)) ∧
      0<x 0 ∧ x 0<1 ∧ 0<x 1 ∧ x 1<1 ∧ x 2=0 ∧ x 3=0 ∧ x 4=0 := by
  obtain ⟨hb,ha,hab,hA,hB⟩ := boundary_coeff_bounds Δ t ht hΔ
  let a : ℝ := boundaryA Δ t
  let b : ℝ := boundaryB Δ t
  let w : ℝ := (t:ℝ)*(a+b)
  have hta : (1:ℝ)≤t := by exact_mod_cast ht
  have haa : 1≤a := by dsimp [a]; exact_mod_cast ha
  have hba : 1≤b := by dsimp [b]; exact_mod_cast hb
  have hw : 1<w := by dsimp [w]; nlinarith
  refine ⟨![1/w,1/w,0,0,0],?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · funext i
    fin_cases i
    · simp [boundaryMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ,w,a,b]
      field_simp
    · simp [boundaryMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ]
  · exact div_pos zero_lt_one (by linarith)
  · exact (div_lt_one (by linarith)).mpr hw
  · exact div_pos zero_lt_one (by linarith)
  · exact (div_lt_one (by linarith)).mpr hw

/-- Height row and nonnegativity force the last three coordinates to zero
at every feasible scale. The exact closed-box problem is the bounded
consecutive-coin equation on the first two columns. -/
theorem boundary_scaled_box_iff (Δ t : ℕ) (m : ℤ) (hm : 0≤m) :
    (∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ boundaryMatrix Δ t *ᵥ z=m • boundaryTarget) ↔
    ∃ u v : ℤ,0≤u ∧ u≤m ∧ 0≤v ∧ v≤m ∧
      (t:ℤ)*((boundaryA Δ t:ℤ)*u+(boundaryB Δ t:ℤ)*v)=m := by
  constructor
  · rintro ⟨z,hz,h⟩
    have H := congrFun h (1:Fin 2)
    simp [boundaryMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ] at H
    have hz2 : z 2=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    have hz3 : z 3=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    have hz4 : z 4=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    refine ⟨z 0,z 1,(hz 0).1,(hz 0).2,(hz 1).1,(hz 1).2,?_⟩
    have H₀ := congrFun h (0:Fin 2)
    simp [boundaryMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ,hz2,hz3,hz4] at H₀
    nlinarith
  · rintro ⟨u,v,hu,hu',hv,hv',H⟩
    refine ⟨![u,v,0,0,0],?_,?_⟩
    · intro i; fin_cases i <;> simp [hu,hu',hv,hv',hm]
    · funext i
      fin_cases i <;> simp [boundaryMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ]
      nlinarith

/-- Exact period and unbounded coin equation at positive scales. The caps
are automatic for nonnegative coin representations because both normalized
coefficients are positive and t is positive. -/
theorem boundary_scale_period_coin_iff (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) (m : ℤ) (hm : 0≤m) :
    (∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ boundaryMatrix Δ t *ᵥ z=m • boundaryTarget) ↔
    ∃ q u v : ℤ,0≤q ∧ 0≤u ∧ 0≤v ∧ m=(t:ℤ)*q ∧
      (boundaryA Δ t:ℤ)*u+(boundaryB Δ t:ℤ)*v=q := by
  obtain ⟨hb,ha,hab,_,_⟩ := boundary_coeff_bounds Δ t ht hΔ
  have ht' : (1:ℤ)≤t := by exact_mod_cast ht
  have ha' : (1:ℤ)≤boundaryA Δ t := by exact_mod_cast ha
  have hb' : (1:ℤ)≤boundaryB Δ t := by exact_mod_cast hb
  rw [boundary_scaled_box_iff Δ t m hm]
  constructor
  · rintro ⟨u,v,hu,hu',hv,hv',H⟩
    exact ⟨_,u,v,by positivity,hu,hv,H.symm,rfl⟩
  · rintro ⟨q,u,v,hq,hu,hv,he,hq'⟩
    have hum : u≤q := by nlinarith
    have hvm : v≤q := by nlinarith
    have hqm : q≤m := by nlinarith
    exact ⟨u,v,hu,hum.trans hqm,hv,hvm.trans hqm,by rw [hq',← he]⟩

theorem boundary_period_necessary (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) (m : ℤ) (hm : 0≤m)
    (h : ∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ boundaryMatrix Δ t *ᵥ z=m • boundaryTarget) :
    (t:ℤ)∣m := by
  obtain ⟨q,u,v,hq,hu,hv,he,hq'⟩ := (boundary_scale_period_coin_iff Δ t ht hΔ m hm).mp h
  exact ⟨q,he⟩

/-- All scales on the allowed progression above the sharp normalized
conductor, with no assumption that t divides Δ. -/
theorem boundary_sharp_tail (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) (q : ℤ)
    (hq : positiveConductor (boundaryB Δ t)≤q) :
    ∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤(t:ℤ)*q) ∧ boundaryMatrix Δ t *ᵥ z=((t:ℤ)*q) • boundaryTarget := by
  obtain ⟨hb,ha,hab,_,_⟩ := boundary_coeff_bounds Δ t ht hΔ
  have hq₀ : 0≤q := (show (0:ℤ)≤positiveConductor (boundaryB Δ t) by unfold positiveConductor; omega).trans hq
  have hm : 0≤(t:ℤ)*q := by positivity
  apply (boundary_scale_period_coin_iff Δ t ht hΔ _ hm).mpr
  by_cases hsmall : boundaryB Δ t≤2
  · have ha1 : boundaryA Δ t=1 := by unfold boundaryA; omega
    exact ⟨q,q,0,hq₀,hq₀,by omega,rfl,by simp [ha1]⟩
  · let a := boundaryB Δ t-1
    have ha2 : 2≤a := by dsimp [a]; omega
    have haE : boundaryA Δ t=a := by unfold boundaryA; dsimp [a]; omega
    have hbE : boundaryB Δ t=a+1 := by dsimp [a]; omega
    have hq' : (a:ℤ)*((a:ℤ)-1)≤q := by
      unfold positiveConductor at hq
      rw [hbE] at hq
      have H := le_trans (le_max_right (1:ℤ) ((((a+1:ℕ):ℤ)-1)*(((a+1:ℕ):ℤ)-2))) hq
      push_cast at H
      nlinarith
    obtain ⟨z,hz,he⟩ := sharpRow_conductor a 0 ha2 q hq'
    have H := congrFun he (0:Fin 1)
    simp [sharpRow,mulVec,dotProduct,Fintype.sum_option] at H
    refine ⟨q,z (some 0),z none,hq₀,(hz (some 0)).1,(hz none).1,rfl,?_⟩
    rw [haE,hbE]
    push_cast
    nlinarith

/-- The immediately preceding normalized positive scale is unavailable when
the normalized determinant is at least three. -/
theorem boundary_sharp_last_gap (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ)
    (hb3 : 3≤boundaryB Δ t) :
    ¬ ∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤(t:ℤ)*(positiveConductor (boundaryB Δ t)-1)) ∧
      boundaryMatrix Δ t *ᵥ z=((t:ℤ)*(positiveConductor (boundaryB Δ t)-1)) • boundaryTarget := by
  intro h
  have hm : 0≤(t:ℤ)*(positiveConductor (boundaryB Δ t)-1) := by
    apply mul_nonneg (by positivity)
    unfold positiveConductor; omega
  obtain ⟨q,u,v,hq,hu,hv,he,hq'⟩ := (boundary_scale_period_coin_iff Δ t ht hΔ _ hm).mp h
  have ht0 : 0<(t:ℤ) := by exact_mod_cast (show 0<t by omega)
  have hqE : q=positiveConductor (boundaryB Δ t)-1 := by nlinarith
  let a := boundaryB Δ t-1
  have ha2 : 2≤a := by dsimp [a]; omega
  have haE : boundaryA Δ t=a := by unfold boundaryA; dsimp [a]; omega
  have hbE : boundaryB Δ t=a+1 := by dsimp [a]; omega
  have hA : (2:ℤ)≤a := by exact_mod_cast ha2
  have hC : positiveConductor (boundaryB Δ t)=(a:ℤ)*((a:ℤ)-1) := by
    rw [hbE]
    unfold positiveConductor
    push_cast
    rw [max_eq_right]
    · ring
    · nlinarith
  rw [haE,hbE,hqE,hC] at hq'
  push_cast at hq'
  exact consecutive_last_gap (a:ℤ) u v hA hu hv hq'

#print axioms boundary_coeff_bounds
#print axioms boundary_matrix_surjective
#print axioms boundary_matrix_full_minor_cap
#print axioms boundary_matrix_full_minor_attained
#print axioms boundary_positive_relative_witness
#print axioms boundary_scaled_box_iff
#print axioms boundary_scale_period_coin_iff
#print axioms boundary_period_necessary
#print axioms boundary_sharp_tail
#print axioms boundary_sharp_last_gap
end D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
