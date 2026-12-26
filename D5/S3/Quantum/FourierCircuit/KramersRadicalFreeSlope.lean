/- GID: D5/S3/Quantum/FourierCircuit/KramersRadicalFreeSlope
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersRadicalFreeSlope
   mirror-E: none(waiver:radical-free-rowwise-diagonal-slope)
   anchors: []
   utility: none
   digest: Exact slope product offset, rank-one pivot reconstruction and constant-product profile obstruction. -/
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersRadicalFreeSlope

/-- The common offset of two different slope-product data entries
is uniquely determined by their exact squared radicands. -/
private theorem actual_slope_product_offset (h1 h2 k1 k2 t : ℝ)
    (hne : h1≠h2) (ha : (h1+t)^2=k1) (hb : (h2+t)^2=k2) :
    t=(k1-k2-h1^2+h2^2)/(2*(h1-h2)) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))).2
  linear_combination ha-hb

/-- Radical-free exact rank-one matrix criterion with a positive
pivot. The reconstructed real slope can always be chosen positive
at that pivot; all products and diagonal squares are literal. -/
private theorem actual_slope_matrix_pivot (G : Fin 3→Fin 3→ℝ) (p : Fin 3)
    (hp : 0<G p p) :
    (∀ i j,G i j*G p p=G i p*G j p) ↔
      ∃ k : Fin 3→ℝ,0<k p ∧ ∀ i j,G i j=k i*k j := by
  constructor
  · intro h
    let k : Fin 3→ℝ := fun i=>G i p/Real.sqrt (G p p)
    have hs : 0<Real.sqrt (G p p) := Real.sqrt_pos.mpr hp
    have hs2 : (Real.sqrt (G p p))^2=G p p := Real.sq_sqrt hp.le
    refine ⟨k,div_pos hp hs,?_⟩
    intro i j
    dsimp [k]
    rw [div_mul_div_comm,←pow_two,hs2]
    exact (eq_div_iff hp.ne').2 (h i j)
  · rintro ⟨k,_,hk⟩ i j
    rw [hk i j,hk p p,hk i p,hk j p]
    ring

/-- With a nonzero slope pivot the literal radical-free matrix
annihilation equations are equivalent to all three slope-vector
dot products. This is how the imaginary reciprocal correlation
determinants are kept without square-root variables. -/
private theorem actual_slope_annihilator (G : Fin 3→Fin 3→ℝ) (k n : Fin 3→ℝ)
    (p : Fin 3) (hp : k p≠0) (hG : ∀ i j,G i j=k i*k j) :
    (∀ i,∑ j,G i j*n j=0) ↔ ∑ j,k j*n j=0 := by
  have he (i : Fin 3) : (∑ j,G i j*n j)=k i*(∑ j,k j*n j) := by
    simp_rw [hG]
    have hh := congrArg (fun f : Fin 3→ℝ=>f i) (Matrix.vecMulVec_mulVec k k n)
    simpa [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Pi.smul_apply,op_smul_eq_mul,
      smul_eq_mul,mul_comm] using hh
  constructor
  · intro h
    have hh := h p
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left hp
  · intro h i
    rw [he,h,mul_zero]

/-- The literal slope Gram data: diagonal squares K, and cyclic
off-diagonal products H plus the common offset t. -/
private def slopeMatrix (K H : Fin 3→ℝ) (t : ℝ) : Fin 3→Fin 3→ℝ :=
  ![![K 0,H 2+t,H 1+t],![H 2+t,K 1,H 0+t],![H 1+t,H 0+t,K 2]]

private theorem slopeMatrix_diag (K H : Fin 3→ℝ) (t : ℝ) (i : Fin 3) :
    slopeMatrix K H t i i=K i := by fin_cases i <;> rfl

private theorem slopeMatrix_cyclic (K H : Fin 3→ℝ) (t : ℝ) (i : Fin 3) :
    slopeMatrix K H t (i+1) (i+2)=H i+t := by fin_cases i <;> rfl

private theorem slopeMatrix_products (K H : Fin 3→ℝ) (t : ℝ) (k : Fin 3→ℝ) :
    ((∀ i,k i^2=K i) ∧ (∀ i,k (i+1)*k (i+2)=H i+t)) ↔
      ∀ i j,slopeMatrix K H t i j=k i*k j := by
  constructor
  · rintro ⟨hD,hP⟩ i j
    have d0 : K 0=k 0*k 0 := by rw [←hD 0,pow_two]
    have d1 : K 1=k 1*k 1 := by rw [←hD 1,pow_two]
    have d2 : K 2=k 2*k 2 := by rw [←hD 2,pow_two]
    have e0 : H 0+t=k 1*k 2 := (hP 0).symm
    have e1 : H 1+t=k 2*k 0 := (hP 1).symm
    have e2 : H 2+t=k 0*k 1 := (hP 2).symm
    fin_cases i <;> fin_cases j
    · exact d0
    · exact e2
    · exact e1.trans (mul_comm _ _)
    · exact e2.trans (mul_comm _ _)
    · exact d1
    · exact e0
    · exact e1
    · exact e0.trans (mul_comm _ _)
    · exact d2
  · intro h
    constructor
    · intro i
      rw [pow_two,←h i i,slopeMatrix_diag]
    · intro i
      rw [←h (i+1) (i+2),slopeMatrix_cyclic]

/-- Exact radical-free feasibility of the literal slope subproblem.
K is the prescribed vector of slope squares and H the uniquely
centered vector of cyclic products from the preceding real
correlation equations. Distinct entries i,j determine the common
offset rationally. The three normals encode the actual imaginary
correlation determinants. Real slopes with positive pivot exist
exactly when the computed product matrix satisfies the pivot
factorization and its three matrix-annihilation equations. The
reciprocal quaternionic chart constructing K,H,normals remains
written, as does the physical-axis problem. -/
theorem actual_radical_free_slope_feasibility (K H : Fin 3→ℝ)
    (normals : Fin 3→Fin 3→ℝ) (i j p : Fin 3)
    (hne : H i≠H j) (hp : 0<K p) :
    let t0 := (K (i+1)*K (i+2)-K (j+1)*K (j+2)-(H i)^2+(H j)^2)/
      (2*(H i-H j))
    let G := slopeMatrix K H t0
    (∃ (k : Fin 3→ℝ) (t : ℝ),0<k p ∧
      (∀ a,k a^2=K a) ∧
      (∀ a,k (a+1)*k (a+2)=H a+t) ∧
      (∀ b,∑ a,k a*normals b a=0)) ↔
    (∀ a b,G a b*G p p=G a p*G b p) ∧
      (∀ b a,∑ l,G a l*normals b l=0) := by
  let t0 := (K (i+1)*K (i+2)-K (j+1)*K (j+2)-(H i)^2+(H j)^2)/
      (2*(H i-H j))
  let G := slopeMatrix K H t0
  have hpG : 0<G p p := by change 0<slopeMatrix K H t0 p p; rw [slopeMatrix_diag]; exact hp
  change (∃ (k : Fin 3→ℝ) (t : ℝ),0<k p ∧
      (∀ a,k a^2=K a) ∧ (∀ a,k (a+1)*k (a+2)=H a+t) ∧
      (∀ b,∑ a,k a*normals b a=0)) ↔
    (∀ a b,G a b*G p p=G a p*G b p) ∧
      (∀ b a,∑ l,G a l*normals b l=0)
  constructor
  · rintro ⟨k,t,hkp,hD,hP,hN⟩
    have hs (a : Fin 3) : (H a+t)^2=K (a+1)*K (a+2) := by
      rw [←hP a,mul_pow,hD (a+1),hD (a+2)]
    have ht : t=t0 := actual_slope_product_offset (H i) (H j)
      (K (i+1)*K (i+2)) (K (j+1)*K (j+2)) t hne (hs i) (hs j)
    have hP' (a : Fin 3) : k (a+1)*k (a+2)=H a+t0 := by rw [←ht]; exact hP a
    have hG : ∀ a b,G a b=k a*k b :=
      (slopeMatrix_products K H t0 k).mp ⟨hD,hP'⟩
    refine ⟨(actual_slope_matrix_pivot G p hpG).mpr ⟨k,hkp,hG⟩,?_⟩
    intro b
    exact (actual_slope_annihilator G k (normals b) p hkp.ne' hG).mpr (hN b)
  · rintro ⟨hG,hN⟩
    obtain ⟨k,hkp,hk⟩ := (actual_slope_matrix_pivot G p hpG).mp hG
    obtain ⟨hD,hP⟩ := (slopeMatrix_products K H t0 k).mpr hk
    refine ⟨k,t0,hkp,hD,hP,?_⟩
    intro b
    exact (actual_slope_annihilator G k (normals b) p hkp.ne' hk).mp (hN b)

private theorem repeated_square (x y r s : ℝ)
    (hx : r^2=x^2-1) (hy : s^2=y^2-1)
    (he : x*s=y*r) : x^2=y^2 := by
  have hh := congrArg (fun u : ℝ=>u^2) he
  linear_combination -hh+x^2*hy-y^2*hx

/-- Constant pairwise slope products cannot occur in the
all-independent rowwise commuting chart: either all three
slopes are literally identical (including sign), or two actual
reciprocal beta squares coincide. In the first case the common
complex-subfield obstruction applies, and in the second the
equal-profile dependency criterion applies. The physical
frame attachment remains written mathematics. -/
theorem actual_constant_slope_products_obstruction (x r k : Fin 3→ℝ) (t : ℝ)
    (h01 : k 0*k 1=t) (h12 : k 1*k 2=t) (h20 : k 2*k 0=t)
    (hn : ∀ i,r i^2+k i^2=x i^2-1)
    (hd : x 0*(r 1*k 2-r 2*k 1)-r 0*(x 1*k 2-x 2*k 1)+
      k 0*(x 1*r 2-x 2*r 1)=0) :
    (∀ i,k i=k 0) ∨ ∃ i j : Fin 3,i≠j ∧ (x i)^2=(x j)^2 := by
  by_cases ht : t=0
  · have h0 : k 0*k 1=0 := h01.trans ht
    have h1 : k 1*k 2=0 := h12.trans ht
    have h2 : k 2*k 0=0 := h20.trans ht
    by_cases hk0 : k 0=0
    · by_cases hk1 : k 1=0
      · by_cases hk2 : k 2=0
        · left
          intro i
          fin_cases i <;> simp [hk0,hk1,hk2]
        · right
          have h : k 2*(x 0*r 1-x 1*r 0)=0 := by
            rw [hk0,hk1] at hd
            linear_combination hd
          have hh : x 0*r 1=x 1*r 0 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk2)
          exact ⟨0,1,by decide,repeated_square _ _ _ _ (by simpa [hk0] using hn 0)
            (by simpa [hk1] using hn 1) hh⟩
      · right
        have hk2 : k 2=0 := (mul_eq_zero.mp h1).resolve_left hk1
        have h : k 1*(x 0*r 2-x 2*r 0)=0 := by
          rw [hk0,hk2] at hd
          linear_combination -hd
        have hh : x 0*r 2=x 2*r 0 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk1)
        exact ⟨0,2,by decide,repeated_square _ _ _ _ (by simpa [hk0] using hn 0)
          (by simpa [hk2] using hn 2) hh⟩
    · right
      have hk1 : k 1=0 := (mul_eq_zero.mp h0).resolve_left hk0
      have hk2 : k 2=0 := (mul_eq_zero.mp h2).resolve_right hk0
      have h : k 0*(x 1*r 2-x 2*r 1)=0 := by
        rw [hk1,hk2] at hd
        linear_combination hd
      have hh : x 1*r 2=x 2*r 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk0)
      exact ⟨1,2,by decide,repeated_square _ _ _ _ (by simpa [hk1] using hn 1)
        (by simpa [hk2] using hn 2) hh⟩
  · left
    have hk0 : k 0≠0 := by intro h; rw [h,zero_mul] at h01; exact ht h01.symm
    have hk1 : k 1≠0 := by intro h; rw [h,mul_zero] at h01; exact ht h01.symm
    have he2 : k 1*(k 2-k 0)=0 := by linear_combination h12-h01
    have he1 : k 0*(k 1-k 2)=0 := by linear_combination h01-h20
    have h02 := sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_left hk1)
    have h12' := sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hk0)
    intro i
    fin_cases i
    · rfl
    · exact h12'.trans h02
    · exact h02

#print axioms actual_radical_free_slope_feasibility
#print axioms actual_constant_slope_products_obstruction
end D5.S3.Quantum.FourierCircuit.KramersRadicalFreeSlope
