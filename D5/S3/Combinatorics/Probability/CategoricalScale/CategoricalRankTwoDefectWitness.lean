/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness
   mirror-E: none(waiver:actual-rank-two-defect-compatibility)
   anchors: []
   utility: none
   digest: Literal unit-cap intrinsic rank-two free-span witness with one excess forced coordinate at every positive signed period up to the exact determinant cap. -/
import D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRankTwoDefectWitness
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod

/-- Literal unit-box matrix with two free types and two endpoint-forced columns. -/
def witnessMatrix (B d : ℕ) : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of ![![(d:ℤ),d,0,0,0,1],![-(B:ℤ),-B,1,1,0,0],![0,0,0,0,1,1]]

/-- Integer target with exposed height zero and the free horizontal remainder. -/
def witnessTarget (B d : ℕ) : Fin 3→ℤ := ![1,1-(B/d:ℕ),0]

/-- The literal original matrix is onto its integral row target. -/
theorem witness_matrix_surj (B d : ℕ) :
    Function.Surjective (witnessMatrix B d).mulVec := by
  intro y
  refine ⟨![0,0,y 1,0,y 2-y 0,y 0],?_⟩
  funext i; fin_cases i <;> simp [witnessMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

private def witnessCore (B d : ℕ) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![![(d:ℤ),0,0,1],![-(B:ℤ),1,0,0],![0,0,1,1]]
private def witnessType (j : Fin 6) : Fin 4 := ![0,0,1,1,2,3] j
private theorem witness_type_eq (B d : ℕ) (i : Fin 3) (j : Fin 6) :
    witnessMatrix B d i j=witnessCore B d i (witnessType j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Every original full panel is bounded by B, and one attains B. -/
theorem witness_exact_cap (B d : ℕ) (hB : 0<B) (hdB : d≤B) :
    (∀ p : Fin 3→Fin 6,((witnessMatrix B d).submatrix id p).det.natAbs≤B) ∧
    ∃ p : Fin 3→Fin 6,((witnessMatrix B d).submatrix id p).det.natAbs=B := by
  constructor
  · intro p
    change (Matrix.of (fun i j=>witnessMatrix B d i (p j)) : Matrix (Fin 3) (Fin 3) ℤ).det.natAbs≤B
    simp only [witness_type_eq]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    generalize h0 : witnessType (p 0)=i
    generalize h1 : witnessType (p 1)=j
    generalize h2 : witnessType (p 2)=k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [witnessCore] <;> try ring_nf
    all_goals omega
  · refine ⟨![0,4,5],?_⟩
    rw [Matrix.det_fin_three]
    simp [witnessMatrix]

/-- A strict witness for all four actual free coordinates. -/
theorem witness_real_strict (B d : ℕ) (hd : 0<d) :
    ∃ x : Fin 6→ℝ,BoxFibre (witnessMatrix B d) (witnessTarget B d) (fun _=>1) x ∧
      (∀ i, i.val<4→0<x i ∧ x i<1) := by
  let a : ℝ := 1/(2*(d:ℝ))
  let b : ℝ := (1+(B%d:ℕ)/(d:ℝ))/2
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hrem : (B%d:ℕ)<d := Nat.mod_lt _ hd
  have hremR : ((B%d:ℕ):ℝ)<d := by exact_mod_cast hrem
  have hdiv : ((B%d:ℕ):ℝ)+(d:ℝ)*((B/d:ℕ):ℝ)=B := by
    exact_mod_cast Nat.mod_add_div B d
  have ha0 : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; apply (div_lt_one (by positivity)).mpr; linarith
  have hb0 : 0<b := by dsimp [b]; positivity
  have hb1 : b<1 := by dsimp [b]; have H := (div_lt_one hdR).mpr hremR; linarith
  refine ⟨![a,a,b,b,0,0],⟨?_,?_⟩,?_⟩
  · funext i
    fin_cases i
    · simp [witnessMatrix,witnessTarget,mulVec,dotProduct,Fin.sum_univ_succ,a]
      field_simp
      norm_num
    · have hY : ((witnessTarget B d 1:ℤ):ℝ)=1-((B/d:ℕ):ℝ) := by
        change ((1-((B/d:ℕ):ℤ):ℤ):ℝ)=_
        push_cast
        rfl
      change ((witnessMatrix B d).map (Int.castRingHom ℝ) *ᵥ ![a,a,b,b,0,0]) 1=((witnessTarget B d 1:ℤ):ℝ)
      rw [hY]
      simp [witnessMatrix,mulVec,dotProduct,Fin.sum_univ_succ,a,b]
      field_simp
      nlinarith only [hdiv]
    · simp [witnessMatrix,witnessTarget,mulVec,dotProduct,Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp [ha0.le,ha1.le,hb0.le,hb1.le]
  · intro i hi
    fin_cases i <;> simp_all

/-- Every actual box solution has its final two coordinates zero. -/
theorem witness_forced_zero (B d : ℕ) (x : Fin 6→ℝ)
    (hx : BoxFibre (witnessMatrix B d) (witnessTarget B d) (fun _=>1) x) :
    x 4=0 ∧ x 5=0 := by
  have H := congrFun hx.1 (2:Fin 3)
  simp [witnessMatrix,witnessTarget,mulVec,dotProduct,Fin.sum_univ_succ] at H
  have ha := (hx.2 4).1
  have hb := (hx.2 5).1
  constructor <;> linarith

/-- The actual free set is exactly the first four literal coordinates. -/
theorem witness_actual_free_iff (B d : ℕ) (hd : 0<d) (i : Fin 6) :
    FreeCoordinate (witnessMatrix B d) (witnessTarget B d) (fun _=>1) i ↔ i.val<4 := by
  obtain ⟨x,hx,hstrict⟩ := witness_real_strict B d hd
  constructor
  · intro H
    obtain ⟨z,hz,hpos⟩ := H.1
    obtain ⟨h4,h5⟩ := witness_forced_zero B d z hz
    fin_cases i <;> norm_num at * <;> linarith
  · intro hi
    obtain ⟨hp,hq⟩ := hstrict i hi
    exact ⟨⟨x,hx,hp⟩,⟨x,hx,by simpa using hq⟩⟩

/-- The protected actual face base is identically zero. -/
theorem witness_face_base_zero (B d : ℕ) (hd : 0<d) :
    faceBase (witnessMatrix B d) (witnessTarget B d) (fun _=>1)=0 := by
  classical
  funext i
  by_cases H : FreeCoordinate (witnessMatrix B d) (witnessTarget B d) (fun _=>1) i
  · simp [faceBase,H]
  · have hn : ¬∃ x,BoxFibre (witnessMatrix B d) (witnessTarget B d) (fun _=>1) x ∧ 0<x i := by
      rintro ⟨x,hx,hpos⟩
      obtain ⟨h4,h5⟩ := witness_forced_zero B d x hx
      have hi := fun hh=>H ((witness_actual_free_iff B d hd i).mpr hh)
      fin_cases i <;> norm_num at * <;> linarith
    simp [faceBase,H,hn]


/-- Exact image of the actual free face: the first coordinate is a
multiple of d, the second arbitrary, and the last zero. -/
theorem witness_face_range_iff (B d : ℕ) (hd : 0<d) (z : Fin 3→ℤ) :
    z∈(faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1)).mulVecLin.range ↔
      (d:ℤ)∣z 0 ∧ z 2=0 := by
  classical
  let J := FaceCols (witnessMatrix B d) (witnessTarget B d) (fun _=>1)
  let A := faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1)
  constructor
  · rintro ⟨u,hu⟩
    have H0 := congrFun hu (0:Fin 3)
    have H2 := congrFun hu (2:Fin 3)
    change (∑ j : J,witnessMatrix B d 0 j.1*u j)=z 0 at H0
    change (∑ j : J,witnessMatrix B d 2 j.1*u j)=z 2 at H2
    refine ⟨?_,?_⟩
    · rw [←H0]
      apply Finset.dvd_sum
      intro j _
      have hj := (witness_actual_free_iff B d hd j.1).mp j.2
      have he : (d:ℤ)∣witnessMatrix B d 0 j.1 := by
        generalize h : j.1=i at *
        fin_cases i <;> norm_num [witnessMatrix] at *
      exact dvd_mul_of_dvd_left he _
    · rw [←H2]
      apply Finset.sum_eq_zero
      intro j _
      have hj := (witness_actual_free_iff B d hd j.1).mp j.2
      have he : witnessMatrix B d 2 j.1=0 := by
        generalize h : j.1=i at *
        fin_cases i <;> norm_num [witnessMatrix] at *
      rw [he,zero_mul]
  · rintro ⟨⟨q,hq⟩,hz⟩
    let j0 : J := ⟨0,(witness_actual_free_iff B d hd 0).mpr (by decide)⟩
    let j2 : J := ⟨2,(witness_actual_free_iff B d hd 2).mpr (by decide)⟩
    refine ⟨Pi.single j0 q+Pi.single j2 (z 1+(B:ℤ)*q),?_⟩
    change A *ᵥ (Pi.single j0 q+Pi.single j2 (z 1+(B:ℤ)*q))=z
    rw [Matrix.mulVec_add,Matrix.mulVec_single,Matrix.mulVec_single]
    have hcol0 : A.col j0= ![(d:ℤ),-(B:ℤ),0] := by
      funext i
      change witnessMatrix B d i 0=_
      fin_cases i <;> rfl
    have hcol2 : A.col j2= ![(0:ℤ),1,0] := by
      funext i
      change witnessMatrix B d i 2=_
      fin_cases i <;> rfl
    rw [hcol0,hcol2]
    funext i
    fin_cases i <;> simp [hq,hz]

/-- The exact actual residual signed period is d. -/
theorem witness_actual_signed_period (B d : ℕ) (hd : 0<d) (m : ℤ) :
    SignedScale (faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1))
      (faceResidual (witnessMatrix B d) (witnessTarget B d) (fun _=>1)) m ↔ (d:ℤ)∣m := by
  rw [faceResidual,witness_face_base_zero B d hd,Matrix.mulVec_zero,sub_zero]
  change m • witnessTarget B d∈(faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1)).mulVecLin.range ↔ _
  rw [witness_face_range_iff B d hd]
  simp [witnessTarget,Pi.smul_apply]

/-- The actual integral free image has rank two. -/
theorem witness_actual_free_rank_two (B d : ℕ) (hd : 0<d) :
    Module.finrank ℤ (faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1)).mulVecLin.range=2 := by
  let E : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![(d:ℤ),0],![0,1],![0,0]]
  have heq : (faceMatrix (witnessMatrix B d) (witnessTarget B d) (fun _=>1)).mulVecLin.range=E.mulVecLin.range := by
    ext z
    rw [witness_face_range_iff B d hd]
    constructor
    · rintro ⟨⟨q,hq⟩,hz⟩
      refine ⟨![q,z 1],?_⟩
      funext i
      fin_cases i <;> simp [E,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hq,hz]
    · rintro ⟨u,hu⟩
      have H0 := congrFun hu (0:Fin 3)
      have H2 := congrFun hu (2:Fin 3)
      simp [E,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at H0 H2
      exact ⟨⟨u 0,H0.symm⟩,H2.symm⟩
  have hE : Function.Injective E.mulVec := by
    intro u v h
    have H0 := congrFun h (0:Fin 3)
    have H1 := congrFun h (1:Fin 3)
    simp [E,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at H0 H1
    funext i
    fin_cases i
    · exact H0.resolve_right hd.ne'
    · exact H1
  rw [heq]
  simpa [Module.finrank_fintype_fun_eq_card] using (LinearEquiv.ofInjective E.mulVecLin hE).finrank_eq.symm

/-- Exactly two literal coordinates are endpoint-forced. -/
theorem witness_actual_forced_count_two (B d : ℕ) (hd : 0<d) :
    Fintype.card (ForcedCols (witnessMatrix B d) (witnessTarget B d) (fun _=>1))=2 := by
  classical
  let J := ForcedCols (witnessMatrix B d) (witnessTarget B d) (fun _=>1)
  let e : Fin 2≃J :=
    { toFun := fun i=>⟨![4,5] i,by
        rw [witness_actual_free_iff B d hd]; fin_cases i <;> decide⟩
      invFun := fun j=>if j.1=4 then 0 else 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro j
        apply Subtype.ext
        have hj : ¬j.1.val<4 := fun h=>j.2 ((witness_actual_free_iff B d hd j.1).mpr h)
        change ![4,5] (if j.1=4 then 0 else 1)=j.1
        generalize h : j.1=i at *
        fin_cases i <;> norm_num at * }
  rw [←Fintype.card_congr e,Fintype.card_fin]


/-- Every nonnegative integral multiple of the period, and no other
scale, has an actual bounded integer table on this unit-cap witness. -/
theorem witness_bounded_scale_iff (B d : ℕ) (hd : 0<d) (m : ℤ) (hm : 0≤m) :
    (∃ z : Fin 6→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ witnessMatrix B d *ᵥ z=m • witnessTarget B d) ↔
      (d:ℤ)∣m := by
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  constructor
  · rintro ⟨z,hz,h⟩
    have H := congrFun h (2:Fin 3)
    simp [witnessMatrix,witnessTarget,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply] at H
    have h4 : z 4=0 := by have := (hz 4).1; have := (hz 5).1; omega
    have h5 : z 5=0 := by omega
    have H0 := congrFun h (0:Fin 3)
    simp [witnessMatrix,witnessTarget,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,h4,h5] at H0
    exact ⟨z 0+z 1,by linarith [H0]⟩
  · rintro ⟨q,hq⟩
    have hq0 : 0≤q := by
      by_contra! H
      have := mul_neg_of_pos_of_neg hdZ H
      omega
    have hqle : q≤m := by
      have hd1 : (1:ℤ)≤d := by omega
      nlinarith
    have hrem : (B%d:ℕ)<d := Nat.mod_lt _ hd
    have hremZ : ((B%d:ℕ):ℤ)≤d := by exact_mod_cast hrem.le
    have hr0 : 0≤((B%d:ℕ):ℤ)*q := by positivity
    have hrle : ((B%d:ℕ):ℤ)*q≤m := by nlinarith
    have hdiv : ((B%d:ℕ):ℤ)+(d:ℤ)*((B/d:ℕ):ℤ)=B := by
      exact_mod_cast Nat.mod_add_div B d
    let R : ℤ := (B%d:ℕ)
    let Q : ℤ := (B/d:ℕ)
    have hdiv' : R+(d:ℤ)*Q=B := hdiv
    refine ⟨![q,0,m,R*q,0,0],?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨hq0,hqle⟩
      · exact ⟨le_rfl,hm⟩
      · exact ⟨hm,le_rfl⟩
      · exact ⟨hr0,hrle⟩
      · exact ⟨le_rfl,hm⟩
      · exact ⟨le_rfl,hm⟩
    · funext i
      fin_cases i
      · simp [witnessMatrix,witnessTarget,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,hq]
      · change (witnessMatrix B d *ᵥ ![q,0,m,R*q,0,0]) 1=m*(1-Q)
        simp [witnessMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
        rw [hq]
        linear_combination q*hdiv'
      · simp [witnessMatrix,witnessTarget,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply]

/-- Complete actual rank-two free-span compatibility witness, at one
excess forced coordinate, for every positive period up to the exact cap. -/
theorem actual_rank_two_one_excess_witness (B d : ℕ) (hd : 0<d) (hdB : d≤B) :
    let D := witnessMatrix B d
    let y := witnessTarget B d
    let cap : Fin 6→ℤ := fun _=>1
    Function.Surjective D.mulVec ∧
      (∀ p : Fin 3→Fin 6,(D.submatrix id p).det.natAbs≤B) ∧
      (∃ p : Fin 3→Fin 6,(D.submatrix id p).det.natAbs=B) ∧
      (∃ x,BoxFibre D y cap x) ∧
      Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=2 ∧
      Fintype.card (ForcedCols D y cap)=2 ∧
      (∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) ∧
      (∀ m : ℤ,0≤m→((∃ z,(∀ i,0≤z i ∧ z i≤m) ∧ D*ᵥz=m • y) ↔ (d:ℤ)∣m)) := by
  obtain ⟨hcap,hatt⟩ := witness_exact_cap B d (by omega) hdB
  obtain ⟨x,hx,_⟩ := witness_real_strict B d hd
  exact ⟨witness_matrix_surj B d,hcap,hatt,⟨x,hx⟩,witness_actual_free_rank_two B d hd,
    witness_actual_forced_count_two B d hd,witness_actual_signed_period B d hd,witness_bounded_scale_iff B d hd⟩

#print axioms witness_matrix_surj
#print axioms witness_exact_cap
#print axioms witness_real_strict
#print axioms witness_forced_zero
#print axioms witness_actual_free_iff
#print axioms witness_face_base_zero
#print axioms witness_face_range_iff
#print axioms witness_actual_signed_period
#print axioms witness_actual_free_rank_two
#print axioms witness_actual_forced_count_two
#print axioms witness_bounded_scale_iff
#print axioms actual_rank_two_one_excess_witness
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRankTwoDefectWitness
