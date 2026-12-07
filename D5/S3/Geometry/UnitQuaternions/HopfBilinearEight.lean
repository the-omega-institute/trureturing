/- GID: D5/S3/Geometry/UnitQuaternions/HopfBilinearEight
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HopfBilinearEight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eight signed native quaternion channels recover a jointly unknown unit probe and pointer. -/

import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
open scoped Quaternion BigOperators
open Quaternion
noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def energy (x : Vec) := ∑ j, x j^2
abbrev UnitVec := {v : Vec // energy v = 1}
abbrev State := UnitVec × UnitVec
def outer (n p : Vec) : Mat := fun i j => n i*p j
def matrix (v : State) := outer v.1.val v.2.val
def addresses : Fin 8 → Fin 8 × Fin 8 := ![(0,3),(2,7),(5,0),(5,2),(6,1),(6,6),(7,5),(7,6)]
def signs : Fin 8 → Vec := ![![1,1,1],![1,1,-1],![1,-1,1],![1,-1,-1],
    ![-1,1,1],![-1,1,-1],![-1,-1,1],![-1,-1,-1]]
private def gate (g : Fin 8) : ℍ[ℝ] := ⟨1,signs g 0,signs g 1,signs g 2⟩
private def axes : Fin 3 → ℍ[ℝ] := ![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
private def imag (x : ℍ[ℝ]) : Vec := ![x.imI,x.imJ,x.imK]
def weight (g : Fin 8) (i j : Fin 3) : ℝ :=
  imag (gate (addresses g).1 * axes j * star (gate (addresses g).2)) i / 4
def readMatrix (M : Mat) (g : Fin 8) : ℝ := ∑ i, ∑ j, weight g i j * M i j
def profile (v : State) := readMatrix (matrix v)
def kernelMatrix : Mat := !![-1,1,1;1,1,-1;1,0,1]

private def doubled : Fin 8 → Mat := ![
  !![2,0,0;0,0,-2;0,0,0],
  !![0,0,-2;0,2,0;0,0,0],
  !![0,0,0;0,2,0;-2,0,0],
  !![1,1,-1;1,1,1;-1,1,1],
  !![1,-1,1;-1,1,1;1,1,1],
  !![0,0,-2;2,0,0;0,-2,0],
  !![1,1,1;-1,-1,1;1,-1,1],
  !![1,1,-1;1,1,1;1,-1,-1]]
private lemma weights (g : Fin 8) (i j : Fin 3) : weight g i j = doubled g i j/2 := by
  fin_cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [weight,doubled,addresses,axes,gate,signs,imag]

private lemma kernel (M : Mat) : readMatrix M = 0 ↔ ∃ c : ℝ, M = c • kernelMatrix := by
  constructor
  · intro eq
    have h0 := congrFun eq (0 : Fin 8)
    have h1 := congrFun eq (1 : Fin 8)
    have h2 := congrFun eq (2 : Fin 8)
    have h3 := congrFun eq (3 : Fin 8)
    have h4 := congrFun eq (4 : Fin 8)
    have h5 := congrFun eq (5 : Fin 8)
    have h6 := congrFun eq (6 : Fin 8)
    have h7 := congrFun eq (7 : Fin 8)
    norm_num [readMatrix,weights,doubled,Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨M 2 2,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernelMatrix] <;> linarith
  · rintro ⟨c,rfl⟩
    funext g
    fin_cases g <;> norm_num [readMatrix,weights,doubled,kernelMatrix,Fin.sum_univ_three]

private lemma sub_read (A B : Mat) : readMatrix (A-B) = readMatrix A - readMatrix B := by
  funext g
  simp [readMatrix,mul_sub,Finset.sum_sub_distrib]

private lemma exact_matrix (u v : State) : profile u=profile v ↔ matrix u=matrix v := by
  constructor
  · intro h
    have z : readMatrix (matrix u-matrix v)=0 := by rw [sub_read]; exact sub_eq_zero.mpr h
    obtain ⟨c,eq⟩ := (kernel _).mp z
    have det : (matrix u - matrix v).det = 0 := by simp [Matrix.det_fin_three,matrix,outer]; ring
    rw [eq,Matrix.det_smul] at det
    norm_num [kernelMatrix,Matrix.det_fin_three] at det
    have cz : c=0 := det
    rw [cz,zero_smul] at eq
    exact sub_eq_zero.mp eq
  · intro eq; exact congrArg readMatrix eq

private lemma unit_entry (x : UnitVec) : ∃ i, x.val i ≠ 0 := by
  by_contra! z
  have := x.property
  simp [energy,z] at this

def sameSign (u v : State) : Prop :=
  (v.1.val=u.1.val ∧ v.2.val=u.2.val) ∨ (v.1.val= -u.1.val ∧ v.2.val= -u.2.val)

private lemma sign_factor (u v : State) : matrix u=matrix v ↔ sameSign u v := by
  constructor
  · intro eq
    have rows (i j) : u.1.val i*u.2.val j = v.1.val i*v.2.val j := congrFun (congrFun eq i) j
    have row_sq (w : State) (i : Fin 3) : ∑ j, (w.1.val i*w.2.val j)^2=(w.1.val i)^2 := by
      simp only [mul_pow,← Finset.mul_sum]
      have e:=w.2.property
      change (w.1.val i)^2*energy w.2.val=_
      rw [e,mul_one]
    obtain ⟨i,hi⟩ := unit_entry u.1
    obtain ⟨j,hj⟩ := unit_entry u.2
    have sq : (u.1.val i)^2=(v.1.val i)^2 := by rw [← row_sq u i,← row_sq v i]; simp_rw [rows]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with s|s
    · left
      have p (k) : v.2.val k=u.2.val k := by
        have a := rows i k
        rw [← s] at a
        exact (mul_left_cancel₀ hi a).symm
      exact ⟨funext (fun k => mul_right_cancel₀ hj (by simpa [p] using (rows k j).symm)),funext p⟩
    · right
      have p (k) : v.2.val k= -u.2.val k := by
        apply mul_left_cancel₀ hi
        have a := rows i k
        rw [show v.1.val i= -u.1.val i by linarith] at a
        linarith
      exact ⟨funext (fun k => mul_right_cancel₀ hj (by have a := rows k j; rw [p] at a; change _ = -_ * _; linarith)),funext p⟩
  · rintro (⟨a,b⟩|⟨a,b⟩) <;> ext i j <;> simp [matrix,outer,a,b]

private lemma root_opposite (f : ℝ → ℝ) (continuous : Continuous f) (opp : f 1 = -f 0) :
    ∃ t, f t=0 := by
  by_cases h : f 0 ≤ 0
  · exact intermediate_value_univ 0 1 continuous ⟨h,by linarith⟩
  · exact intermediate_value_univ 1 0 continuous ⟨by linarith,by linarith⟩

private lemma singular_kernel {m : ℕ} (small : m<8) (L : Mat →ₗ[ℝ] (Fin m → ℝ)) : ∃ D : Mat, L D=0 ∧ D≠0 ∧ D.det=0 := by
  have rank := L.finrank_range_add_finrank_ker
  have range := Submodule.finrank_le (LinearMap.range L)
  have ambient : Module.finrank ℝ Mat=9 := by norm_num [Mat,Module.finrank_matrix]
  have cod : Module.finrank ℝ (Fin m → ℝ)=m := by simp
  rw [ambient] at rank
  rw [cod] at range
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R:=ℝ) (M:=LinearMap.ker L) (n:=2) (by omega)
  let f (t : ℝ) : LinearMap.ker L := (1-2*t) • v 0 + (4*t*(1-t)) • v 1
  have cont : Continuous (fun t => ((f t).val).det) := by
    simp only [Matrix.det_fin_three,f,Submodule.coe_add,SetLike.val_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have opp : ((f 1).val).det= -((f 0).val).det := by
    norm_num [f,Matrix.det_fin_three]
    ring
  obtain ⟨t,ht⟩ := root_opposite _ cont opp
  refine ⟨(f t).val,(f t).property,?_,ht⟩
  intro z
  have zz : f t=0 := Subtype.ext z
  have combo : ∑ i, (![1-2*t,4*t*(1-t)] : Fin 2 → ℝ) i • v i = 0 := by simpa [Fin.sum_univ_two,f] using zz
  have c := Fintype.linearIndependent_iff.mp hv _ combo
  have c0:=c 0
  have c1:=c 1
  norm_num at c0 c1
  rcases c1 with h|h <;> linarith

private lemma two_terms (D : Mat) (hd : D.det=0) :
    ∃ a b x y : Vec, ∀ i j, D i j = a i*x j+b i*y j := by
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨k,hk⟩ : ∃ k, v k≠0 := by
    by_contra! h
    exact hv (funext h)
  have relation (i) : D i 0*v 0 + D i 1*v 1 + D i 2*v 2 = 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using congrFun e i
  fin_cases k
  · refine ⟨fun i => D i 1,fun i => D i 2,![-v 1/v 0,1,0],![-v 2/v 0,0,1],?_⟩
    intro i j
    change v 0 ≠ 0 at hk
    fin_cases j <;> simp
    field_simp [hk]
    linarith [relation i]
  · refine ⟨fun i => D i 0,fun i => D i 2,![1,-v 0/v 1,0],![0,-v 2/v 1,1],?_⟩
    intro i j
    change v 1 ≠ 0 at hk
    fin_cases j <;> simp
    field_simp [hk]
    linarith [relation i]
  · refine ⟨fun i => D i 0,fun i => D i 1,![1,0,-v 0/v 2],![0,1,-v 1/v 2],?_⟩
    intro i j
    change v 2 ≠ 0 at hk
    fin_cases j <;> simp
    field_simp [hk]
    linarith [relation i]

private lemma en_nonneg (a : Vec) : 0 ≤ energy a := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma energy_zero {a : Vec} (h : energy a=0) (i : Fin 3) : a i=0 := by
  have w := Finset.single_le_sum (f:=fun j => a j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change a i^2 ≤ energy a at w
  nlinarith [sq_nonneg (a i)]

private def normalized (a : Vec) (h : 0 < energy a) : UnitVec :=
  ⟨fun i => a i / Real.sqrt (energy a), by
    simp only [energy,div_pow,← Finset.sum_div]
    change energy a / Real.sqrt (energy a)^2=1
    rw [Real.sq_sqrt h.le, div_self h.ne']⟩

private lemma normalize_term (a x : Vec) (h : 0 < energy a*energy x) :
    ∃ v : State, ∀ i j, a i*x j = Real.sqrt (energy a*energy x)*matrix v i j := by
  have ha : 0 < energy a := by by_contra! h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg h' (en_nonneg x)]
  have hx : 0 < energy x := by by_contra! h'; nlinarith [mul_nonpos_of_nonneg_of_nonpos (en_nonneg a) h']
  refine ⟨(normalized a ha,normalized x hx),?_⟩
  intro i j
  rw [Real.sqrt_mul ha.le]
  simp only [matrix,outer,normalized]
  field_simp

private def mix (a b : Vec) (c s : ℝ) : Vec := fun i => c*a i+s*b i

private lemma equal_terms (D : Mat) (nz : D≠0) (hd : D.det=0) :
    ∃ u v : State, ∃ c : ℝ, 0<c ∧ D = c • (matrix u-matrix v) := by
  obtain ⟨a,b,x,y,h⟩ := two_terms D hd
  let A (t : ℝ) := mix a b (1-t) t
  let B (t : ℝ) := mix b a (1-t) (-t)
  let X (t : ℝ) := mix x y (1-t) t
  let Y (t : ℝ) := mix y x (1-t) (-t)
  let f (t : ℝ) := energy (A t)*energy (X t)-energy (B t)*energy (Y t)
  have cont : Continuous f := by
    simp only [f,A,B,X,Y,mix,energy,Fin.sum_univ_three]
    fun_prop
  have opp : f 1= -f 0 := by simp [f,A,B,X,Y,mix,energy,Fin.sum_univ_three]
  obtain ⟨t,ht⟩ := root_opposite f cont opp
  have e : energy (A t)*energy (X t) = energy (B t)*energy (Y t) := sub_eq_zero.mp ht
  let w := (1-t)^2+t^2
  have hw : 0<w := by dsimp [w]; nlinarith [sq_nonneg (2*t-1)]
  have decomp (i j) : w*D i j=A t i*X t j+B t i*Y t j := by rw [h]; simp only [w,A,B,X,Y,mix]; ring
  have aux (l r : Vec) (z : energy l*energy r=0) (i j) : l i*r j=0 := by
    rcases mul_eq_zero.mp z with z|z
    · rw [energy_zero z i,zero_mul]
    · rw [energy_zero z j,mul_zero]
  have pos : 0 < energy (A t)*energy (X t) := by
    apply lt_of_le_of_ne (mul_nonneg (en_nonneg _) (en_nonneg _))
    intro zero
    apply nz
    ext i j
    have a0 := aux _ _ zero.symm i j
    have b0 := aux _ _ (e.symm.trans zero.symm) i j
    have hh:=decomp i j
    change D i j=0
    exact (mul_eq_zero.mp (by linarith : w*D i j=0)).resolve_left hw.ne'
  obtain ⟨u,hu⟩ := normalize_term _ _ pos
  obtain ⟨v,hv⟩ := normalize_term _ _ (e ▸ pos)
  let neg : UnitVec := ⟨fun i => -v.1.val i,by simpa [energy] using v.1.property⟩
  refine ⟨u,(neg,v.2),Real.sqrt (energy (A t)*energy (X t))/w,div_pos (Real.sqrt_pos.mpr pos) hw,?_⟩
  ext i j
  have h1:=hu i j
  have h2:=hv i j
  rw [← e] at h2
  have sum:=decomp i j
  change D i j=_*(matrix u i j - (-v.1.val i)*v.2.val j)
  rw [neg_mul,sub_neg_eq_add]
  change D i j = _*(matrix u i j+matrix v i j)
  field_simp
  linarith

private lemma fewer {m : ℕ} (small : m<8) (L : Mat →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u v : State, matrix u ≠ matrix v ∧ L (matrix u)=L (matrix v) := by
  obtain ⟨D,ker,nz,hd⟩ := singular_kernel small L
  obtain ⟨u,v,c,hc,eq⟩ := equal_terms D nz hd
  refine ⟨u,v,fun h => nz (by simp [eq,h]),?_⟩
  rw [eq,map_smul,map_sub,smul_eq_zero] at ker
  exact sub_eq_zero.mp (ker.resolve_left hc.ne')

/-- Signed projection for the two normalized trigrams at an enrolled address. -/
def native (v : State) (g : Fin 8) : ℝ :=
  let p : ℍ[ℝ] := ⟨0,v.2.val 0,v.2.val 1,v.2.val 2⟩
  ∑ i, v.1.val i * imag (gate (addresses g).1*p*star (gate (addresses g).2)) i / 4

private lemma signed_read (v : State) (g : Fin 8) : profile v g=native v g := by
  simp only [native,profile,readMatrix,matrix,outer,weight]
  generalize gate (addresses g).1=a
  generalize star (gate (addresses g).2)=b
  simp [imag,axes,Fin.sum_univ_three]
  ring

def separates {m : ℕ} (L : Mat →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ u v : State, L (matrix u)=L (matrix v) → matrix u=matrix v

private lemma criterion {m : ℕ} (L : Mat →ₗ[ℝ] (Fin m → ℝ)) :
    separates L ↔ ∀ D : Mat, L D=0 → D.det=0 → D=0 := by
  constructor
  · intro inj D ker hd
    by_contra nz
    obtain ⟨u,v,c,hc,eq⟩ := equal_terms D nz hd
    rw [eq,map_smul,map_sub,smul_eq_zero] at ker
    have e := inj u v (sub_eq_zero.mp (ker.resolve_left hc.ne'))
    exact nz (by simp [eq,e])
  · intro test u v eq
    apply sub_eq_zero.mp
    apply test
    · rw [map_sub,eq,sub_self]
    · simp [Matrix.det_fin_three,matrix,outer]; ring

def JointLaw (u v : State) (observed : Fin 8 → ℝ) :=
  (profile u=observed ↔ matrix u=matrix v) ∧
  (profile u=observed ↔ sameSign u v) ∧
  (∀ M : Mat, readMatrix M=0 ↔ ∃ c : ℝ, M=c • kernelMatrix) ∧
  ((∀ g, observed g=native v g) ∧ kernelMatrix.det= -4) ∧
  (∃! M : Mat, (∃ a : State, M=matrix a) ∧ readMatrix M=observed) ∧
  (∀ m (L : Mat →ₗ[ℝ] (Fin m → ℝ)), separates L ↔ ∀ D : Mat, L D=0 → D.det=0 → D=0) ∧
  (∀ m, m<8 → ∀ L : Mat →ₗ[ℝ] (Fin m → ℝ), ∃ a b : State, matrix a ≠ matrix b ∧ L (matrix a)=L (matrix b))

/-- Eight fixed native addresses separate a jointly unknown probe and pointer up to
simultaneous sign. Every seven-channel real bilinear instrument has a unit collision. -/
theorem joint_readout_law (u v : State) : JointLaw u v (profile v) := by
  refine ⟨exact_matrix u v,(exact_matrix u v).trans (sign_factor u v),kernel,
    ⟨signed_read v,by norm_num [kernelMatrix,Matrix.det_fin_three]⟩,?_,fun _ => criterion,fun _ => fewer⟩
  refine ⟨matrix v,⟨⟨v,rfl⟩,rfl⟩,?_⟩
  rintro M ⟨⟨a,rfl⟩,h⟩
  exact (exact_matrix a v).mp h

end
end D5.S3.Geometry.UnitQuaternions.HopfBilinearEight
