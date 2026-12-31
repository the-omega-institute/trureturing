/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness
   mirror-E: none(waiver:exact-period-conditioned-farey-spectrum)
   anchors: []
   utility: none
   digest: Arbitrary coprime exposed-face witnesses and exact full period-conditioned closed-box universal Farey spectrum. -/
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyConductor
import D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
import D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyWitness
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyConductor

/-- Exact-cap exposed-face matrix with arbitrary free normalized coin
coefficients, not restricted to consecutive pair. -/
def periodFareyMatrix (B d a b : ℕ) : Matrix (Fin 2) (Fin 5) ℤ :=
  Matrix.of ![![(d:ℤ)*a,(d:ℤ)*b,0,1,B],![0,0,1,1,1]]

theorem period_farey_matrix_surj (B d a b : ℕ) :
    Function.Surjective (periodFareyMatrix B d a b).mulVec := by
  intro y
  refine ⟨![0,0,y 1-y 0,y 0,0],?_⟩
  funext i
  fin_cases i <;> simp [periodFareyMatrix,mulVec,dotProduct,Fin.sum_univ_succ]

theorem period_farey_matrix_exact_cap (B d a b : ℕ)
    (hB : 0<B) (ha : d*a≤B) (hb : d*b≤B) :
    (∀ f : Fin 2→Fin 5,((periodFareyMatrix B d a b).submatrix id f).det.natAbs≤B) ∧
    ∃ f : Fin 2→Fin 5,((periodFareyMatrix B d a b).submatrix id f).det.natAbs=B := by
  constructor
  · intro f
    have ha' : (d:ℤ)*(a:ℤ)≤B := by exact_mod_cast ha
    have hb' : (d:ℤ)*(b:ℤ)≤B := by exact_mod_cast hb
    have ha0 : 0≤(d:ℤ)*(a:ℤ) := by positivity
    have hb0 : 0≤(d:ℤ)*(b:ℤ) := by positivity
    change (Matrix.of (fun i j=>periodFareyMatrix B d a b i (f j)) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤B
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    generalize h₀ : f 0=i
    generalize h₁ : f 1=j
    fin_cases i <;> fin_cases j <;> norm_num [periodFareyMatrix] <;> omega
  · refine ⟨![2,4],?_⟩
    rw [Matrix.det_fin_two]
    simp [periodFareyMatrix]

/-- Positive strict witness on the two free literal variables; all three
height-one coordinates are forced zero. -/
theorem period_farey_real_witness (B d a b : ℕ) (hd : 0<d) (ha : 0<a) (hb : 0<b) :
    ∃ x : Fin 5→ℝ,BoxFibre (periodFareyMatrix B d a b) boundaryTarget (fun _=>1) x ∧
      0<x 0 ∧ x 0<1 ∧ 0<x 1 ∧ x 1<1 := by
  let w : ℝ := (d:ℝ)*((a:ℝ)+b)
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  have hb' : (1:ℝ)≤b := by exact_mod_cast hb
  have hw : 1<w := by dsimp [w]; nlinarith
  have hp : 0<1/w := by positivity
  have hlt : 1/w<1 := (div_lt_one (by linarith)).mpr hw
  refine ⟨![1/w,1/w,0,0,0],⟨?_,?_⟩,hp,hlt,hp,hlt⟩
  · funext i
    fin_cases i
    · simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ,w]
      field_simp
    · simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ]
  · intro i
    fin_cases i
    · exact ⟨hp.le,by simpa using hlt.le⟩
    · exact ⟨hp.le,by simpa using hlt.le⟩
    · norm_num
    · norm_num
    · norm_num

/-- All closed feasible points have zero height-one coordinates. -/
theorem period_farey_height_zero (B d a b : ℕ) (x : Fin 5→ℝ)
    (hx : BoxFibre (periodFareyMatrix B d a b) boundaryTarget (fun _=>1) x) :
    x 2=0 ∧ x 3=0 ∧ x 4=0 := by
  have H := congrFun hx.1 (1:Fin 2)
  simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ] at H
  have h2 := (hx.2 2).1
  have h3 := (hx.2 3).1
  have h4 := (hx.2 4).1
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The actual minimal coordinate face has exactly the first two free indices. -/
theorem period_farey_free_iff (B d a b : ℕ) (hd : 0<d) (ha : 0<a) (hb : 0<b) (i : Fin 5) :
    FreeCoordinate (periodFareyMatrix B d a b) boundaryTarget (fun _=>1) i ↔ i=0 ∨ i=1 := by
  obtain ⟨x,hx,h0,h0',h1,h1'⟩ := period_farey_real_witness B d a b hd ha hb
  constructor
  · intro H
    obtain ⟨z,hz,hpos⟩ := H.1
    obtain ⟨hz2,hz3,hz4⟩ := period_farey_height_zero B d a b z hz
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((ne_of_gt hpos) hz2)
    · exact False.elim ((ne_of_gt hpos) hz3)
    · exact False.elim ((ne_of_gt hpos) hz4)
  · rintro (H|H)
    · subst i; exact ⟨⟨x,hx,h0⟩,⟨x,hx,by simpa using h0'⟩⟩
    · subst i; exact ⟨⟨x,hx,h1⟩,⟨x,hx,by simpa using h1'⟩⟩

/-- The face base vanishes on the exposed-height family. -/
theorem period_farey_face_base_zero (B d a b : ℕ) (hd : 0<d) (ha : 0<a) (hb : 0<b) :
    faceBase (periodFareyMatrix B d a b) boundaryTarget (fun _=>1)=0 := by
  classical
  funext i
  by_cases H : FreeCoordinate (periodFareyMatrix B d a b) boundaryTarget (fun _=>1) i
  · simp [faceBase,H]
  · have hn : ¬∃ x,BoxFibre (periodFareyMatrix B d a b) boundaryTarget (fun _=>1) x ∧ 0<x i := by
      rintro ⟨x,hx,hpos⟩
      obtain ⟨hx2,hx3,hx4⟩ := period_farey_height_zero B d a b x hx
      have H' := fun hh=>(H ((period_farey_free_iff B d a b hd ha hb i).mpr hh))
      fin_cases i
      · exact H' (Or.inl rfl)
      · exact H' (Or.inr rfl)
      · exact (ne_of_gt hpos) hx2
      · exact (ne_of_gt hpos) hx3
      · exact (ne_of_gt hpos) hx4
    simp [faceBase,H,hn]

/-- The exact signed period of the actual minimal coordinate face is d,
not just a necessary divisibility bound for nonnegative solutions. -/
theorem period_farey_face_signed_period (B d a b : ℕ) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (hab : Nat.Coprime a b) (m : ℤ) :
    SignedScale (faceMatrix (periodFareyMatrix B d a b) boundaryTarget (fun _=>1))
      (faceResidual (periodFareyMatrix B d a b) boundaryTarget (fun _=>1)) m ↔ (d:ℤ)∣m := by
  classical
  let J := FaceCols (periodFareyMatrix B d a b) boundaryTarget (fun _=>1)
  let j₀ : J := ⟨0,(period_farey_free_iff B d a b hd ha hb 0).mpr (Or.inl rfl)⟩
  let j₁ : J := ⟨1,(period_farey_free_iff B d a b hd ha hb 1).mpr (Or.inr rfl)⟩
  have hne : j₀≠j₁ := by
    intro H; have H' := congrArg Subtype.val H; change (0:Fin 5)=1 at H'; omega
  have hu : (Finset.univ : Finset J)={j₀,j₁} := by
    ext j
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    rcases (period_farey_free_iff B d a b hd ha hb j.1).mp j.2 with H|H
    · exact Or.inl (Subtype.ext H)
    · exact Or.inr (Subtype.ext H)
  have hres : faceResidual (periodFareyMatrix B d a b) boundaryTarget (fun _=>1)=boundaryTarget := by
    rw [faceResidual,period_farey_face_base_zero B d a b hd ha hb,mulVec_zero,sub_zero]
  have hscale (z : J→ℤ) :
      faceMatrix (periodFareyMatrix B d a b) boundaryTarget (fun _=>1)*ᵥz=
        ![(d:ℤ)*a*z j₀+(d:ℤ)*b*z j₁,0] := by
    funext i
    change (∑ j : J,periodFareyMatrix B d a b i j.1*z j)=_
    rw [hu,Finset.sum_pair hne]
    fin_cases i <;> simp [periodFareyMatrix,j₀,j₁]
  rw [hres]
  constructor
  · rintro ⟨z,hz⟩
    have H := congrFun ((hscale z).symm.trans hz) (0:Fin 2)
    simp [boundaryTarget] at H
    exact ⟨(a:ℤ)*z j₀+(b:ℤ)*z j₁,by linarith [H]⟩
  · rintro ⟨q,hq⟩
    let u := Int.gcdA (a:ℤ) (b:ℤ)
    let v := Int.gcdB (a:ℤ) (b:ℤ)
    have Hb := Int.gcd_eq_gcd_ab (a:ℤ) (b:ℤ)
    have hgcd : Int.gcd (a:ℤ) (b:ℤ)=1 := by
      exact_mod_cast (Nat.coprime_iff_gcd_eq_one.mp hab)
    rw [hgcd] at Hb
    have hBez : (a:ℤ)*u+(b:ℤ)*v=1 := by simpa [u,v] using Hb.symm
    let z : J→ℤ := fun j=>if j=j₀ then q*u else q*v
    refine ⟨z,?_⟩
    rw [hscale]
    funext i
    fin_cases i
    · simp [z,hne.symm,boundaryTarget,hq]
      linear_combination (d:ℤ)*q*hBez
    · simp [boundaryTarget]


/-- At a multiple of the period, bounded nonnegative integral scales for
the witness are exactly the arbitrary two-coin representations. -/
theorem period_farey_witness_scale_iff (B d a b q : ℕ) (hd : 0<d) (ha : 0<a) (hb : 0<b) :
    (∃ z : Fin 5→ℤ,(∀ i,0≤z i ∧ z i≤(d:ℤ)*(q:ℤ)) ∧
      periodFareyMatrix B d a b *ᵥ z=((d:ℤ)*(q:ℤ)) • boundaryTarget) ↔
    ∃ u v : ℕ,a*u+b*v=q := by
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have haZ : (0:ℤ)<a := by exact_mod_cast ha
  have hbZ : (0:ℤ)<b := by exact_mod_cast hb
  constructor
  · rintro ⟨z,hz,h⟩
    have H := congrFun h (1:Fin 2)
    simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ] at H
    have hz2 : z 2=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    have hz3 : z 3=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    have hz4 : z 4=0 := by have := (hz 2).1; have := (hz 3).1; have := (hz 4).1; omega
    have H₀ := congrFun h (0:Fin 2)
    simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ,hz2,hz3,hz4] at H₀
    have H' : (d:ℤ)*((a:ℤ)*z 0+(b:ℤ)*z 1)=(d:ℤ)*q := by linarith [H₀]
    have H'' := mul_left_cancel₀ hdZ.ne' H'
    refine ⟨(z 0).toNat,(z 1).toNat,?_⟩
    have hz0 : ((z 0).toNat:ℤ)=z 0 := Int.toNat_of_nonneg (hz 0).1
    have hz1 : ((z 1).toNat:ℤ)=z 1 := Int.toNat_of_nonneg (hz 1).1
    exact_mod_cast (show (a:ℤ)*((z 0).toNat:ℤ)+(b:ℤ)*((z 1).toNat:ℤ)=(q:ℤ) by rw [hz0,hz1]; exact H'')
  · rintro ⟨u,v,H⟩
    have H' : (a:ℤ)*(u:ℤ)+(b:ℤ)*(v:ℤ)=q := by exact_mod_cast H
    have hu : (u:ℤ)≤q := by nlinarith
    have hv : (v:ℤ)≤q := by nlinarith
    have hq : (q:ℤ)≤(d:ℤ)*q := by nlinarith
    have hn : (0:ℤ)≤(d:ℤ)*q := by positivity
    refine ⟨![(u:ℤ),(v:ℤ),0,0,0],?_,?_⟩
    · intro i; fin_cases i <;> simp [hu.trans hq,hv.trans hq,hn]
    · funext i
      fin_cases i <;> simp [periodFareyMatrix,boundaryTarget,mulVec,dotProduct,Fin.sum_univ_succ]
      linarith [congrArg (fun x : ℤ=>(d:ℤ)*x) H']

/-- Universal closed-box scale property at the exact determinant cap and
a specified actual minimal-face signed period. -/
def UniversalExactClosedPeriodScale (B d m : ℕ) : Prop :=
    ∀ (r : ℕ) (I : Type) [Fintype I] (D : Matrix (Fin r) I ℤ)
      (_hD : Function.Surjective D.mulVec),
      (∀ j : Fin r→I,(D.submatrix id j).det.natAbs≤B) →
      (∃ j : Fin r→I,(D.submatrix id j).det.natAbs=B) →
      ∀ (y : Fin r→ℤ) (cap : I→ℤ),
      (∃ x,BoxFibre D y cap x) →
      (∀ n : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) n↔(d:ℤ)∣n) →
      ∃ z : I→ℤ,(∀ i,0≤z i∧z i≤(m:ℤ)*cap i)∧D*ᵥz=(m:ℤ) • y

/-- The exact universal normalized Farey spectrum at fixed actual boundary
period, including caps not divisible by that period. -/
theorem exact_closed_period_farey_spectrum (B d m : ℕ) (hd : 0<d) (hdB : d≤B) (hm : 0<m) :
    UniversalExactClosedPeriodScale B d m ↔
      ∃ q : ℕ,0<q ∧ m=d*q ∧ FareyAdjacentIntervalScale (B/d) q := by
  constructor
  · intro H
    have hBd : d*1≤B := by simpa using hdB
    obtain ⟨hc,hatt⟩ := period_farey_matrix_exact_cap B d 1 1 (by omega) hBd hBd
    obtain ⟨x,hx,_,_,_,_⟩ := period_farey_real_witness B d 1 1 hd (by decide) (by decide)
    have H' := H 2 (Fin 5) (periodFareyMatrix B d 1 1) (period_farey_matrix_surj B d 1 1)
      hc hatt boundaryTarget (fun _=>1) ⟨x,hx⟩
      (period_farey_face_signed_period B d 1 1 hd (by decide) (by decide) (by decide))
    obtain ⟨w,hw,he⟩ := (face_scaled_box_iff _ _ _ ⟨x,hx⟩ m (by exact_mod_cast hm)).mp H'
    have hdiv : d∣m := Int.natCast_dvd_natCast.mp
      ((period_farey_face_signed_period B d 1 1 hd (by decide) (by decide) (by decide) m).mp ⟨w,he⟩)
    obtain ⟨q,hq⟩ := hdiv
    have hq0 : 0<q := by
      by_contra H
      have hz : q=0 := by omega
      simp [hz] at hq
      omega
    refine ⟨q,hq0,hq,farey_adjacent_interval_of_pair _ _ ?_⟩
    intro a b ha ha' hb hb' hab
    have hda : d*a≤B := (Nat.mul_le_mul_left d ha').trans (Nat.mul_div_le B d)
    have hdb : d*b≤B := (Nat.mul_le_mul_left d hb').trans (Nat.mul_div_le B d)
    obtain ⟨hc,hatt⟩ := period_farey_matrix_exact_cap B d a b (by omega) hda hdb
    obtain ⟨x,hx,_,_,_,_⟩ := period_farey_real_witness B d a b hd ha hb
    obtain ⟨z,hz,hDz⟩ := H 2 (Fin 5) (periodFareyMatrix B d a b) (period_farey_matrix_surj B d a b)
      hc hatt boundaryTarget (fun _=>1) ⟨x,hx⟩ (period_farey_face_signed_period B d a b hd ha hb hab)
    have hqZ : (m:ℤ)=(d:ℤ)*(q:ℤ) := by exact_mod_cast hq
    exact (period_farey_witness_scale_iff B d a b q hd ha hb).mp
      ⟨z,by simpa [hqZ] using hz,by simpa only [hqZ] using hDz⟩
  · rintro ⟨q,hq,hEq,hf⟩ r I _ D hD hcap _ y cap hbox hperiod
    obtain ⟨e,he,heB,heperiod,_,htail⟩ := original_closed_box_period_farey D hD B (by omega) hcap y cap hbox
    have hde : d∣e := Int.natCast_dvd_natCast.mp ((hperiod (e:ℤ)).mp ((heperiod (e:ℤ)).mpr (dvd_refl _)))
    have hed : e∣d := Int.natCast_dvd_natCast.mp ((heperiod (d:ℤ)).mp ((hperiod (d:ℤ)).mpr (dvd_refl _)))
    have heq : e=d := Nat.dvd_antisymm hed hde
    subst e
    obtain ⟨z,hz,hDz⟩ := htail q hq ((farey_pair_iff_adjacent_interval (B/d) q).mpr hf)
    have hqZ : (m:ℤ)=(d:ℤ)*(q:ℤ) := by exact_mod_cast hEq
    exact ⟨z,by simpa only [hqZ] using hz,by simpa only [hqZ] using hDz⟩

#print axioms period_farey_witness_scale_iff
#print axioms exact_closed_period_farey_spectrum
#print axioms period_farey_matrix_surj
#print axioms period_farey_matrix_exact_cap
#print axioms period_farey_real_witness
#print axioms period_farey_height_zero
#print axioms period_farey_free_iff
#print axioms period_farey_face_base_zero
#print axioms period_farey_face_signed_period
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyWitness
