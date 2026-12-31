/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyConductor
   mirror-E: none(waiver:relative-period-farey-scale)
   anchors: []
   utility: none
   digest: Exact Farey sufficiency at the actual minimal-face signed period. -/
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyAllCapConductor
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyConductor
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyAllCapConductor
variable {s t : ℕ}

/-- At the actual relative signed period, strict real face feasibility
satisfies the sharper Farey condition at the quotient determinant cap. -/
theorem boundary_relative_face_period_farey {k : ℕ} {J : Type*} [Fintype J]
    (E : Matrix (Coord s t) (Fin s) ℤ) (C : Matrix (Coord s t) (Fin t) ℤ)
    (hdet : (boundaryCompletion E C).det≠0)
    (B : Matrix (Fin s) J ℤ) (hcard : Fintype.card J=s+k)
    (hB : Function.Surjective B.mulVec) (δ Δ : ℕ) (hδ : 1≤δ)
    (hminor : ∀ f : Fin s→J,(Matrix.of (fun i j=>B i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤δ)
    (hbudget : (boundaryCompletion E C).det.natAbs*δ≤Δ)
    (y : Coord s t→ℤ) (cap : J→ℤ) (x : J→ℝ)
    (hx : (E*B).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ j,0<x j ∧ x j<(cap j:ℝ)) :
    ∃ d : ℕ, 0<d ∧ d*δ≤Δ ∧
      (∀ m : ℤ,SignedScale (E*B) y m ↔ (d:ℤ)∣m) ∧
      (∀ q : ℕ,0<q→FareyPairScale (Δ/d) q→
        ∃ z : J→ℤ,(∀ j,0≤z j ∧ z j≤((d:ℤ)*(q:ℤ))*cap j) ∧
          (E*B) *ᵥ z=((d:ℤ)*(q:ℤ)) • y) := by
  let N := (boundaryCompletion E C).det.natAbs
  have hN : 0<N := by dsimp [N]; omega
  have hX : E.map (Int.castRingHom ℝ) *ᵥ (B.map (Int.castRingHom ℝ) *ᵥ x)=(fun i=>(y i:ℝ)) := by
    rw [mulVec_mulVec,← Matrix.map_mul]
    exact hx
  have hNscale : SignedScale E y N := completion_signed_scale E C hdet y _ hX
  obtain ⟨d,hd,hperiod⟩ := signedScale_exact_period E y ⟨N,hN,hNscale⟩
  have hdN : d≤N := Nat.le_of_dvd hN (by exact_mod_cast (hperiod N).mp hNscale)
  have hdδ : d*δ≤Δ := (Nat.mul_le_mul_right δ hdN).trans hbudget
  refine ⟨d,hd,hdδ,fun m=>(signedScale_factor_iff E B hB y m).trans (hperiod m),?_⟩
  intro q hq hf
  obtain ⟨yd,hy⟩ := (hperiod d).mpr (dvd_refl _)
  have hY : E.map (Int.castRingHom ℝ) *ᵥ (fun i=>(yd i:ℝ))=
      (d:ℝ) • (fun i=>(y i:ℝ)) := by
    funext i
    have H := congrFun hy i
    change (∑ j,(E i j:ℝ)*(yd j:ℝ))=(d:ℝ)*(y i:ℝ)
    exact_mod_cast H
  let xd := (d:ℝ) • x
  have hxD : B.map (Int.castRingHom ℝ) *ᵥ xd=(fun i=>(yd i:ℝ)) := by
    apply completion_left_real_injective E C hdet
    rw [hY]
    unfold xd
    rw [mulVec_smul,mulVec_smul,hX]
  have hpD (j : J) : 0<xd j ∧ xd j<((d:ℤ)*cap j:ℤ) := by
    have H : (0:ℝ)<d := by exact_mod_cast hd
    change 0<(d:ℝ)*x j ∧ (d:ℝ)*x j<(((d:ℤ)*cap j:ℤ):ℝ)
    rw [Int.cast_mul,Int.cast_natCast]
    exact ⟨mul_pos H (hpos j).1,mul_lt_mul_of_pos_left (hpos j).2 H⟩
  have hδ' : δ≤Δ/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hdδ)
  have hf' : FareyPairScale δ q := by
    intro a b ha ha' hb hb' hco
    exact hf a b ha (ha'.trans hδ') hb (hb'.trans hδ') hco
  obtain ⟨z,hz,hDz⟩ := farey_own_lattice_box B hcard hB δ hδ hminor yd
    (fun j=>(d:ℤ)*cap j) xd hxD hpD q hq hf'
  refine ⟨z,fun j=>⟨(hz j).1,?_⟩,?_⟩
  · simpa only [mul_assoc,mul_left_comm (q:ℤ) (d:ℤ)] using (hz j).2
  · rw [←mulVec_mulVec,hDz,mulVec_smul,hy,smul_smul,mul_comm (q:ℤ) (d:ℤ)]

/-- Actual minimal-coordinate face attachment. The original closed-box rank
completion and determinant budget are retained, but the normalized strict
face has its exact Farey guarantee rather than only a conductor tail. -/
theorem original_closed_box_period_farey
    {I : Type*} [Fintype I] {r : ℕ}
    (D : Matrix (Fin r) I ℤ) (hD : Function.Surjective D.mulVec)
    (Δ : ℕ) (_hΔ : 1≤Δ)
    (hminor : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : I→ℤ) (h : ∃ x,BoxFibre D y cap x) :
    ∃ d : ℕ,0<d ∧ d≤Δ ∧
      (∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) ∧
      (∀ m : ℤ,0<m→(∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤m*cap i) ∧ D *ᵥ z=m • y)→(d:ℤ)∣m) ∧
      (∀ q : ℕ,0<q→FareyPairScale (Δ/d) q→
        ∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤((d:ℤ)*(q:ℤ))*cap i) ∧ D *ᵥ z=((d:ℤ)*(q:ℤ)) • y) := by
  classical
  let J := FaceCols D y cap
  let A := faceMatrix D y cap
  let yr := faceResidual D y cap
  obtain ⟨x,hx,hpos⟩ := face_residual_strict D y cap h
  obtain ⟨s,k,E,B,hcard,hE,hB,hA⟩ := image_lattice_factorization A
  obtain ⟨δ,hδ,hBminor,f,hf⟩ := integer_surj_full_minor_max B hB
  let G : Matrix (Fin s) (Fin s) ℤ := Matrix.of (fun i j=>B i (f j))
  have hG : G.det.natAbs=δ := hf
  have hG₀ : G.det≠0 := by omega
  let Asel : Matrix (Fin r) (Fin s) ℤ := Matrix.of (fun i j=>A i (f j))
  have hAsel : Asel=E*G := by
    ext i j
    have H := congrFun (congrFun hA i) (f j)
    simpa [Asel,G,Matrix.mul_apply] using H
  have hGq : (G.map (Int.castRingHom ℚ)).det≠0 := by
    have H : (G.map (Int.castRingHom ℚ)).det=(G.det:ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) G).symm
    rw [H]; exact_mod_cast hG₀
  have hSelInj : Function.Injective (Asel.map (Int.castRingHom ℚ)).mulVec := by
    intro u v h
    apply Matrix.mulVec_injective_of_det_ne_zero hGq
    apply rational_inj_of_integer_inj E hE
    rw [mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,← hAsel]
    exact h
  have hSelLI : LinearIndependent ℚ (fun j=>(D.map (Int.castRingHom ℚ)).col (f j).1) :=
    Matrix.mulVec_injective_iff.mp hSelInj
  obtain ⟨t,er,g,hfull⟩ := original_column_completion D hD (fun j=>(f j).1) hSelLI
  let E' : Matrix (Coord s t) (Fin s) ℤ := Matrix.of (fun i j=>E (er i) j)
  let C : Matrix (Coord s t) (Fin t) ℤ := Matrix.of (fun i j=>D (er i) (g j))
  let DA : Matrix (Coord s t) (Coord s t) ℤ :=
    Matrix.of (fun i j=>D (er i) (Sum.elim (fun j=>(f j).1) g j))
  have hDA : DA=boundaryCompletion (E'*G) C := by
    ext i j
    cases j with
    | inl j =>
      have H := congrFun (congrFun hA (er i)) (f j)
      simpa [DA,A,faceMatrix,boundaryCompletion,E',G,Matrix.mul_apply] using H
    | inr j=>rfl
  have hfull' : (boundaryCompletion (E'*G) C).det≠0 := by rw [← hDA]; exact hfull
  have hdet : (boundaryCompletion E' C).det≠0 := by
    intro hh
    have H := boundary_completion_determinant_product E' C G
    rw [hh,Int.natAbs_zero,zero_mul] at H
    exact hfull' (Int.natAbs_eq_zero.mp H)
  let ff : Fin r→I := (Sum.elim (fun j=>(f j).1) g)∘er.symm
  have hfinal : DA.det.natAbs≤Δ := by
    let M : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j=>D i (ff j))
    have H : DA=M.submatrix er er := by
      ext i j; simp [DA,M,ff]
    rw [H,Matrix.det_submatrix_equiv_self]
    exact hminor ff
  have hbudget : (boundaryCompletion E' C).det.natAbs*δ≤Δ := by
    rw [← hG,← boundary_completion_determinant_product,← hDA]
    exact hfinal
  have hA' : (E'*B)=Matrix.of (fun i j=>A (er i) j) := by
    ext i j
    have H := congrFun (congrFun hA (er i)) j
    simpa [E',Matrix.mul_apply] using H.symm
  have hx' : (E'*B).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(yr (er i):ℝ)) := by
    rw [hA']
    funext i
    exact congrFun hx (er i)
  obtain ⟨d,hd,hdδ,hperiod,htail⟩ := boundary_relative_face_period_farey E' C hdet B hcard hB
    δ Δ hδ hBminor hbudget (yr∘er) (fun j=>cap j.1) x hx' hpos
  have hdΔ : d≤Δ := by
    exact (show d≤d*δ by simpa using Nat.mul_le_mul_left d hδ).trans hdδ
  have hfacePeriod (m : ℤ) : SignedScale A yr m ↔ (d:ℤ)∣m := by
    rw [← hperiod m]
    constructor
    · rintro ⟨w,he⟩
      refine ⟨w,?_⟩
      rw [hA']
      funext i
      exact congrFun he (er i)
    · rintro ⟨w,he⟩
      refine ⟨w,?_⟩
      rw [hA'] at he
      funext i
      simpa [mulVec,dotProduct,A,yr] using congrFun he (er.symm i)
  refine ⟨d,hd,hdΔ,hfacePeriod,?_,?_⟩
  · intro m hm H
    obtain ⟨w,hw,he⟩ := (face_scaled_box_iff D y cap h m hm).mp H
    apply (hperiod m).mp
    refine ⟨w,?_⟩
    rw [hA']
    funext i
    exact congrFun he (er i)
  · intro q hq hf
    have hm : 0<(d:ℤ)*q := mul_pos (by exact_mod_cast hd) (by omega)
    obtain ⟨w,hw,he⟩ := htail q hq hf
    apply (face_scaled_box_iff D y cap h _ hm).mpr
    refine ⟨w,hw,?_⟩
    funext i
    rw [hA'] at he
    have H := congrFun he (er.symm i)
    simpa [mulVec,dotProduct,A,yr] using H


#print axioms boundary_relative_face_period_farey
#print axioms original_closed_box_period_farey
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPeriodFareyConductor

