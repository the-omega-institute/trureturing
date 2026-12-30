/- GID: D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalBoundaryComplement
   mirror-E: none(waiver:actual-column-complement)
   anchors: []
   utility: none
   digest: Actual free image basis and complementary original column selection. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
import D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
variable {I : Type*} [Fintype I] {r s : ℕ}

/-- Surjectivity over the integer target lattice implies rational
surjectivity, by taking the same signed integral preimages of all
standard basis vectors and extending coefficients linearly. -/
theorem rational_surj_of_integer_surj (D : Matrix (Fin r) I ℤ)
    (hD : Function.Surjective D.mulVec) :
    Function.Surjective (D.map (Int.castRingHom ℚ)).mulVec := by
  classical
  let M := D.map (Int.castRingHom ℚ)
  let L := M.mulVecLin
  choose z hz using fun i : Fin r=>hD (Pi.single i (1:ℤ))
  have hZ (i : Fin r) : L (fun j=>(z i j:ℚ))=Pi.single i (1:ℚ) := by
    funext j
    have H := congrFun (hz i) j
    change (∑ k,(D j k:ℚ)*(z i k:ℚ))=_
    by_cases h : j=i <;> simp [Pi.single_apply,h] at H ⊢ <;> exact_mod_cast H
  intro y
  let w : I→ℚ := ∑ i,y i • (fun j=>(z i j:ℚ))
  refine ⟨w,?_⟩
  change L w=y
  unfold w
  rw [map_sum]
  simp_rw [map_smul,hZ]
  funext i
  simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']

/-- Integer injectivity of a column matrix persists over the rational
fraction field, using the integral independence of its literal columns. -/
theorem rational_inj_of_integer_inj {J : Type*} [Fintype J]
    (E : Matrix (Fin r) J ℤ) (hE : Function.Injective E.mulVec) :
    Function.Injective (E.map (Int.castRingHom ℚ)).mulVec := by
  let M := E.map (Int.castRingHom ℚ)
  let f : (Fin r→ℤ)→ₗ[ℤ](Fin r→ℚ) :=
    { toFun := fun x i=>(x i:ℚ)
      map_add' := by intros; funext i; simp
      map_smul' := by intros; funext i; simp [zsmul_eq_mul] }
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have H := congrFun h i
    change (x i:ℚ)=(y i:ℚ) at H
    exact_mod_cast H
  have hLI : LinearIndependent ℤ E.col := Matrix.mulVec_injective_iff.mp hE
  have hLQ : LinearIndependent ℤ M.col := by
    have H := hLI.map' f (LinearMap.ker_eq_bot.mpr hf)
    exact H
  exact Matrix.mulVec_injective_iff.mpr ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hLQ)

/-- Any independent selected original columns extend to a full panel of
literal original columns, by choosing a basis of the rational column span
containing that exact selected set. -/
theorem original_column_completion (D : Matrix (Fin r) I ℤ)
    (hD : Function.Surjective D.mulVec) (f : Fin s→I)
    (hf : LinearIndependent ℚ (fun j=>(D.map (Int.castRingHom ℚ)).col (f j))) :
    ∃ (t : ℕ) (er : Coord s t≃Fin r) (g : Fin t→I),
      (Matrix.of (fun i j=>D (er i) (Sum.elim f g j)) : Matrix (Coord s t) (Coord s t) ℤ).det≠0 := by
  classical
  let M := D.map (Int.castRingHom ℚ)
  let W : Set (Fin r→ℚ) := Set.range fun j=>M.col (f j)
  let V : Set (Fin r→ℚ) := Set.range M.col
  have hs : LinearIndepOn ℚ id W := hf.linearIndepOn_id
  have hWV : W⊆V := by rintro _ ⟨i,rfl⟩; exact ⟨f i,rfl⟩
  have hspan : ⊤≤Submodule.span ℚ V := by
    have h := rational_surj_of_integer_surj D hD
    rw [← Matrix.range_mulVecLin]
    exact le_of_eq (LinearMap.range_eq_top.mpr h).symm
  let K := hs.extend hWV
  let B := Module.Basis.extendLe hs hWV hspan
  have hb_apply (j : K) : B j=j.1 := Module.Basis.extendLe_apply_self hs hWV hspan j
  have hKV : K⊆V := hs.extend_subset hWV
  letI : Fintype K := ((Set.finite_range M.col).subset hKV).fintype
  have hK : Fintype.card K=r := by
    rw [← Module.finrank_eq_card_basis B,Module.finrank_fin_fun]
  let F : Fin s→K := fun i=>⟨M.col (f i),hs.subset_extend hWV ⟨i,rfl⟩⟩
  have hF : Function.Injective F := fun i j h=>hf.injective (congrArg Subtype.val h)
  let t := r-s
  have hsR : s≤r := by
    have H := Fintype.card_le_of_injective F hF
    rw [Fintype.card_fin,hK] at H
    exact H
  have hcard : Fintype.card K=s+t := by rw [hK]; dsimp [t]; omega
  let T := Set.range F
  let ef : Fin s≃T := Equiv.ofInjective F hF
  letI : Fintype T := Fintype.ofFinite _
  letI : Fintype (Tᶜ : Set K) := Fintype.ofFinite _
  have hT : Fintype.card T=s := by rw [← Fintype.card_congr ef,Fintype.card_fin]
  have HH := Fintype.card_congr (Equiv.Set.sumCompl T)
  have hc : Fintype.card (Tᶜ : Set K)=t := by rw [Fintype.card_sum,hT,hcard] at HH; omega
  let ec : Fin t≃(Tᶜ : Set K) := (Fintype.equivFinOfCardEq hc).symm
  let ek : Coord s t≃K := (ef.sumCongr ec).trans (Equiv.Set.sumCompl T)
  have hek (i : Fin s) : ek (Sum.inl i)=F i := rfl
  let er : Coord s t≃Fin r := Fintype.equivOfCardEq (by simpa using hcard.symm.trans hK)
  have hG (j : Fin t) : ∃ i : I,M.col i=B (ek (Sum.inr j)) := by
    rw [hb_apply]
    exact hKV (ek (Sum.inr j)).2
  choose g hg using hG
  let A : Matrix (Coord s t) (Coord s t) ℤ := Matrix.of (fun i j=>D (er i) (Sum.elim f g j))
  let A' := A.map (Int.castRingHom ℚ)
  let L : (Fin r→ℚ)→ₗ[ℚ](Coord s t→ℚ) :=
    { toFun := fun x=>x∘er
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Function.Injective L := by
    intro x y h
    funext i
    have H := congrFun h (er.symm i)
    simpa [L] using H
  let B' := B.reindex ek.symm
  have hLI := B'.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL)
  have hcols : L∘B'=A'.col := by
    funext j i
    simp only [Function.comp_apply,B',Module.Basis.reindex_apply,Equiv.symm_symm]
    cases j with
    | inl j =>
      change (B (ek (Sum.inl j))) (er i)=(M (er i) (f j))
      rw [hek,hb_apply]
      rfl
    | inr j =>
      change (B (ek (Sum.inr j))) (er i)=(M (er i) (g j))
      exact (congrFun (hg j) (er i)).symm
  rw [hcols] at hLI
  have hinj := Matrix.mulVec_injective_iff.mpr hLI
  have hdet : A'.det≠0 := ((Matrix.isUnit_iff_isUnit_det A').mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  have hA : A.det≠0 := by
    intro h
    apply hdet
    have H : A'.det=(A.det:ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [H,h,Int.cast_zero]
  exact ⟨t,er,g,hA⟩

/-- A surjective integer row map has a nonzero full row minor. -/
theorem integer_surj_has_full_minor (D : Matrix (Fin r) I ℤ) (hD : Function.Surjective D.mulVec) :
    ∃ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det≠0 := by
  let f : Fin 0→I := Fin.elim0
  have hLI : LinearIndependent ℚ (fun j=>(D.map (Int.castRingHom ℚ)).col (f j)) := linearIndependent_empty_type
  obtain ⟨t,e,g,hd⟩ := original_column_completion D hD f hLI
  let F : Fin r→I := (Sum.elim f g)∘e.symm
  refine ⟨F,?_⟩
  intro h
  apply hd
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j=>D i (F j))
  have H : A.submatrix e e=Matrix.of (fun i j=>D (e i) (Sum.elim f g j)) := by
    ext i j; simp [A,F]
  rw [← H,Matrix.det_submatrix_equiv_self,h]

/-- Choose a genuine integral basis for the image of an arbitrary matrix,
and express the actual original matrix as a product E B with B onto its
own lattice and E injective. -/
theorem image_lattice_factorization (A : Matrix (Fin r) I ℤ) :
    ∃ (s k : ℕ) (E : Matrix (Fin r) (Fin s) ℤ) (B : Matrix (Fin s) I ℤ),
      Fintype.card I=s+k ∧ Function.Injective E.mulVec ∧ Function.Surjective B.mulVec ∧ A=E*B := by
  classical
  let F := A.mulVecLin
  let s := Module.finrank ℤ F.range
  let k := Module.finrank ℤ F.ker
  have hcard : Fintype.card I=s+k := by
    have H := F.finrank_range_add_finrank_ker
    simpa [s,k,Module.finrank_fintype_fun_eq_card] using H.symm
  let C := (Module.Free.chooseBasis ℤ F.range).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ F.range).symm.trans (show Module.finrank ℤ F.range=s from rfl)))
  let L := F.range.subtype.comp C.equivFun.symm.toLinearMap
  let T := C.equivFun.toLinearMap.comp F.rangeRestrict
  let E := LinearMap.toMatrix' L
  let B := LinearMap.toMatrix' T
  have hE : Function.Injective E.mulVec := by
    intro x y h
    simp only [E,LinearMap.toMatrix'_mulVec] at h
    exact C.equivFun.symm.injective (Subtype.ext h)
  have hB : Function.Surjective B.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := F.surjective_rangeRestrict (C.equivFun.symm y)
    refine ⟨x,?_⟩
    simp only [B,LinearMap.toMatrix'_mulVec,T,LinearMap.comp_apply,hx]
    exact C.equivFun.apply_symm_apply y
  have hA : A=E*B := by
    ext i j
    have H (z : I→ℤ) : A *ᵥ z=(E*B) *ᵥ z := by
      rw [← mulVec_mulVec]
      simp only [E,B,LinearMap.toMatrix'_mulVec,L,T,LinearMap.comp_apply]
      change A *ᵥ z=F.range.subtype (C.equivFun.symm (C.equivFun (F.rangeRestrict z)))
      rw [C.equivFun.symm_apply_apply]
      rfl
    have HH := congrFun (H (Pi.single j (1:ℤ))) i
    simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using HH
  exact ⟨s,k,E,B,hcard,hE,hB,hA⟩


open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor

/-- Actual maximum nonzero full minor of the integral surjective free
matrix, not an asserted determinant cap. -/
theorem integer_surj_full_minor_max (B : Matrix (Fin s) I ℤ) (hB : Function.Surjective B.mulVec) :
    ∃ δ : ℕ,1≤δ ∧
      (∀ f : Fin s→I,(Matrix.of (fun i j=>B i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs≤δ) ∧
      (∃ f : Fin s→I,(Matrix.of (fun i j=>B i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs=δ) := by
  classical
  obtain ⟨f,hf⟩ := integer_surj_has_full_minor B hB
  let w : (Fin s→I)→ℕ := fun g=>(Matrix.of (fun i j=>B i (g j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs
  let δ := Finset.univ.sup w
  have hδ : ∀ g,w g≤δ := fun g=>Finset.le_sup (Finset.mem_univ g)
  have hf₀ : 0<w f := by dsimp [w]; omega
  obtain ⟨g,_,hg⟩ := (Finset.univ : Finset (Fin s→I)).exists_mem_eq_sup ⟨f,Finset.mem_univ f⟩ w
  exact ⟨δ,by have H := hδ f; omega, hδ,⟨g,hg.symm⟩⟩

/-- Complete original closed-box determinant-period conductor of manuscript
“Sharp boundary scale conductor for intrinsic integer boxes, including
literal categorical cactus carriers”, DAG_BOUNDARY_SCALE_SHARP.md,
blob b890791a5d4d00434bfd409146262ebb3edcf174,
commit 23771bd61a1501a07417b6b58fd2fbfa4206306d. The
minimal coordinate face, free-image basis, exact maximal face minor,
nonsingular complementary original columns and period are all constructed
from the original literal matrix and nonempty real box fibre. -/
theorem original_closed_box_period_conductor
    (D : Matrix (Fin r) I ℤ) (hD : Function.Surjective D.mulVec)
    (Δ : ℕ) (hΔ : 1≤Δ)
    (hminor : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : I→ℤ) (h : ∃ x,BoxFibre D y cap x) :
    ∃ d : ℕ,0<d ∧ d≤Δ ∧
      (∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) ∧
      (∀ m : ℤ,0<m→(∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤m*cap i) ∧ D *ᵥ z=m • y)→(d:ℤ)∣m) ∧
      (∀ q : ℤ,positiveConductor (Δ/d)≤q→
        ∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤((d:ℤ)*q)*cap i) ∧ D *ᵥ z=((d:ℤ)*q) • y) := by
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
  obtain ⟨d,hd,hdδ,hperiod,htail⟩ := boundary_relative_face_period_conductor E' C hdet B hcard hB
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
  · intro q hq
    have hq1 : 1≤q := (le_max_left _ _).trans hq
    have hm : 0<(d:ℤ)*q := mul_pos (by exact_mod_cast hd) (by omega)
    obtain ⟨w,hw,he⟩ := htail q hq
    apply (face_scaled_box_iff D y cap h _ hm).mpr
    refine ⟨w,hw,?_⟩
    funext i
    rw [hA'] at he
    have H := congrFun he (er.symm i)
    simpa [mulVec,dotProduct,A,yr] using H

#print axioms integer_surj_full_minor_max
#print axioms original_closed_box_period_conductor
#print axioms rational_surj_of_integer_surj
#print axioms rational_inj_of_integer_inj
#print axioms original_column_completion
#print axioms integer_surj_has_full_minor
#print axioms image_lattice_factorization
end D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
