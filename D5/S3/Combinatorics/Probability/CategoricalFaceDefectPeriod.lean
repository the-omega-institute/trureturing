/- GID: D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod
   mirror-E: none(waiver:actual-free-image-defect)
   anchors: []
   utility: none
   digest: Actual face defect rank and absence of signed period obstruction at zero excess. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
variable {I : Type*} [Fintype I] {r s : ℕ}

/-- Actual complement of the free coordinate face. -/
abbrev ForcedCols (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) :=
  {i : I // ¬FreeCoordinate D y cap i}

noncomputable instance forcedColsFintype (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) :
    Fintype (ForcedCols D y cap) := by classical exact Subtype.fintype _

/-- Combine the actual free image basis with every literal forced column. -/
def defectMatrix (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (E : Matrix (Fin r) (Fin s) ℤ) :
    Matrix (Fin r) (Fin s ⊕ ForcedCols D y cap) ℤ :=
  Matrix.of (fun i j=>Sum.elim (E i) (fun k=>D i k.1) j)

private theorem defectMatrix_split (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (E : Matrix (Fin r) (Fin s) ℤ) (u : Fin s→ℤ) (v : ForcedCols D y cap→ℤ) :
    defectMatrix D y cap E *ᵥ Sum.elim u v =
    E *ᵥ u + (Matrix.of (fun i (j : ForcedCols D y cap)=>D i j.1) : Matrix (Fin r) (ForcedCols D y cap) ℤ) *ᵥ v := by
  funext i
  simp [defectMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

private theorem actual_image_basis_rank
    {J : Type*} [Fintype J] (A : Matrix (Fin r) J ℤ)
    (E : Matrix (Fin r) (Fin s) ℤ) (G : Matrix (Fin s) J ℤ)
    (hE : Function.Injective E.mulVec) (hG : Function.Surjective G.mulVec)
    (hA : A=E*G) :
    Module.finrank ℤ A.mulVecLin.range=s := by
  have heq : A.mulVecLin.range=E.mulVecLin.range := by
    ext b
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨G *ᵥ z,?_⟩
      simpa only [Matrix.mulVecLin_apply,hA,Matrix.mulVec_mulVec] using hz
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz⟩ := hG w
      refine ⟨z,?_⟩
      simpa only [Matrix.mulVecLin_apply,hA,←Matrix.mulVec_mulVec,hz] using hw
  rw [heq]
  have h := (LinearEquiv.ofInjective E.mulVecLin hE).finrank_eq.symm
  simpa [Module.finrank_fintype_fun_eq_card] using h

/-- Compressing only free columns to their genuine integral image basis
does not remove any integer target from the original surjective row map. -/
theorem defectMatrix_surjective
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec)
    (E : Matrix (Fin r) (Fin s) ℤ) (G : Matrix (Fin s) (FaceCols D y cap) ℤ)
    (hA : faceMatrix D y cap=E*G) :
    Function.Surjective (defectMatrix D y cap E).mulVec := by
  classical
  intro b
  obtain ⟨z,hz⟩ := hD b
  refine ⟨Sum.elim (G *ᵥ (fun j=>z j.1)) (fun j=>z j.1),?_⟩
  rw [defectMatrix_split,Matrix.mulVec_mulVec,←hA]
  exact (mulVec_partition (FreeCoordinate D y cap) D z).symm.trans hz

/-- The actual free image rank plus the number of forced coordinates is
at least the rank of the original onto integer row map. At equality every
nonzero signed representable multiple already has a signed lift at scale1. -/
theorem actual_face_defect
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec) :
    let a := Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range
    let f := Fintype.card (ForcedCols D y cap)
    r≤a+f ∧ (r=a+f→∀ m : ℤ,m≠0→
      SignedScale (faceMatrix D y cap) (faceResidual D y cap) m →
      SignedScale (faceMatrix D y cap) (faceResidual D y cap) 1) := by
  classical
  obtain ⟨s,k,E,G,_,hE,hG,hA⟩ := image_lattice_factorization (faceMatrix D y cap)
  have hr := actual_image_basis_rank _ E G hE hG hA
  dsimp
  rw [hr]
  let P := defectMatrix D y cap E
  have hP := defectMatrix_surjective D y cap hD E G hA
  have hRange : P.mulVecLin.range=⊤ := LinearMap.range_eq_top.mpr hP
  have hRank := P.mulVecLin.finrank_range_add_finrank_ker
  rw [hRange,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hRank
  refine ⟨by omega,?_⟩
  intro he m hm hscale
  have hker : Module.finrank ℤ P.mulVecLin.ker=0 := by omega
  have hPinj : Function.Injective P.mulVec :=
    LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp (Module.finrank_zero_iff.mp hker))
  have H : SignedScale E (faceResidual D y cap) m := (signedScale_factor_iff E G hG _ m).mp (by rwa [←hA])
  obtain ⟨w,hw⟩ := H
  obtain ⟨v,hv⟩ := hP (faceResidual D y cap)
  have H' : (P *ᵥ Sum.elim w (0 : ForcedCols D y cap→ℤ))=P *ᵥ (m • v) := by
    change defectMatrix D y cap E *ᵥ Sum.elim w 0=_
    rw [defectMatrix_split,Matrix.mulVec_zero,add_zero,hw,Matrix.mulVec_smul,hv]
  have H'' := hPinj H'
  have hf (j : ForcedCols D y cap) : v (Sum.inr j)=0 := by
    have h := congrFun H'' (Sum.inr j)
    change (0:ℤ)=m*v (Sum.inr j) at h
    exact (Int.mul_eq_zero.mp h.symm).resolve_left hm
  have hV : v=Sum.elim (fun i=>v (Sum.inl i)) 0 := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact hf i
  have H1 : SignedScale E (faceResidual D y cap) 1 := by
    refine ⟨fun i=>v (Sum.inl i),?_⟩
    rw [hV] at hv
    change defectMatrix D y cap E *ᵥ Sum.elim (fun i=>v (Sum.inl i)) 0=_ at hv
    rw [defectMatrix_split,Matrix.mulVec_zero,add_zero] at hv
    simpa using hv
  rw [hA]
  exact (signedScale_factor_iff E G hG _ 1).mpr H1
/-- Actual nonempty closed box with no excess forced coordinate has no
signed period obstruction at any integral scale. -/
theorem actual_face_no_excess_all_signed
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec)
    (hF : ∃ x,BoxFibre D y cap x)
    (hdef : r=Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range+
      Fintype.card (ForcedCols D y cap)) :
    ∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m := by
  obtain ⟨B,hB,hminor,_⟩ := integer_surj_full_minor_max D hD
  obtain ⟨d,hd,_,hper,_,_⟩ := original_closed_box_period_conductor D hD B hB hminor y cap hF
  have H : SignedScale (faceMatrix D y cap) (faceResidual D y cap) (d:ℤ) :=
    (hper _).mpr (dvd_refl _)
  have H1 := (actual_face_defect D y cap hD).2 hdef (d:ℤ) (by omega) H
  intro m
  simpa using signedScale_mul _ _ H1 m

/-- A genuine nontrivial exact period requires strictly more forced
coordinates than missing free-image rank. -/
theorem actual_nontrivial_period_forced_excess
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec) (d : ℕ) (hd : 1<d)
    (hper : ∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) :
    r+1≤Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range+
      Fintype.card (ForcedCols D y cap) := by
  have H := actual_face_defect D y cap hD
  have H0 := H.1
  by_contra! h
  have he : r=Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range+
      Fintype.card (ForcedCols D y cap) := by omega
  have Hs := (hper (d:ℤ)).2 (dvd_refl _)
  have Hd := (hper 1).1 (H.2 he (d:ℤ) (by omega) Hs)
  have Hd' : d∣1 := by exact_mod_cast Hd
  have hle := Nat.le_of_dvd (by decide : 0<1) Hd'
  omega
end D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
