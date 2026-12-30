/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect
   mirror-E: none(waiver:actual-prime-face-defect)
   anchors: []
   utility: none
   digest: Prime reduction of the actual free coordinate image bounds the forced-coordinate excess and literal full-minor divisibility. -/
import D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
import Mathlib.Algebra.Field.ZMod
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFacePrimeDefect
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
variable {I : Type*} [Fintype I] {r : ℕ}

/-- Dimension of the actual free-column image after reduction modulo a prime. -/
def faceModRank (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank (ZMod p) ((faceMatrix D y cap).map (Int.castRingHom (ZMod p))).mulVecLin.range

private theorem cast_surj {J : Type*} [Fintype J] (D : Matrix (Fin r) J ℤ)
    (p : ℕ) (hD : Function.Surjective D.mulVec) :
    Function.Surjective (D.map (Int.castRingHom (ZMod p))).mulVec := by
  classical
  intro b
  choose a ha using fun i : Fin r=>ZMod.intCast_surjective (b i)
  obtain ⟨z,hz⟩ := hD a
  refine ⟨fun j=>(z j:ZMod p),?_⟩
  funext i
  have H := congrArg (fun v : ℤ=>(v:ZMod p)) (congrFun hz i)
  simpa [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,ha] using H

private theorem split_rank {J : Type*} [Fintype J] (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin r) J (ZMod p)) (hM : Function.Surjective M.mulVec)
    (P : J→Prop) [DecidablePred P] :
    r≤Module.finrank (ZMod p) (Matrix.of (fun i (j : {j : J // P j})=>M i j.1) :
      Matrix (Fin r) {j : J // P j} (ZMod p)).mulVecLin.range+
      Fintype.card {j : J // ¬P j} := by
  classical
  let A : Matrix (Fin r) {j : J // P j} (ZMod p) := Matrix.of (fun i j=>M i j.1)
  let C : Matrix (Fin r) {j : J // ¬P j} (ZMod p) := Matrix.of (fun i j=>M i j.1)
  have H : Function.Surjective (A.mulVecLin.coprod C.mulVecLin) := by
    intro b
    obtain ⟨z,hz⟩ := hM b
    refine ⟨(fun i=>z i.1,fun j=>z j.1),?_⟩
    change A *ᵥ (fun i=>z i.1)+C *ᵥ (fun j=>z j.1)=b
    exact (mulVec_partition P M z).symm.trans hz
  have Htop := LinearMap.range_eq_top.mpr H
  rw [LinearMap.range_coprod] at Htop
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range C.mulVecLin.range
  rw [Htop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hrank
  have hc := C.mulVecLin.finrank_range_le
  rw [Module.finrank_fintype_fun_eq_card] at hc
  change r≤Module.finrank (ZMod p) A.mulVecLin.range+Fintype.card _
  omega

/-- The actual forced columns must generate every missing prime-reduced image direction. -/
theorem actual_face_prime_forced_bound
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (p : ℕ) [Fact p.Prime]
    (hD : Function.Surjective D.mulVec) :
    r≤faceModRank D y cap p+Fintype.card (ForcedCols D y cap) := by
  classical
  exact split_rank p (D.map (Int.castRingHom (ZMod p))) (cast_surj D p hD)
    (FreeCoordinate D y cap)

/-- Reduction modulo a prime cannot increase the rank of the actual integral free image. -/
theorem actual_face_mod_rank_le_integral
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (p : ℕ) [Fact p.Prime] :
    faceModRank D y cap p≤Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range := by
  classical
  obtain ⟨s,k,E,G,_,hE,hG,hA⟩ := image_lattice_factorization (faceMatrix D y cap)
  have heq : (faceMatrix D y cap).mulVecLin.range=E.mulVecLin.range := by
    ext b
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨G *ᵥ z,by simpa only [Matrix.mulVecLin_apply,hA,Matrix.mulVec_mulVec] using hz⟩
    · rintro ⟨v,hv⟩
      obtain ⟨z,hz⟩ := hG v
      exact ⟨z,by simpa only [Matrix.mulVecLin_apply,hA,←Matrix.mulVec_mulVec,hz] using hv⟩
  have hs : Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=s := by
    rw [heq]
    have H := (LinearEquiv.ofInjective E.mulVecLin hE).finrank_eq.symm
    simpa [Module.finrank_fintype_fun_eq_card] using H
  rw [hs]
  unfold faceModRank
  rw [hA,Matrix.map_mul,Matrix.mulVecLin_mul]
  have H := Submodule.finrank_mono (LinearMap.range_comp_le_range
    (G.map (Int.castRingHom (ZMod p))).mulVecLin (E.map (Int.castRingHom (ZMod p))).mulVecLin)
  have H' := (E.map (Int.castRingHom (ZMod p))).mulVecLin.finrank_range_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at H'
  exact H.trans H'

/-- The free rank lost modulo a prime is bounded by the actual forced-coordinate excess. -/
theorem actual_face_prime_excess
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (p : ℕ) [Fact p.Prime]
    (hD : Function.Surjective D.mulVec) :
    let s := Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range
    let f := Fintype.card (ForcedCols D y cap)
    (s-faceModRank D y cap p)≤s+f-r := by
  have h := actual_face_prime_forced_bound D y cap p hD
  have h' := actual_face_mod_rank_le_integral D y cap p
  dsimp
  omega


/-- Every full panel with determinant a unit modulo a prime must use at
least the prime-rank deficiency many actual forced columns. -/
theorem actual_prime_unit_minor_forced_count
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (p : ℕ) [Fact p.Prime]
    (pick : Fin r→I)
    (hunit : ¬(p:ℤ)∣(Matrix.of (fun i j=>D i (pick j)) : Matrix (Fin r) (Fin r) ℤ).det) :
    let _ := Classical.decPred (fun j : Fin r=>FreeCoordinate D y cap (pick j))
    r≤faceModRank D y cap p+Fintype.card {j : Fin r // ¬FreeCoordinate D y cap (pick j)} := by
  classical
  let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j=>D i (pick j))
  let M := C.map (Int.castRingHom (ZMod p))
  have hdet : M.det≠0 := by
    change (C.map (Int.castRingHom (ZMod p))).det≠0
    have hm : (C.map (Int.castRingHom (ZMod p))).det=(C.det:ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) C).symm
    rw [hm]
    exact fun h=>hunit ((ZMod.intCast_zmod_eq_zero_iff_dvd C.det p).mp h)
  have hM : Function.Surjective M.mulVec := by
    intro z
    refine ⟨M⁻¹ *ᵥ z,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
  let P : Fin r→Prop := fun j=>FreeCoordinate D y cap (pick j)
  let A : Matrix (Fin r) {j : Fin r // P j} (ZMod p) := Matrix.of (fun i j=>M i j.1)
  have hsplit := split_rank p M hM P
  change r≤Module.finrank (ZMod p) A.mulVecLin.range+Fintype.card {j : Fin r // ¬P j} at hsplit
  let F := (faceMatrix D y cap).map (Int.castRingHom (ZMod p))
  let K : Matrix (FaceCols D y cap) {j : Fin r // P j} (ZMod p) :=
    Matrix.of (fun i j=>if i.1=pick j.1 then 1 else 0)
  have hfac : A=F*K := by
    ext i j
    change (D i (pick j.1):ZMod p)=∑ k : FaceCols D y cap,(D i k.1:ZMod p)*(if k.1=pick j.1 then 1 else 0)
    rw [Finset.sum_eq_single (⟨pick j.1,j.2⟩ : FaceCols D y cap)]
    · simp
    · intro b _ hb
      have hn : b.1≠pick j.1 := fun h=>hb (Subtype.ext h)
      simp [hn]
    · simp
  have hle : Module.finrank (ZMod p) A.mulVecLin.range≤faceModRank D y cap p := by
    rw [hfac,Matrix.mulVecLin_mul]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range K.mulVecLin F.mulVecLin)
  have Hfinal : r≤faceModRank D y cap p+Fintype.card {j : Fin r // ¬P j} := by omega
  dsimp only
  exact Hfinal


/-- Every prime has an actual original full panel with determinant not
divisible by that prime, because the original integer map is onto. -/
theorem actual_prime_unit_minor_exists
    (D : Matrix (Fin r) I ℤ) (p : ℕ) [Fact p.Prime]
    (hD : Function.Surjective D.mulVec) :
    ∃ pick : Fin r→I,¬(p:ℤ)∣(Matrix.of (fun i j=>D i (pick j)) : Matrix (Fin r) (Fin r) ℤ).det := by
  classical
  let M := D.map (Int.castRingHom (ZMod p))
  let V := Set.range M.col
  have hs : LinearIndepOn (ZMod p) id (∅ : Set (Fin r→ZMod p)) := linearIndepOn_empty _ _
  have hv : (∅ : Set (Fin r→ZMod p))⊆V := Set.empty_subset _
  have hspan : ⊤≤Submodule.span (ZMod p) V := by
    change ⊤≤Submodule.span (ZMod p) (Set.range M.col)
    rw [←Matrix.range_mulVecLin]
    exact le_of_eq (LinearMap.range_eq_top.mpr (cast_surj D p hD)).symm
  let K := hs.extend hv
  let B := Module.Basis.extendLe hs hv hspan
  have hKV : K⊆V := hs.extend_subset hv
  let : Fintype K := ((Set.finite_range M.col).subset hKV).fintype
  have hK : Fintype.card K=r := by rw [←Module.finrank_eq_card_basis B,Module.finrank_fin_fun]
  let ek : Fin r≃K := (Fintype.equivFinOfCardEq hK).symm
  have hchoose (j : Fin r) : ∃ i : I,M.col i=B (ek j) := by
    rw [Module.Basis.extendLe_apply_self]
    exact hKV (ek j).2
  choose pick hp using hchoose
  let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j=>D i (pick j))
  let C' := C.map (Int.castRingHom (ZMod p))
  let B' := B.reindex ek.symm
  have hcols : (⇑B')=C'.col := by
    funext j i
    simp only [B',Module.Basis.reindex_apply,Equiv.symm_symm]
    exact (congrFun (hp j) i).symm
  have hLI := B'.linearIndependent
  rw [hcols] at hLI
  have hinj := Matrix.mulVec_injective_iff.mpr hLI
  have hdet : C'.det≠0 := ((Matrix.isUnit_iff_isUnit_det C').mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  refine ⟨pick,?_⟩
  intro hh
  have H : C'.det=(C.det:ZMod p) := (RingHom.map_det (Int.castRingHom (ZMod p)) C).symm
  exact hdet (H.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd C.det p).mpr hh))

/-- Too few actual forced columns in an original full panel forces its
determinant divisible by the given prime. -/
theorem actual_prime_small_forced_minor_dvd
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (p : ℕ) [Fact p.Prime]
    (pick : Fin r→I) :
    let _ := Classical.decPred (fun j : Fin r=>FreeCoordinate D y cap (pick j))
    faceModRank D y cap p+Fintype.card {j : Fin r // ¬FreeCoordinate D y cap (pick j)}<r →
      (p:ℤ)∣(Matrix.of (fun i j=>D i (pick j)) : Matrix (Fin r) (Fin r) ℤ).det := by
  intro _ h
  by_contra hn
  exact (not_lt_of_ge (actual_prime_unit_minor_forced_count D y cap p pick hn)) h

#print axioms actual_face_prime_forced_bound
#print axioms actual_face_mod_rank_le_integral
#print axioms actual_face_prime_excess
#print axioms actual_prime_unit_minor_forced_count
#print axioms actual_prime_unit_minor_exists
#print axioms actual_prime_small_forced_minor_dvd
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFacePrimeDefect
