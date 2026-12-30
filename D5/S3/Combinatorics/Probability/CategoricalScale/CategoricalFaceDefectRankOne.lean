/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne
   mirror-E: none(waiver:actual-minor-period-compatibility)
   anchors: []
   utility: none
   digest: Rank-one actual free-image period divides each free column and constrains every positive full minor at one excess forced coordinate. -/
import D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFaceDefectRankOne
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
variable {I : Type*} [Fintype I] {r : ℕ}

/-- When the free image has rank one, every free column is divisible
coordinatewise by its actual residual period. -/
theorem rank_one_period_divides_free_entries
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (d : ℕ) (hd : 0<d)
    (hRank : Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=1)
    (hper : ∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) :
    ∀ j : FaceCols D y cap,∀ i,(d:ℤ)∣D i j.1 := by
  classical
  obtain ⟨s,k,E,G,_,hE,hG,hA⟩ := image_lattice_factorization (faceMatrix D y cap)
  have hs : s=1 := by
    have heq : (faceMatrix D y cap).mulVecLin.range=E.mulVecLin.range := by
      ext b
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨G *ᵥ z,by simpa only [Matrix.mulVecLin_apply,hA,Matrix.mulVec_mulVec] using hz⟩
      · rintro ⟨v,hv⟩
        obtain ⟨z,hz⟩ := hG v
        exact ⟨z,by simpa only [Matrix.mulVecLin_apply,hA,←Matrix.mulVec_mulVec,hz] using hv⟩
    have h := (LinearEquiv.ofInjective E.mulVecLin hE).finrank_eq
    rw [←heq,hRank] at h
    simpa [Module.finrank_fintype_fun_eq_card] using h
  subst s
  let b := faceResidual D y cap
  have hp (m : ℤ) : SignedScale E b m ↔ (d:ℤ)∣m := by
    rw [←signedScale_factor_iff E G hG,←hA]
    exact hper m
  obtain ⟨w,hw⟩ := (hp d).mpr (dvd_refl _)
  have he (i : Fin r) : E i 0 * w 0=(d:ℤ)*b i := by
    have H := congrFun hw i
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_one,Pi.smul_apply,zsmul_eq_mul] using H
  have hdiv (i : Fin r) : (d:ℤ)∣E i 0 := by
    apply (hp (E i 0)).mp
    refine ⟨fun _=>b i,?_⟩
    funext a
    simp [Matrix.mulVec,dotProduct,Pi.smul_apply]
    have H1 := he i
    have H2 := he a
    have H : (d:ℤ)*(E a 0*b i-E i 0*b a)=0 := by
      linear_combination -(E a 0)*H1+(E i 0)*H2
    have Hd : (d:ℤ)≠0 := by omega
    have H' := (Int.mul_eq_zero.mp H).resolve_left Hd
    linarith
  intro j i
  have H := congrFun (congrFun hA i) j
  change D i j.1=(E*G) i j at H
  rw [H]
  simp [Matrix.mul_apply]
  exact dvd_mul_of_dvd_left (hdiv i) _

private theorem square_surj_det_unit {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) (ZMod d)) (hC : Function.Surjective C.mulVec) :
    IsUnit C.det := by
  classical
  choose v hv using fun j : Fin n=>hC (Pi.single j (1:ZMod d))
  let R : Matrix (Fin n) (Fin n) (ZMod d) := Matrix.of (fun i j=>v j i)
  have h : C*R=1 := by
    ext i j
    have H := congrFun (hv j) i
    simpa [R,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.one_apply,Pi.single_apply] using H
  have H := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at H
  exact IsUnit.of_mul_eq_one _ H

/-- With exactly r forced coordinates, an actual full panel of maximum
absolute minor either contains a free column or is the whole forced
panel. Reduction modulo the signed period proves the dichotomy. -/
theorem rank_one_exact_cap_period_compatibility
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ) (d B : ℕ)
    (hd : 0<d) (hB : 0<B) (hD : Function.Surjective D.mulVec)
    (hRank : Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=1)
    (hForced : Fintype.card (ForcedCols D y cap)=r)
    (hper : ∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m)
    (hatt : ∃ p : Fin r→I,(Matrix.of (fun i j=>D i (p j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs=B) :
    d∣B ∨ Nat.Coprime d B := by
  classical
  have hdFree := rank_one_period_divides_free_entries D y cap d hd hRank hper
  obtain ⟨p,hp⟩ := hatt
  let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j=>D i (p j))
  have hC : C.det.natAbs=B := hp
  have hC0 : C.det≠0 := by omega
  by_cases hf : ∃ j,FreeCoordinate D y cap (p j)
  · left
    obtain ⟨j,hj⟩ := hf
    have hzero : ∀ i,(C.map (Int.castRingHom (ZMod d))) i j=0 := fun i=>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (hdFree ⟨p j,hj⟩ i)
    have hdet : (C.map (Int.castRingHom (ZMod d))).det=0 := by
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero
      intro σ _
      rw [show (∏ i,(C.map (Int.castRingHom (ZMod d))) (σ i) i)=0 from
        Finset.prod_eq_zero (Finset.mem_univ j) (hzero (σ j))]
      simp
    have hmap : (C.map (Int.castRingHom (ZMod d))).det=(C.det:ZMod d) :=
      (RingHom.map_det (Int.castRingHom (ZMod d)) C).symm
    rw [hmap] at hdet
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd C.det d).mp hdet
    rw [←hC]
    exact Int.natAbs_dvd_natAbs.mpr H
  · right
    push Not at hf
    let q : Fin r→ForcedCols D y cap := fun j=>⟨p j,hf j⟩
    have hpInj : Function.Injective p := by
      intro i j h
      by_contra hh
      apply hC0
      exact Matrix.det_zero_of_column_eq hh (fun k=>by simp [C,h])
    have hqInj : Function.Injective q := fun i j h=>hpInj (congrArg Subtype.val h)
    let e : Fin r≃ForcedCols D y cap := Equiv.ofBijective q
      ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hqInj,by simpa using hForced.symm⟩)
    let C' := C.map (Int.castRingHom (ZMod d))
    have hs : Function.Surjective C'.mulVec := by
      intro b
      choose a ha using fun i : Fin r=> ZMod.intCast_surjective (b i)
      obtain ⟨z,hz⟩ := hD a
      refine ⟨fun j=>(z (p j):ZMod d),?_⟩
      funext i
      have H := congrFun hz i
      have H' := congrArg (fun v : ℤ=>(v:ZMod d)) H
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,ha] at H'
      change (∑ j,(D i (p j):ZMod d)*(z (p j):ZMod d))=b i
      rw [←H']
      have hpart := Fintype.sum_subtype_add_sum_subtype (FreeCoordinate D y cap)
        (fun j=>(D i j:ZMod d)*(z j:ZMod d))
      rw [←hpart]
      have hvan : (∑ j : FaceCols D y cap,(D i j.1:ZMod d)*(z j.1:ZMod d))=0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (hdFree j i),zero_mul]
      rw [hvan,zero_add]
      exact e.sum_comp (fun j=>(D i j.1:ZMod d)*(z j.1:ZMod d))
    have hu := square_surj_det_unit C' hs
    have hu' : IsUnit (C.det:ZMod d) := by
      have hmap : C'.det=(C.det:ZMod d) := (RingHom.map_det (Int.castRingHom (ZMod d)) C).symm
      rwa [←hmap]
    have huAbs : IsUnit (C.det.natAbs:ZMod d) := by
      by_cases H : 0≤C.det
      · rw [←Int.cast_natCast]
        rw [Int.natAbs_of_nonneg H]
        exact hu'
      · have HH : (C.det.natAbs:ℤ)= -C.det := by omega
        rw [←Int.cast_natCast]
        rw [HH,Int.cast_neg]
        exact hu'.neg
    rw [hC] at huAbs
    exact ((ZMod.isUnit_iff_coprime B d).mp huAbs).symm
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFaceDefectRankOne
