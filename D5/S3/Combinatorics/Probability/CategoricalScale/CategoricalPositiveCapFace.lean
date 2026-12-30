/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace
   mirror-E: none(waiver:actual-positive-cap-free-span)
   anchors: []
   utility: none
   digest: Full actual free-image rank is equivalent to absence of forced coordinates in nonempty positive-cap intrinsic boxes. -/
import D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPositiveCapFace
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalFaceDefectPeriod
variable {I : Type*} [Fintype I] {r : ℕ}

/-- If the actual free columns span the entire real row space, no
positive-cap coordinate can be forced to an endpoint. -/
theorem actual_full_real_free_span_all_free
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hc : ∀ i,0<cap i) (hF : ∃ x,BoxFibre D y cap x)
    (hA : Function.Surjective ((faceMatrix D y cap).map (Int.castRingHom ℝ)).mulVec) :
    ∀ i,FreeCoordinate D y cap i := by
  classical
  intro i
  by_contra hi
  obtain ⟨x,hx,hxstrict⟩ := strict_free_coordinate_witness D y cap hF
  have hiend : x i=0 ∨ x i=(cap i:ℝ) := by
    rw [faceBase_fixed D y cap x hx i hi]
    by_cases hh : ∃ z,BoxFibre D y cap z ∧ 0<z i <;> simp [faceBase,hi,hh]
  let sig : ℝ := if x i=0 then 1 else -1
  let C : Matrix (Fin r) (ForcedCols D y cap) ℝ := Matrix.of (fun j k=>(D j k.1:ℝ))
  let b : ForcedCols D y cap→ℝ := Pi.single ⟨i,hi⟩ sig
  obtain ⟨u,hu⟩ := hA (-(C *ᵥ b))
  let v : I→ℝ := fun j=>if hj : FreeCoordinate D y cap j then u ⟨j,hj⟩ else b ⟨j,hj⟩
  have hvf (j : FaceCols D y cap) : v j.1=u j := by simp [v,j.2]
  have hvb (j : ForcedCols D y cap) : v j.1=b j := by simp [v,j.2]
  let M := D.map (Int.castRingHom ℝ)
  have hv : M *ᵥ v=0 := by
    have H := mulVec_partition (FreeCoordinate D y cap) M v
    change M *ᵥ v=((faceMatrix D y cap).map (Int.castRingHom ℝ)) *ᵥ (fun j=>v j.1)+C *ᵥ (fun j=>v j.1) at H
    rw [H,show (fun j : FaceCols D y cap=>v j.1)=u from funext hvf,
      show (fun j : ForcedCols D y cap=>v j.1)=b from funext hvb,hu,neg_add_cancel]
  let gap : FaceCols D y cap→ℝ := fun j=>min (x j.1) ((cap j.1:ℝ)-x j.1)
  let delta : FaceCols D y cap→ℝ := fun j=>gap j/(|u j|+1)
  have hgap : ∀ j,0<gap j := fun j=>lt_min (hxstrict j.1 j.2).1 (sub_pos.mpr (hxstrict j.1 j.2).2)
  have hδ : ∀ j,0<delta j := fun j=>div_pos (hgap j) (by positivity)
  let S : Finset ℝ := insert (cap i:ℝ) (Finset.univ.image delta)
  have hS : S.Nonempty := ⟨(cap i:ℝ),Finset.mem_insert_self _ _⟩
  let e := S.min' hS/2
  have hmin : 0<S.min' hS := by
    have H := S.min'_mem hS
    rcases Finset.mem_insert.mp H with h|h
    · rw [h]; exact_mod_cast hc i
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      rw [←hj]; exact hδ j
  have he : 0<e := by dsimp [e]; positivity
  have heCap : e<(cap i:ℝ) := by
    have H := S.min'_le (cap i:ℝ) (Finset.mem_insert_self _ _)
    dsimp [e]; linarith
  have heδ (j : FaceCols D y cap) : e<delta j := by
    have H := S.min'_le (delta j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    dsimp [e]; linarith
  have hmove (j : FaceCols D y cap) : |e*u j|<gap j := by
    have H := mul_lt_mul_of_pos_right (heδ j) (show 0 < |u j|+1 by positivity)
    have H' : delta j*(|u j|+1)=gap j := by
      dsimp [delta]; field_simp
    rw [H'] at H
    rw [abs_mul,abs_of_pos he]
    nlinarith
  let z := x+e • v
  have hzi : 0<z i ∧ z i<(cap i:ℝ) := by
    have H := hvb ⟨i,hi⟩
    change v i=b ⟨i,hi⟩ at H
    simp [b] at H
    have hZ : z i=x i+e*sig := by simp [z,Pi.smul_apply,H]
    rw [hZ]
    rcases hiend with h|h
    · simp [sig,h]; exact ⟨he,heCap⟩
    · have hn : x i≠0 := by rw [h]; exact ne_of_gt (by exact_mod_cast hc i)
      have hs : sig= -1 := by simp [sig,hn]
      rw [hs,h,mul_neg_one]; constructor <;> linarith
  have hz : BoxFibre D y cap z := by
    refine ⟨?_,?_⟩
    · change M *ᵥ (x+e • v)=_
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,hv,smul_zero,add_zero]
      exact hx.1
    · intro j
      by_cases hj : FreeCoordinate D y cap j
      · let k : FaceCols D y cap := ⟨j,hj⟩
        have H := abs_lt.mp (hmove k)
        have H1 : gap k≤x j := min_le_left _ _
        have H2 : gap k≤(cap j:ℝ)-x j := min_le_right _ _
        have hZ : z j=x j+e*u k := by
          change x j+e*v j=_
          rw [show v j=u k from hvf k]
        rw [hZ]; constructor <;> linarith
      · by_cases hj' : j=i
        · subst j; exact ⟨hzi.1.le,hzi.2.le⟩
        · have H := hvb ⟨j,hj⟩
          have hn : (⟨j,hj⟩ : ForcedCols D y cap)≠⟨i,hi⟩ :=
            fun hh=>hj' (congrArg Subtype.val hh)
          have H' : v j=0 := by simpa [b,Pi.single_apply,hn] using H
          simpa [z,H'] using hx.2 j
  exact hi ⟨⟨z,hz,hzi.1⟩,⟨z,hz,hzi.2⟩⟩


private theorem real_surj_of_integer_surj {J : Type*} [Fintype J] {n : ℕ}
    (D : Matrix (Fin n) J ℤ) (hD : Function.Surjective D.mulVec) :
    Function.Surjective (D.map (Int.castRingHom ℝ)).mulVec := by
  classical
  let M := D.map (Int.castRingHom ℝ)
  let L := M.mulVecLin
  choose z hz using fun i : Fin n=>hD (Pi.single i (1:ℤ))
  have hZ (i : Fin n) : L (fun j=>(z i j:ℝ))=Pi.single i (1:ℝ) := by
    funext j
    have H := congrFun (hz i) j
    change (∑ k,(D j k:ℝ)*(z i k:ℝ))=_
    by_cases h : j=i <;> simp [h] at H ⊢ <;> exact_mod_cast H
  intro y
  let w : J→ℝ := ∑ i,y i • (fun j=>(z i j:ℝ))
  refine ⟨w,?_⟩
  change L w=y
  unfold w
  rw [map_sum]
  simp_rw [map_smul,hZ]
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

/-- Full integral free-image rank gives surjectivity of the actual
free-column real map, even when its integral image has nontrivial index. -/
theorem actual_full_integral_free_span_real_surj
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hr : Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=r) :
    Function.Surjective ((faceMatrix D y cap).map (Int.castRingHom ℝ)).mulVec := by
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
  have hs : s=r := by
    have H := (LinearEquiv.ofInjective E.mulVecLin hE).finrank_eq
    rw [←heq,hr] at H
    simpa [Module.finrank_fintype_fun_eq_card] using H
  subst s
  let Q := E.map (Int.castRingHom ℚ)
  have hQ : Q.det≠0 := ((Matrix.isUnit_iff_isUnit_det Q).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (rational_inj_of_integer_inj E hE))).ne_zero
  have hEd : E.det≠0 := by
    intro h
    apply hQ
    have H : Q.det=(E.det:ℚ) := (RingHom.map_det (Int.castRingHom ℚ) E).symm
    rw [H,h,Int.cast_zero]
  let R := E.map (Int.castRingHom ℝ)
  have hRd : R.det≠0 := by
    have H : R.det=(E.det:ℝ) := (RingHom.map_det (Int.castRingHom ℝ) E).symm
    rw [H]
    exact_mod_cast hEd
  have hR : Function.Surjective R.mulVec := by
    intro b
    refine ⟨R⁻¹ *ᵥ b,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRd),Matrix.one_mulVec]
  have hG' := real_surj_of_integer_surj G hG
  intro b
  obtain ⟨v,hv⟩ := hR b
  obtain ⟨z,hz⟩ := hG' v
  refine ⟨z,?_⟩
  rw [hA,Matrix.map_mul,←Matrix.mulVec_mulVec,hz]
  exact hv

/-- In a nonempty positive-cap fibre of an onto integral row map, full
free-image rank is equivalent to having no actual endpoint-forced column. -/
theorem actual_positive_cap_full_rank_iff_all_free
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec) (hc : ∀ i,0<cap i)
    (hF : ∃ x,BoxFibre D y cap x) :
    Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=r ↔
      ∀ i,FreeCoordinate D y cap i := by
  classical
  constructor
  · intro hr
    exact actual_full_real_free_span_all_free D y cap hc hF
      (actual_full_integral_free_span_real_surj D y cap hr)
  · intro hf
    let : IsEmpty (ForcedCols D y cap) := ⟨fun j=>j.2 (hf j.1)⟩
    have hA : Function.Surjective (faceMatrix D y cap).mulVec := by
      intro b
      obtain ⟨z,hz⟩ := hD b
      refine ⟨fun j=>z j.1,?_⟩
      have H := mulVec_partition (FreeCoordinate D y cap) D z
      have H0 : (Matrix.of (fun i (j : ForcedCols D y cap)=>D i j.1) :
        Matrix (Fin r) (ForcedCols D y cap) ℤ) *ᵥ (fun j=>z j.1)=0 := by
        funext i
        simp [Matrix.mulVec,dotProduct]
      change D *ᵥ z=(faceMatrix D y cap) *ᵥ (fun j=>z j.1)+
        (Matrix.of (fun i (j : ForcedCols D y cap)=>D i j.1) :
        Matrix (Fin r) (ForcedCols D y cap) ℤ) *ᵥ (fun j=>z j.1) at H
      rw [H0,add_zero] at H
      exact H.symm.trans hz
    rw [LinearMap.range_eq_top.mpr hA,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

/-- In a positive-cap actual box, zero codimension of the free image
forces zero actual forced count. -/
theorem actual_positive_cap_zero_codimension_zero_forced
    (D : Matrix (Fin r) I ℤ) (y : Fin r→ℤ) (cap : I→ℤ)
    (hD : Function.Surjective D.mulVec) (hc : ∀ i,0<cap i)
    (hF : ∃ x,BoxFibre D y cap x)
    (hr : Module.finrank ℤ (faceMatrix D y cap).mulVecLin.range=r) :
    Fintype.card (ForcedCols D y cap)=0 := by
  have H := (actual_positive_cap_full_rank_iff_all_free D y cap hD hc hF).mp hr
  exact Fintype.card_eq_zero_iff.mpr ⟨fun j=>j.2 (H j.1)⟩

#print axioms actual_full_real_free_span_all_free
#print axioms actual_full_integral_free_span_real_surj
#print axioms actual_positive_cap_full_rank_iff_all_free
#print axioms actual_positive_cap_zero_codimension_zero_forced
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalPositiveCapFace
