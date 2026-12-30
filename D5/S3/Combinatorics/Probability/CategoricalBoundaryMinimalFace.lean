/- GID: D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace
   mirror-E: none(waiver:exact-minimal-box-face)
   anchors: []
   utility: none
   digest: Actual closed-box minimal coordinate face reduction, including zero caps. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open scoped BigOperators
open Matrix
variable {I R : Type*} [Fintype I] [Fintype R]

def BoxFibre (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) (x : I→ℝ) : Prop :=
  D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)) ∧ ∀ i,0≤x i ∧ x i≤(cap i:ℝ)

def FreeCoordinate (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) (i : I) : Prop :=
  (∃ x,BoxFibre D y cap x ∧ 0<x i) ∧ ∃ x,BoxFibre D y cap x ∧ x i<(cap i:ℝ)

/-- The actual minimal coordinate face admits simultaneous strict witness
on every free coordinate by averaging literal feasible witnesses. The
initial witness makes the denominator nonzero even for an empty index. -/
theorem strict_free_coordinate_witness (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ)
    (h : ∃ x,BoxFibre D y cap x) :
    ∃ x,BoxFibre D y cap x ∧ ∀ i,FreeCoordinate D y cap i→0<x i ∧ x i<(cap i:ℝ) := by
  classical
  obtain ⟨x₀,h₀⟩ := h
  have hu (i : I) : ∃ x,BoxFibre D y cap x ∧ (FreeCoordinate D y cap i→0<x i) := by
    by_cases hi : FreeCoordinate D y cap i
    · obtain ⟨x,hx,hpos⟩ := hi.1
      exact ⟨x,hx,fun _=>hpos⟩
    · exact ⟨x₀,h₀,fun hh=>(hi hh).elim⟩
  have hv (i : I) : ∃ x,BoxFibre D y cap x ∧ (FreeCoordinate D y cap i→x i<(cap i:ℝ)) := by
    by_cases hi : FreeCoordinate D y cap i
    · obtain ⟨x,hx,hpos⟩ := hi.2
      exact ⟨x,hx,fun _=>hpos⟩
    · exact ⟨x₀,h₀,fun hh=>(hi hh).elim⟩
  choose u hu hup using hu
  choose v hv hvp using hv
  let N : ℝ := 1+2*(Fintype.card I:ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  let w : I→ℝ := N⁻¹ • (x₀+(∑ i,u i)+(∑ i,v i))
  let L := (D.map (Int.castRingHom ℝ)).mulVecLin
  have hDü : ∀ i,L (u i)=(fun i=>(y i:ℝ)) := fun i=>(hu i).1
  have hDv : ∀ i,L (v i)=(fun i=>(y i:ℝ)) := fun i=>(hv i).1
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change L w=_
    unfold w
    rw [map_smul,map_add,map_add,map_sum,map_sum]
    simp_rw [hDü,hDv]
    change _=((fun i=>(y i:ℝ)))
    have hD0 : L x₀=(fun i=>(y i:ℝ)) := h₀.1
    rw [hD0]
    funext i
    simp [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,N]
    field_simp
    ring
  · intro j
    have hu0 : 0≤∑ i,u i j := Finset.sum_nonneg fun i _=>(hu i).2 j |>.1
    have hv0 : 0≤∑ i,v i j := Finset.sum_nonneg fun i _=>(hv i).2 j |>.1
    have huU : (∑ i,u i j)≤(Fintype.card I:ℝ)*(cap j:ℝ) := by
      simpa using (Finset.sum_le_sum fun i (_:i∈Finset.univ)=>(hu i).2 j |>.2)
    have hvU : (∑ i,v i j)≤(Fintype.card I:ℝ)*(cap j:ℝ) := by
      simpa using (Finset.sum_le_sum fun i (_:i∈Finset.univ)=>(hv i).2 j |>.2)
    have H : w j=(x₀ j+(∑ i,u i j)+(∑ i,v i j))/N := by
      simp [w,Finset.sum_apply,div_eq_mul_inv,mul_comm]
      ring
    rw [H]
    refine ⟨div_nonneg (by linarith [(h₀.2 j).1]) hN.le,(div_le_iff₀ hN).mpr ?_⟩
    dsimp [N]
    nlinarith [(h₀.2 j).2]
  · intro j hj
    have hu0 : 0≤∑ i,u i j := Finset.sum_nonneg fun i _=>(hu i).2 j |>.1
    have hv0 : 0≤∑ i,v i j := Finset.sum_nonneg fun i _=>(hv i).2 j |>.1
    have hpU : 0<∑ i,u i j := by
      have H := Finset.single_le_sum (fun i (_:i∈Finset.univ)=>(hu i).2 j |>.1) (Finset.mem_univ j)
      exact (hup j hj).trans_le H
    have hvDef : 0<∑ i,((cap j:ℝ)-v i j) := by
      have H := Finset.single_le_sum (fun i (_:i∈Finset.univ)=>sub_nonneg.mpr ((hv i).2 j |>.2)) (Finset.mem_univ j)
      exact (sub_pos.mpr (hvp j hj)).trans_le H
    have huU : (∑ i,u i j)≤(Fintype.card I:ℝ)*(cap j:ℝ) := by
      simpa using (Finset.sum_le_sum fun i (_:i∈Finset.univ)=>(hu i).2 j |>.2)
    have hvU : (∑ i,v i j)<(Fintype.card I:ℝ)*(cap j:ℝ) := by
      simpa [Finset.sum_sub_distrib] using hvDef
    have H : w j=(x₀ j+(∑ i,u i j)+(∑ i,v i j))/N := by
      simp [w,Finset.sum_apply,div_eq_mul_inv,mul_comm]
      ring
    rw [H]
    refine ⟨div_pos (by linarith [(h₀.2 j).1]) hN,(div_lt_iff₀ hN).mpr ?_⟩
    dsimp [N]
    nlinarith [(h₀.2 j).2]

/-- Fixed coordinate value, zero on every free coordinate and on every
coordinate with no positive preimage, otherwise the upper integral cap. -/
def faceBase (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) (i : I) : ℤ := by
  classical
  exact if FreeCoordinate D y cap i then 0 else
    if ∃ x,BoxFibre D y cap x ∧ 0<x i then cap i else 0

theorem faceBase_fixed (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ)
    (x : I→ℝ) (hx : BoxFibre D y cap x) (i : I)
    (hi : ¬FreeCoordinate D y cap i) : x i=(faceBase D y cap i:ℝ) := by
  classical
  by_cases H : ∃ z,BoxFibre D y cap z ∧ 0<z i
  · have H' : ¬∃ z,BoxFibre D y cap z ∧ z i<(cap i:ℝ) := fun h=>hi ⟨H,h⟩
    have he : x i=(cap i:ℝ) := le_antisymm (hx.2 i).2 (by
      by_contra! hh; exact H' ⟨x,hx,hh⟩)
    simp [faceBase,hi,H,he]
  · have he : x i=0 := le_antisymm (by by_contra! hh; exact H ⟨x,hx,hh⟩) (hx.2 i).1
    simp [faceBase,hi,H,he]

theorem faceBase_bounds (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ)
    (h : ∃ x,BoxFibre D y cap x) : ∀ i,0≤faceBase D y cap i ∧ faceBase D y cap i≤cap i := by
  classical
  obtain ⟨x,hx⟩ := h
  intro i
  have H : 0≤cap i := by exact_mod_cast ((hx.2 i).1.trans (hx.2 i).2)
  by_cases hf : FreeCoordinate D y cap i <;> by_cases hp : ∃ z,BoxFibre D y cap z ∧ 0<z i <;> simp [faceBase,hf,hp,H]

abbrev FaceCols (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) := {i : I // FreeCoordinate D y cap i}
instance faceColsFintype (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) : Fintype (FaceCols D y cap) :=
  by classical exact Subtype.fintype _

def faceMatrix (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) : Matrix R (FaceCols D y cap) ℤ :=
  Matrix.of (fun i j=>D i j.1)

def faceResidual (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ) : R→ℤ :=
  y-D *ᵥ faceBase D y cap

/-- Finite partition of the actual multiplication sum, with no added
columns or surrogate face geometry. -/
theorem mulVec_partition {K : Type*} [CommRing K] (p : I→Prop) [DecidablePred p]
    (D : Matrix R I K) (z : I→K) :
    D *ᵥ z=
      (Matrix.of (fun i (j : {x // p x})=>D i j.1) : Matrix R {x // p x} K) *ᵥ (fun j=>z j.1) +
      (Matrix.of (fun i (j : {x // ¬p x})=>D i j.1) : Matrix R {x // ¬p x} K) *ᵥ (fun j=>z j.1) := by
  funext i
  exact (Fintype.sum_subtype_add_sum_subtype p (fun j=>D i j*z j)).symm

/-- The literal actual original real fibre yields a strict real residual
face witness, including all zero/nonzero cap cases. -/
theorem face_residual_strict (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ)
    (h : ∃ x,BoxFibre D y cap x) :
    ∃ w : FaceCols D y cap→ℝ,
      (faceMatrix D y cap).map (Int.castRingHom ℝ) *ᵥ w=(fun i=>(faceResidual D y cap i:ℝ)) ∧
      ∀ j,0<w j ∧ w j<(cap j.1:ℝ) := by
  classical
  obtain ⟨x,hx,hstrict⟩ := strict_free_coordinate_witness D y cap h
  let p := FreeCoordinate D y cap
  let M := D.map (Int.castRingHom ℝ)
  let b := fun i=>(faceBase D y cap i:ℝ)
  refine ⟨fun j=>x j.1,?_,fun j=>hstrict j.1 j.2⟩
  have hX := mulVec_partition p M x
  have hB := mulVec_partition p M b
  have hfree : ∀ j : {i // p i},b j.1=0 := by
    intro j; simp [b,faceBase,p,j.2]
  have hfixed : ∀ j : {i // ¬p i},x j.1=b j.1 := fun j=>faceBase_fixed D y cap x hx j.1 j.2
  simp_rw [hfixed] at hX
  have hB' : M *ᵥ b=(Matrix.of (fun i (j : {i // ¬p i})=>M i j.1) :
      Matrix R {i // ¬p i} ℝ) *ᵥ (fun j=>b j.1) := by
    rw [hB]
    simp_rw [hfree]
    rw [show (fun _ : {i // p i}=>(0:ℝ))=0 from rfl,mulVec_zero,zero_add]
  have H : (faceMatrix D y cap).map (Int.castRingHom ℝ) *ᵥ (fun j=>x j.1)=
      (fun i=>(y i:ℝ))-M *ᵥ b := by
    rw [hB']
    change _=_
    have hX' : M *ᵥ x=(fun i=>(y i:ℝ)) := hx.1
    rw [hX'] at hX
    rw [hX]
    simp [faceMatrix,M,p]
    rfl
  rw [H]
  funext i
  simp [faceResidual,M,b,mulVec,dotProduct]

/-- Integer-scale exact face reduction: every feasible positive-scale
table has the prescribed fixed entries, and any bounded residual table
extends by those actual fixed entries. -/
theorem face_scaled_box_iff (D : Matrix R I ℤ) (y : R→ℤ) (cap : I→ℤ)
    (h : ∃ x,BoxFibre D y cap x) (m : ℤ) (hm : 0<m) :
    (∃ z : I→ℤ,(∀ i,0≤z i ∧ z i≤m*cap i) ∧ D *ᵥ z=m • y) ↔
    ∃ w : FaceCols D y cap→ℤ,(∀ j,0≤w j ∧ w j≤m*cap j.1) ∧
      faceMatrix D y cap *ᵥ w=m • faceResidual D y cap := by
  classical
  let p := FreeCoordinate D y cap
  let b := faceBase D y cap
  have hB := faceBase_bounds D y cap h
  have hfree : ∀ j : {i // p i},b j.1=0 := by intro j; simp [b,faceBase,p,j.2]
  have hpart : ∀ z : I→ℤ, (∀ i,¬p i→z i=m*b i) →
      D *ᵥ z=faceMatrix D y cap *ᵥ (fun j=>z j.1)+m • (D *ᵥ b) := by
    intro z hz
    have H := mulVec_partition p D z
    have HB := mulVec_partition p D b
    have HB' : D *ᵥ b=(Matrix.of (fun i (j : {i // ¬p i})=>D i j.1) :
        Matrix R {i // ¬p i} ℤ) *ᵥ (fun j=>b j.1) := by
      rw [HB]
      simp_rw [hfree]
      rw [show (fun _ : {i // p i}=>(0:ℤ))=0 from rfl,mulVec_zero,zero_add]
    have Hfix : ∀ j : {i // ¬p i},z j.1=(m • b) j.1 := fun j=>hz j.1 j.2
    simp_rw [Hfix] at H
    rw [HB',← mulVec_smul]
    exact H
  constructor
  · rintro ⟨z,hz,he⟩
    let x : I→ℝ := (m:ℝ)⁻¹ • (fun i=>(z i:ℝ))
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm
    have hx : BoxFibre D y cap x := by
      constructor
      · have H : D.map (Int.castRingHom ℝ) *ᵥ (fun i=>(z i:ℝ))=(m:ℝ) • (fun i=>(y i:ℝ)) := by
          funext i
          have HH := congrFun he i
          change (∑ j,(D i j:ℝ)*(z j:ℝ))=(m:ℝ)*(y i:ℝ)
          exact_mod_cast HH
        unfold x
        rw [mulVec_smul,H,smul_smul,inv_mul_cancel₀ hm'.ne',one_smul]
      · intro i
        have h0 : 0<(m:ℝ) := hm'
        have hzi : 0≤(z i:ℝ) := by exact_mod_cast (hz i).1
        have hzi' : (z i:ℝ)≤(m:ℝ)*(cap i:ℝ) := by exact_mod_cast (hz i).2
        change 0≤(m:ℝ)⁻¹*(z i:ℝ) ∧ (m:ℝ)⁻¹*(z i:ℝ)≤(cap i:ℝ)
        rw [← div_eq_inv_mul]
        exact ⟨div_nonneg hzi hm'.le,(div_le_iff₀ hm').mpr (by simpa [mul_comm] using hzi')⟩
    have hfix (i : I) (hi : ¬p i) : z i=m*b i := by
      have H := faceBase_fixed D y cap x hx i hi
      change (m:ℝ)⁻¹*(z i:ℝ)=(b i:ℝ) at H
      rw [← div_eq_inv_mul] at H
      have H' := (div_eq_iff hm'.ne').mp H
      exact_mod_cast (show (z i:ℝ)=(m:ℝ)*(b i:ℝ) by rw [H',mul_comm])
    have H := hpart z hfix
    refine ⟨fun j=>z j.1,fun j=>hz j.1,?_⟩
    rw [he] at H
    rw [faceResidual,smul_sub]
    exact eq_sub_of_add_eq H.symm
  · rintro ⟨w,hw,he⟩
    let z : I→ℤ := fun i=>if hi : p i then w ⟨i,hi⟩ else m*b i
    have hz (i : I) : 0≤z i ∧ z i≤m*cap i := by
      by_cases hi : p i
      · simpa [z,hi] using hw ⟨i,hi⟩
      · simp [z,hi]
        exact ⟨mul_nonneg hm.le (hB i).1,Int.mul_le_mul_of_nonneg_left (hB i).2 hm.le⟩
    have hfix (i : I) (hi : ¬p i) : z i=m*b i := by simp [z,hi]
    have hrest : (fun j : FaceCols D y cap=>z j.1)=w := by
      funext j; simp [z,p,j.2]
    refine ⟨z,hz,?_⟩
    rw [hpart z hfix,hrest,he,faceResidual,smul_sub]
    abel

#print axioms strict_free_coordinate_witness
#print axioms faceBase_fixed
#print axioms faceBase_bounds
#print axioms face_residual_strict
#print axioms face_scaled_box_iff
end D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
