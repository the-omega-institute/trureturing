/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPCollarFaceObstruction
   mirror-E: none(waiver:actual-collar-face-obstruction)
   anchors: []
   utility: none
   digest: Actual singleton face transport and exact raw value separation of the genuine collars. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
import D5.S3.Geometry.Hyperideal.ActualCornerTransport

/-! The actual three face-edge matches force a non-H singleton's wide role. -/

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPCollarFaceObstruction
open CFMPPhysicalCorner
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
noncomputable section

/-- Read the protected actual face-edge slot, reindexed from
(01,02,03,23,13,12) to the physical collar order
(01,23,02,12,03,13). -/
def collarFaceSlot (f : Fin 4) (k : Fin 3) : Fin 6 :=
  (![0,2,4,1,5,3] : Fin 6→Fin 6)
    (ActualCornerTransport.faceEdge f k)

private abbrev isWide (i : Fin 6) : Prop := i=0 ∨ i=1

private theorem face_wide_exists (f : Fin 4) :
    ∃ k : Fin 3,isWide (collarFaceSlot f k) := by
  fin_cases f <;> decide

private theorem face_unique_wide (f : Fin 4) (k l : Fin 3)
    (hk : isWide (collarFaceSlot f k)) (hl : isWide (collarFaceSlot f l)) : k=l := by
  revert hk hl
  fin_cases f <;> fin_cases k <;> fin_cases l <;> decide

private theorem face_other_narrow (f : Fin 4) (k : Fin 3)
    (hk : ¬isWide (collarFaceSlot f k)) :
    ∃ l : Fin 3,l≠k ∧ ¬isWide (collarFaceSlot f l) := by
  revert hk
  fin_cases f <;> fin_cases k <;> decide

private theorem source_face_values (x z : ℝ) (f : Fin 4) (k : Fin 3)
    (hk : collarFaceSlot f k=0) (t : Fin 3) :
    widePacket x z (collarFaceSlot f t)=if t=k then x else z := by
  fin_cases f <;> fin_cases k <;> fin_cases t <;>
    norm_num [collarFaceSlot,ActualCornerTransport.faceEdge,widePacket] at *

private theorem value_at_narrow (x z : ℝ) (s : Fin 6) (hs : ¬isWide s) :
    widePacket x z s=z := by
  fin_cases s <;> simp [isWide,widePacket] at *

private theorem narrow_packet_wide_H (x z : ℝ) (s : Fin 6) (hs : isWide s) :
    narrowPacket x z s=28 := by
  fin_cases s <;> simp [isWide,narrowPacket] at *

/-- A whole face match along a non-H singleton of the actual
wide packet forces the neighbor wide packet to retain BOTH raw
parameters and the same physical wide occurrence. The role is
forced by uniqueness of the singleton, not by assuming it is
preserved by the face permutation. -/
theorem actual_singleton_wide_face_transport (x z X Z : ℝ)
    (hx : x≠28) (hxz : x≠z) (f g : Fin 4) (k : Fin 3)
    (hk : collarFaceSlot f k=0) (σ : Fin 3≃Fin 3)
    (hmatch : ∀ t : Fin 3,
      widePacket x z (collarFaceSlot f t)=widePacket X Z (collarFaceSlot g (σ t))) :
    collarFaceSlot g (σ k)=0 ∧ X=x ∧ Z=z := by
  have hval := hmatch k
  rw [source_face_values x z f k hk k,if_pos rfl] at hval
  have hw : isWide (collarFaceSlot g (σ k)) := by
    by_contra hn
    obtain ⟨l,hl,hln⟩ := face_other_narrow g (σ k) hn
    let t := σ.symm l
    have htk : t≠k := by
      intro he
      apply hl
      rw [←he]
      exact (σ.apply_symm_apply l).symm
    have hv := hmatch t
    rw [source_face_values x z f k hk t,if_neg htk] at hv
    change z=widePacket X Z (collarFaceSlot g (σ (σ.symm l))) at hv
    rw [σ.apply_symm_apply,value_at_narrow X Z _ hln] at hv
    rw [value_at_narrow X Z _ hn] at hval
    exact hxz (hval.trans hv.symm)
  have hslot : collarFaceSlot g (σ k)=0 := by
    rcases hw with h0|h1
    · exact h0
    · rw [h1] at hval
      exact False.elim (hx hval)
  have hX : X=x := by
    rw [hslot] at hval
    exact hval.symm
  let t : Fin 3 := if k=0 then 1 else 0
  have htk : t≠k := by
    by_cases h : k=0
    · simp [t,h]
    · simp [t,h,Ne.symm h]
  have hn : ¬isWide (collarFaceSlot g (σ t)) := by
    intro hw'
    have hkk : σ t=σ k := face_unique_wide g _ _ hw' (Or.inl hslot)
    exact htk (σ.injective hkk)
  have hz := hmatch t
  rw [source_face_values x z f k hk t,if_neg htk,value_at_narrow X Z _ hn] at hz
  exact ⟨hslot,hX,hz.symm⟩

/-- The no-H face of the actual wide collar cannot match ANY
face of the actual narrow collar, even when the latter has a
repeated high or low raw value. -/
theorem actual_noH_face_excludes_narrow (x z X Z : ℝ)
    (hx : x≠28) (hz : z≠28) (f g : Fin 4) (k : Fin 3)
    (hk : collarFaceSlot f k=0) (σ : Fin 3≃Fin 3) :
    ¬∀ t : Fin 3,
      widePacket x z (collarFaceSlot f t)=narrowPacket X Z (collarFaceSlot g (σ t)) := by
  intro hmatch
  obtain ⟨l,hl⟩ := face_wide_exists g
  let t := σ.symm l
  have h := hmatch t
  rw [source_face_values x z f k hk t] at h
  change (if t=k then x else z)=narrowPacket X Z (collarFaceSlot g (σ (σ.symm l))) at h
  rw [σ.apply_symm_apply,narrow_packet_wide_H X Z _ hl] at h
  split at h
  · exact hx h
  · exact hz h

/-- Exact numerical separation of the two actual Gram boundary
families in a collar of width one tenth. A wide X at least six
cannot coincide with its repeated narrow lengths, while every
repeated narrow value of the narrow family is greater than eight.
This supplies the two disjoint regions in the global face no-go. -/
theorem actual_wide_collar_face_separation (x z0 z : ℝ)
    (hx : 6≤x) (hX : x≤28) (hz0 : 5<z0) (hz : z≤z0+1/10)
    (hwide : gramMinus x 28 z0 z0 z0 z0=0) : z<x := by
  have hwfac : gramMinus x 28 z0 z0 z0 z0=(x+1)*29*(4*z0^2-27*(x-1)) := by
    unfold gramMinus; ring
  have hw : 4*z0^2=27*(x-1) := by
    rw [hwfac] at hwide
    have h0 := (mul_eq_zero.mp hwide).resolve_left
      (mul_pos (show 0<x+1 by linarith) (by norm_num : (0:ℝ)<29)).ne'
    linarith
  have hd : 0<(x-1/10)^2-z0^2 := by
    nlinarith only [hw,hx,sq_nonneg (x-6)]
  have hstrict : z0<x-1/10 := by
    by_contra! hn
    have hp : 0≤(z0-(x-1/10))*(z0+(x-1/10)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hd,hp]
  linarith

/-- The actual narrow boundary lies strictly above raw length eight
for every preassigned raw length in the full collar interval. -/
theorem actual_narrow_collar_face_separation (y u : ℝ)
    (hy : 5≤y) (hY : y≤28) (hu : 5<u) (hU : u<28)
    (hnarrow : gramMinus 28 28 y u u u=0) : 8<u := by
  have hfac : gramMinus 28 28 y u u u =
      -(-28^2-56*u+y*u-y-u^2-u+1)*(-28^2+56*u+y*u+y-u^2+u+1) := by
    unfold gramMinus; ring
  have hneg : -28^2-56*u+y*u-y-u^2-u+1<0 := by
    have h := mul_le_mul_of_nonneg_right hY (show 0≤u by linarith)
    nlinarith only [h,hy,hu,sq_nonneg u]
  have hb : -28^2+56*u+y*u+y-u^2+u+1=0 := by
    rw [hfac] at hnarrow
    exact (mul_eq_zero.mp hnarrow).resolve_left (neg_pos.mpr hneg).ne'
  by_contra! h8
  have hp : 0≤(8-u)*(57+y-u-8) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hb,hp,hY,hy,hu]

#print axioms actual_singleton_wide_face_transport
#print axioms actual_noH_face_excludes_narrow
#print axioms actual_wide_collar_face_separation
#print axioms actual_narrow_collar_face_separation
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPCollarFaceObstruction
