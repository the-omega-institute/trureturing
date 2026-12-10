/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATQuotaFileBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATQuotaFileBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quota on a numbered face witness reads the left and right public blocks and the first two reference colours. Its truth is invariant under all six frames and equivalent to a large independent set. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphFiles
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentQuota

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaFileBoundary
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATSharedPathProduct (Model relative encode)
open KleinOctantSATPathIndependentEncoding (Independent orient ends)
open KleinOctantSATPathGraphFiles (target endpoints vertexNumber edgeNumber)
open KleinOctantSATPathIndependentQuota (size)
set_option autoImplicit false
variable (T : Table 2)

def idx := KleinOctantSATBipyramidNumbering.vertex (KleinOctantSATPathGraphCircuit.G (endpoints T))
  (vertexNumber T.vertices T.rows) (edgeNumber T.vertices T.rows)
def left (i : Fin T.vertices) := idx T (.inl (.inl (.inl (.inl i))))
def right (i : Fin T.vertices) := idx T (.inl (.inl (.inl (.inr i))))
def ref (c : Axis) := idx T (.inl (.inr c))
def offset := T.vertices+T.vertices+KleinOctantSATPathGraphFiles.pathCount T.vertices T.rows*2

theorem addresses (i : Fin T.vertices) (c : Axis) :
    (left T i).val=i.val ∧ (right T i).val=T.vertices+i.val ∧ (ref T c).val=offset T+c.val := ⟨rfl,rfl,rfl⟩

def Bound (k : ℕ) (a : Fin (target T).vertices → Axis) :=
  (∀ i,a (left T i)≠a (ref T 0) ∧ a (right T i)≠a (ref T 1)) ∧
  k ≤ size (fun i => decide (a (left T i)=a (ref T 1)))

theorem large (k : ℕ) :
    (∃ z : KleinOctantSATAxisFacePropagation.Solution (target T).atIndex, Bound T k z.val) ↔
    ∃ a,Independent (endpoints T) a ∧ k ≤ size a := by
  rw [← KleinOctantSATPathIndependentQuota.quota_iff]
  let d := ends (endpoints T)
  let iso : Model d orient ≃ KleinOctantSATAxisFacePropagation.Solution (target T).atIndex :=
    KleinOctantSATBipyramidNumbering.assignments _ _ _
  have bound (z : Model d orient) : Bound T k (iso z).val ↔
      (∀ i,relative d orient z (.inl i)≠0 ∧ relative d orient z (.inr i)≠1) ∧
      k ≤ size (KleinOctantSATPathIndependentEncoding.read (relative d orient z)) := by
    obtain ⟨⟨π,a,h⟩,rfl⟩ := (encode d orient).surjective z
    let z := encode d orient (π,⟨a,h⟩)
    have atLeft (i : Fin T.vertices) : (iso z).val (left T i)=π (a (.inl i)) := by
      change z.val ((idx T).symm ((idx T) _))=_; rw [Equiv.symm_apply_apply]; rfl
    have atRight (i : Fin T.vertices) : (iso z).val (right T i)=π (a (.inr i)) := by
      change z.val ((idx T).symm ((idx T) _))=_; rw [Equiv.symm_apply_apply]; rfl
    have atRef (c : Axis) : (iso z).val (ref T c)=π c := by
      change z.val ((idx T).symm ((idx T) _))=_; rw [Equiv.symm_apply_apply]; rfl
    change Bound T k (iso z).val ↔ _
    simp only [Bound,atLeft,atRight,atRef,ne_eq,Equiv.apply_eq_iff_eq,relative,Equiv.symm_apply_apply]
    rfl
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨z,rfl⟩ := iso.surjective b
    exact ⟨z,(bound z).mp h⟩
  · rintro ⟨z,h⟩
    exact ⟨iso z,(bound z).mpr h⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaFileBoundary
