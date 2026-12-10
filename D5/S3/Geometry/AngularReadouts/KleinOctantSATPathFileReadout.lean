/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathFileReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathFileReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover each public relative colour from a numbered witness by comparison with the first two reference colours. Local weight tables can therefore be read directly from an ordinary witness. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentFiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileReadout
open KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPathMomentFiles (table graph vertexNumber edgeNumber readPublic)
open KleinOctantSATPathMultiplicityNodes (repeatPorts repeatOrient)
set_option autoImplicit false
variable {v m : ℕ} (d : Fin m → Fin v × Fin v) (σ : Fin m → Equiv.Perm Axis) (t : ℕ)

def pos := KleinOctantSATBipyramidNumbering.vertex (graph d σ t) (vertexNumber v m t) (edgeNumber m t)
def publicIndex (i : Fin v) := pos d σ t (.inl (.inl (.inl i)))
def referenceIndex (c : Axis) := pos d σ t (.inl (.inr c))
theorem publicIndex_val (i : Fin v) : (publicIndex d σ t i).val=i.val := rfl

theorem referenceIndex_val (c : Axis) :
    (referenceIndex d σ t c).val=v+(m*t)*2+c.val := rfl

def decode (b : Fin (table d σ t).vertices → Axis) (i : Fin v) : Axis :=
  let x := b (publicIndex d σ t i)
  if x=b (referenceIndex d σ t 0) then 0 else if x=b (referenceIndex d σ t 1) then 1 else 2

theorem correct (b : KleinOctantSATAxisFacePropagation.Solution (table d σ t).atIndex) :
    decode d σ t b.val=readPublic d σ t b := by
  let iso := KleinOctantSATPathMomentFiles.assignments d σ t
  obtain ⟨z,rfl⟩ := iso.surjective b
  obtain ⟨⟨π,a,h⟩,rfl⟩ := (encode (repeatPorts d t) (repeatOrient σ t)).surjective z
  let z := encode (repeatPorts d t) (repeatOrient σ t) (π,⟨a,h⟩)
  have pub (i : Fin v) : (iso z).val (publicIndex d σ t i)=π (a i) := by
    change z.val ((pos d σ t).symm ((pos d σ t) _))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have ref (c : Axis) : (iso z).val (referenceIndex d σ t c)=π c := by
    change z.val ((pos d σ t).symm ((pos d σ t) _))=_
    rw [Equiv.symm_apply_apply]
    rfl
  funext i
  change (if (iso z).val (publicIndex d σ t i)=(iso z).val (referenceIndex d σ t 0) then 0
    else if (iso z).val (publicIndex d σ t i)=(iso z).val (referenceIndex d σ t 1) then 1 else 2)=
    relative _ _ (iso.symm (iso z)) i
  rw [Equiv.symm_apply_apply,pub,ref,ref]
  simp only [relative,z,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  generalize a i=x
  fin_cases x <;> decide

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileReadout
