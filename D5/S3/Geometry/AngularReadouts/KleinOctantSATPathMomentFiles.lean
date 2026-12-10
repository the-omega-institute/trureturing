/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentFiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentFiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Serialize every path moment as an ordinary paired triangle file. The numbering preserves the relative public assignment and gives explicit file bit bounds in the vertex, path and repetition counts. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentRecovery

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentFiles
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATSharedPathProduct
open KleinOctantSATSharedPathWitnesses (Site edges bans)
open KleinOctantSATPathMultiplicityNodes (repeatPorts repeatOrient nodes)
open KleinOctantSATPathMomentRecovery (moment selector)
open KleinOctantSATBipyramidNumbering (mesh)
set_option autoImplicit false
variable {v m : ℕ}

def privateNumber (m t : ℕ) : ((Fin m × Fin t) × Bool) ≃ Fin ((m*t)*2) :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

def vertexNumber (v m t : ℕ) : (Site (Fin v) (Fin m × Fin t) ⊕ Axis) ≃ Fin (v+(m*t)*2+3) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (privateNumber m t)).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

abbrev edgeCount (m t : ℕ) := m*t*3+(m*t*2+3)
def edgeNumber (m t : ℕ) : KleinOctantSATAxisListPalette.Edge ((Fin m × Fin t) × Fin 3)
    ((Fin m × Fin t) × Bool) ≃ Fin (edgeCount m t) :=
  (Equiv.sumCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    ((Equiv.sumCongr (privateNumber m t) (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

variable (d : Fin m → Fin v × Fin v) (σ : Fin m → Equiv.Perm Axis) (t : ℕ)
abbrev graph := KleinOctantSATAxisListPalette.graph (edges (repeatPorts d t)) (bans (repeatOrient σ t))
def table := mesh (graph d σ t) (vertexNumber v m t) (edgeNumber m t)
def word := file (table d σ t)

theorem parses : parse 3 (word d σ t) = some (table d σ t) := (parse_iff ..).mpr rfl

theorem paired : KleinOctantSATAxisClosedEdges.Paired (table d σ t).atIndex :=
  KleinOctantSATBipyramidFiles.paired_rows _ (KleinOctantSATBipyramidNumbering.simple _ _ _
    (KleinOctantSATAxisListPalette.loopless _ _ (KleinOctantSATSharedPathWitnesses.loopless _)))

theorem sizes : let n := v+2*(m*t)+3; let e := 5*(m*t)+3
    (table d σ t).vertices=n+6*e ∧ (table d σ t).rows=12*e ∧
    (word d σ t).length ≤ n+18*e+2+36*e*(n+6*e) := by
  have len := KleinOctantSATBipyramidFiles.file_length
    (KleinOctantSATBipyramidNumbering.input (graph d σ t) (vertexNumber v m t) (edgeNumber m t))
  have h₁ : v+(m*t)*2+3=v+2*(m*t)+3 := by omega
  have h₂ : edgeCount m t=5*(m*t)+3 := by unfold edgeCount; omega
  change (word d σ t).length ≤ (v+m*t*2+3)+18*edgeCount m t+2+
    36*edgeCount m t*((v+m*t*2+3)+6*edgeCount m t) at len
  change (v+m*t*2+3)+edgeCount m t*6=_ ∧ edgeCount m t*12=_ ∧ _
  exact ⟨by rw [h₁,h₂,Nat.mul_comm _ 6],by rw [h₂,Nat.mul_comm _ 12],by simpa only [h₁,h₂] using len⟩

def assignments : Model (repeatPorts d t) (repeatOrient σ t) ≃
    KleinOctantSATAxisFacePropagation.Solution (table d σ t).atIndex :=
  KleinOctantSATBipyramidNumbering.assignments _ _ _

noncomputable def readPublic (b : KleinOctantSATAxisFacePropagation.Solution (table d σ t).atIndex) :=
  relative _ _ ((assignments d σ t).symm b)

open scoped Classical in
noncomputable def fileMoment {A : Type*} [CommRing A] (w : (Fin v → Axis) → A) :=
  ∑ b : KleinOctantSATAxisFacePropagation.Solution (table d σ t).atIndex, w (readPublic d σ t b)

open scoped Classical in
theorem fileMoment_eq {A : Type*} [CommRing A] (w : (Fin v → Axis) → A) :
    fileMoment d σ t w = moment d σ w t := by
  unfold fileMoment moment readPublic
  exact (assignments d σ t).symm.sum_comp (fun z => w (relative (repeatPorts d t) (repeatOrient σ t) z))

open scoped Classical in
theorem recover {A : Type*} [CommRing A] [Algebra ℚ A] (w : (Fin v → Axis) → A) :
    (∑ t ∈ Finset.range ((nodes m).card+1),algebraMap ℚ A ((selector m).coeff t) * fileMoment d σ t w) =
      6 * ∑ a : Fin v → Axis, if multiplicity d σ a=0 then 0 else w a := by
  simp only [fileMoment_eq]
  rw [Subsingleton.elim (instDecidableEqFin v) (fun x y => Classical.propDecidable (x=y))]
  simpa only [Fintype.card_fin] using KleinOctantSATPathMomentRecovery.recover d σ w

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentFiles
