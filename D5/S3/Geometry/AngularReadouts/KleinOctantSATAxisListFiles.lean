/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisListFiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisListFiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Produce an ordinary binary paired face file from a loopless graph and a finite list of excluded colours. The list witnesses are in six-to-one correspondence with its legal axis assignments. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListPalette
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListFiles
open Complexity KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisListPalette (Allowed Edge graph)
open KleinOctantSATAxisColorReduction (endpoints SimpleRows)
open KleinOctantSATBipyramidNumbering (input mesh)
set_option autoImplicit false
variable {k : ℕ} (G : Table 2) (ban : Fin k → Fin G.vertices × Axis)

def edgeNumber (m k : ℕ) : Edge (Fin m) (Fin k) ≃ Fin (m+(k+3)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
def source := input (graph (endpoints G) ban) finSumFinEquiv (edgeNumber G.rows k)
def target := KleinOctantSATBipyramidFiles.table (source G ban)

theorem paired (h : SimpleRows G) : KleinOctantSATAxisClosedEdges.Paired (target G ban).atIndex :=
  KleinOctantSATBipyramidFiles.paired_rows _ (KleinOctantSATBipyramidNumbering.simple _ _ _
    (KleinOctantSATAxisListPalette.loopless _ ban h))

noncomputable def assignments : Equiv.Perm Axis × Allowed (endpoints G) ban ≃ Solution (target G ban).atIndex :=
  (KleinOctantSATAxisListPalette.facesEquiv _ ban).trans (KleinOctantSATBipyramidNumbering.assignments _ _ _)

theorem file_iff (h : SimpleRows G) :
    KleinOctantSATBipyramidHardness.PairedLanguage (file (target G ban)) ↔ Nonempty (Allowed (endpoints G) ban) := by
  let T := target G ban
  constructor
  · rintro ⟨⟨U,eq,a,ok⟩,_⟩
    have pt := (parse_iff (file T) T).mpr rfl
    have pu := (parse_iff (file T) U).mpr eq
    obtain rfl : U=T := Option.some.inj (pu.symm.trans pt)
    exact ⟨((assignments G ban).symm ⟨a,ok⟩).2⟩
  · rintro ⟨a⟩
    let z := assignments G ban (Equiv.refl _,a)
    exact ⟨⟨T,rfl,z.val,z.property⟩,T,(parse_iff _ T).mpr rfl,paired G ban h⟩

theorem resources : let m := G.rows+(k+3)
    (target G ban).vertices=G.vertices+3+6*m ∧ (target G ban).rows=12*m ∧
    (file (target G ban)).length≤(G.vertices+3)+18*m+2+36*m*((G.vertices+3)+6*m) := by
  have bound := KleinOctantSATBipyramidFiles.file_length (source G ban)
  change _≤(G.vertices+3)+18*(G.rows+(k+3))+2+36*(G.rows+(k+3))*((G.vertices+3)+6*(G.rows+(k+3))) at bound
  exact ⟨congrArg (G.vertices+3+·) (Nat.mul_comm (G.rows+(k+3)) 6),Nat.mul_comm (G.rows+(k+3)) 12,bound⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListFiles
