/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedListPath
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedListPath
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Build ordinary unweighted paired word instances for each ordered pair of palette-relative endpoints and count their witnesses. Absolute colours of two unreferenced ports remain invariant under every axis permutation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListFiles
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidSeries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedListPath
open Complexity KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisColorReduction (endpoints)
open KleinOctantSATAxisListPalette (Allowed)
set_option autoImplicit false

def path : Table 2 := ⟨4,3,![![0,1],![1,2],![2,3]]⟩
private theorem loopless : KleinOctantSATAxisColorReduction.SimpleRows path := by
  unfold KleinOctantSATAxisColorReduction.SimpleRows; decide

def bans (x y : Axis) : Fin 6 → Fin 4 × Axis :=
  ![(1,0),(2,1),(0,x+1),(0,x+2),(3,y+1),(3,y+2)]

def instanceTable (x y : Axis) := KleinOctantSATAxisListFiles.target path (bans x y)

private instance validDec (x y : Axis) (a : Fin 4 → Axis) :
    Decidable (Proper (endpoints path) a ∧ ∀ b,a ((bans x y b).1)≠(bans x y b).2) := by
  unfold Proper; infer_instance

private instance allowedFintype (x y : Axis) : Fintype (Allowed (endpoints path) (bans x y)) :=
  @Subtype.fintype (Fin 4 → Axis) _ (validDec x y) inferInstance

def counts : Axis → Axis → ℕ := ![![1,3,2],![0,1,1],![1,2,1]]

private theorem listed : ∀ x y : Axis,Fintype.card (Allowed (endpoints path) (bans x y))=counts x y := by
  decide +kernel

theorem agrees_with_path (x y : Axis) : (counts x y : ℚ)=KleinOctantSATBipyramidSeries.path3 x y := by
  rw [KleinOctantSATBipyramidSeries.three_table]
  fin_cases x <;> fin_cases y <;> rfl

open scoped Classical in
theorem witnesses (x y : Axis) : Fintype.card (Solution (instanceTable x y).atIndex)=6*counts x y := by
  let eq := KleinOctantSATAxisListFiles.assignments path (bans x y)
  unfold instanceTable
  rw [←Fintype.card_congr eq,Fintype.card_prod]
  have lc := listed x y
  convert congrArg (6*·) lc using 1
  simp [Axis,Fintype.card_perm,Nat.factorial]

theorem accepts (x y : Axis) : KleinOctantSATBipyramidHardness.PairedLanguage (file (instanceTable x y)) ↔ ¬(x=1 ∧ y=0) := by
  apply (KleinOctantSATAxisListFiles.file_iff path (bans x y) loopless).trans
  rw [←Fintype.card_pos_iff,listed]
  fin_cases x <;> fin_cases y <;> decide

theorem sizes (x y : Axis) : (instanceTable x y).vertices=79 ∧ (instanceTable x y).rows=144 := ⟨rfl,rfl⟩

variable {V F : Type}
def Ports (f : Faces V F) (s t : V) (x y : Axis) := ∃ a : Solution f,a.val s=x ∧ a.val t=y

theorem permute (f : Faces V F) (s t : V) (x y : Axis) (σ : Equiv.Perm Axis) :
    Ports f s t x y ↔ Ports f s t (σ x) (σ y) := by
  constructor
  · rintro ⟨a,h,k⟩
    exact ⟨rotate f a σ,congrArg σ h,congrArg σ k⟩
  · rintro ⟨a,h,k⟩
    exact ⟨rotate f a σ.symm,(congrArg σ.symm h).trans (σ.symm_apply_apply _),
      (congrArg σ.symm k).trans (σ.symm_apply_apply _)⟩

theorem absolute_obstruction (f : Faces V F) (s t : V) :
    ¬∀ x y : Axis, Ports f s t x y ↔ ¬(x=1 ∧ y=0) := by
  intro claim
  have yes := (claim 0 1).mpr (by decide)
  have no := (claim 1 0).mp (by simpa using (permute f s t 0 1 (Equiv.swap 0 1)).mp yes)
  exact no ⟨rfl,rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedListPath
