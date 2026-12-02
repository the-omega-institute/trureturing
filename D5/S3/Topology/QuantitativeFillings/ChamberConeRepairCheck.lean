import D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Perm.Fin

set_option Elab.async false
namespace ChamberConeRepairCheck
open D5.S3.Topology.QuantitativeFillings
open D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
open D5.S3.Topology.BarycentricGraphDistance (Vertex oneSkeleton)
open Quiver
universe v
noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p
def sampleK : PreAbstractSimplicialComplex (Fin 3) := ⊤
abbrev SampleVertex := Vertex sampleK

def point (i : Fin 3) : SampleVertex := ⟨i, Finset.singleton_nonempty _⟩

instance : Nonempty SampleVertex := ⟨point 0⟩

def vertexEquiv : SampleVertex ≃ Fin 3 where
  toFun := Subtype.val
  invFun x := ⟨x,Finset.singleton_nonempty _⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype SampleVertex := Fintype.ofEquiv (Fin 3) vertexEquiv.symm

theorem sample_vertices_card : Fintype.card SampleVertex = 3 := by
  rw [Fintype.card_congr vertexEquiv]
  simp

def chamber : Faces sampleK 3 := ⟨Finset.univ,
  Finset.image_nonempty.mpr Finset.univ_nonempty, by simpa using sample_vertices_card⟩

instance : Unique (Faces sampleK 3) where
  default := chamber
  uniq s := Subtype.ext (Finset.eq_univ_of_card s.val
    (s.property.2.trans sample_vertices_card.symm))

instance sampleAction : MulAction Unit SampleVertex where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def symmetry : SimplicialAction sampleK Unit := by
  constructor
  intro a s hs
  simpa [Finset.smul_finset_def, sampleAction] using hs

theorem sample_pure : Pure sampleK 2 := by
  intro s _
  exact ⟨chamber, Finset.subset_univ _⟩

theorem sample_transitive : ∀ c c' : Faces sampleK 3,
    ∃ a : Unit, symmetry.onFaces a 3 c = c' := by
  intro c c'
  exact ⟨1,Subsingleton.elim _ _⟩

def arrow (a b : SampleVertex) : a ⟶ b := ⟨Finset.insert_nonempty _ _⟩

instance arrowSubsingleton (a b : SampleVertex) : Subsingleton (a ⟶ b) :=
  ⟨fun e f => by cases e; cases f; rfl⟩

def paths (x : SampleVertex) : FacePath sampleK (point 0) x :=
  if h : x = point 0 then h.symm ▸ (.nil : FacePath sampleK (point 0) (point 0))
  else (arrow (point 0) x).toPath

def cone : Cone sampleK 1 where
  base := point 0
  path := paths
  at_base := by simp [paths]
  fills := by
    intro a b e hab
    by_cases ha : a = point 0
    · subst a
      have hb : b ≠ point 0 := hab.symm
      refine ⟨0,by omega,?_⟩
      have he : e = arrow (point 0) b := Subsingleton.elim _ _
      subst e
      simpa [paths,hb] using Deformation.cancel (arrow (point 0) b).toPath
    · by_cases hb : b = point 0
      · subst b
        refine ⟨0,by omega,?_⟩
        have he : e = reverse (arrow (point 0) a) := Subsingleton.elim _ _
        subst e
        simpa [paths,ha] using Deformation.backtrack (arrow (point 0) a)
      · refine ⟨1,le_rfl,?_⟩
        have h := (Deformation.triangle (arrow (point 0) a) e (arrow (point 0) b)
          (Ne.symm ha) hab (Ne.symm hb) (Finset.insert_nonempty _ _)).append_right
            (arrow (point 0) b).toPath.reverse
        have hc := h.trans (Deformation.cancel (arrow (point 0) b).toPath)
        simpa [paths,ha,hb] using hc

example (H : Type v) [Group H] (g : EdgeLabeling sampleK H) :
    ∃ φ, error 2 g.extend φ ≤ defect 2 g.extend := by
  have h := exists_weighted_common_potential (Γ := Unit) 2 (by omega) symmetry sample_pure
    sample_transitive 1 cone H g
  simpa using h

/-- A potential whose two successive edge gains need not commute. -/
def vertexPotential (x : SampleVertex) : Equiv.Perm (Fin 3) :=
  if x.val = 0 then 1 else if x.val = 1 then Equiv.swap 0 1
  else Equiv.swap 0 1 * Equiv.swap 1 2

def nativeLabel : EdgeLabeling sampleK (Equiv.Perm (Fin 3)) where
  value a b _ := (vertexPotential a)⁻¹ * vertexPotential b
  reversal := by
    intro a b _
    dsimp
    group

theorem extend_nativeLabel (a b : SampleVertex) :
    nativeLabel.extend a b = (vertexPotential a)⁻¹ * vertexPotential b := by
  by_cases h : (oneSkeleton sampleK).Adj a b
  · rw [EdgeLabeling.extend, dif_pos h]
    rfl
  · rw [EdgeLabeling.extend, dif_neg h]
    have hab : a = b := by
      by_contra hne
      exact h ⟨hne, Finset.insert_nonempty _ _⟩
    subst b
    simp

/-- The native indicator vanishes, while reversing the multiplication order of
the same oriented edge values produces a nonidentity element. -/
example : triangleDefect nativeLabel.extend chamber = 0 ∧
    nativeLabel.extend (point 0) (point 1) *
      nativeLabel.extend (point 1) (point 2) *
      nativeLabel.extend (point 2) (point 0) = 1 ∧
    nativeLabel.extend (point 2) (point 0) *
      nativeLabel.extend (point 1) (point 2) *
      nativeLabel.extend (point 0) (point 1) ≠ 1 := by
  have hflat : TriangleGood nativeLabel.extend chamber := by
    intro a b c _
    simp only [extend_nativeLabel]
    group
  refine ⟨by simp [triangleDefect, hflat], ?_, ?_⟩
  · simp only [extend_nativeLabel]
    group
  · simp only [extend_nativeLabel]
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
    norm_num [vertexPotential, point, mul_inv_rev,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0

/-- The source triangle boundary and native boundary agree in their identity
indicator under pointwise inversion; the raw values include a conjugation. -/
example (H : Type v) [Group H] (a b c : H) :
    a⁻¹ * b⁻¹ * c⁻¹ = a⁻¹ * (a * c * b)⁻¹ * a := by group

example (H : Type v) [Group H] (ψa ψb : H) :
    (ψb * ψa⁻¹)⁻¹ = (ψa⁻¹)⁻¹ * ψb⁻¹ := by group

example (H : Type v) [Group H] (a b c : H) :
    c⁻¹ * b⁻¹ * a⁻¹ = (a * b * c)⁻¹ := by group

end
end ChamberConeRepairCheck
