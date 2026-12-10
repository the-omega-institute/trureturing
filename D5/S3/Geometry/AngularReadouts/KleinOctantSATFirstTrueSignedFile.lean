/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedFile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedFile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the actual serialized paired triangle file in the CNF bit length and express the signed projection on its numbered vertex and axis positions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedFile
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATAxisTableWords (Table file parse)
open KleinOctantSATFirstTrueSignedTable (table)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATPathGraphFiles (target endpoints vertexNumber edgeNumber)
open KleinOctantSATPathGraphCircuit (G)
open KleinOctantSATSharedAxisFaces (Axis)
open KleinOctantSATAxisFacePropagation (Solution)
open scoped Classical
set_option autoImplicit false

abbrev mesh (f : CNF) := target (table f)
abbrev word (f : CNF) := file (mesh f)

theorem file_spec (f : CNF) : parse 3 (word f)=some (mesh f) ∧
    KleinOctantSATAxisClosedEdges.Paired (mesh f).atIndex :=
  ⟨KleinOctantSATPathGraphFiles.parses _,KleinOctantSATPathGraphFiles.paired _⟩

theorem mesh_bounds (f : CNF) : let L := (Complexity.SAT.encode f).length
    (mesh f).vertices ≤ 288*(L+1)^2 ∧ (mesh f).rows ≤ 540*(L+1)^2 := by
  let t := table f
  let L := (Complexity.SAT.encode f).length
  obtain ⟨hv,he⟩ := KleinOctantSATFirstTrueSignedTable.bounds f
  change t.vertices ≤ 4*L at hv
  change t.rows ≤ 9*L^2+3*L at he
  obtain ⟨v,e⟩ := KleinOctantSATPathGraphFiles.sizes t
  change (target t).vertices ≤ 288*(L+1)^2 ∧ (target t).rows ≤ 540*(L+1)^2
  rw [v,e]
  unfold KleinOctantSATPathGraphFiles.pathCount
  constructor <;> nlinarith only [he,hv,Nat.zero_le L]

theorem bit_length (f : CNF) : (word f).length ≤ 468000*((Complexity.SAT.encode f).length+1)^4 := by
  let L := (Complexity.SAT.encode f).length
  let u := (L+1)^2
  obtain ⟨hv,he⟩ := mesh_bounds f
  change (mesh f).vertices ≤ 288*u at hv
  change (mesh f).rows ≤ 540*u at he
  have fileSize := (KleinOctantSATAxisTableWords.file_bounds (mesh f)).2
  have mul := Nat.mul_le_mul he (Nat.mul_le_mul_left 3 hv)
  have pos : 1≤u := by dsimp only [u]; nlinarith only [Nat.zero_le L,Nat.zero_le (L^2)]
  change (word f).length ≤ (mesh f).vertices+(mesh f).rows+2+(mesh f).rows*(3*(mesh f).vertices) at fileSize
  rw [show (L+1)^4=u*u by dsimp [u]; ring]
  nlinarith only [fileSize,mul,hv,he,pos,Nat.mul_le_mul_left u pos]

abbrev Address (t : Table 3) := Fin t.vertices × Axis
noncomputable def polynomial (t : Table 3) : MvPolynomial (Address t) ℚ :=
  ∑ z : Solution t.atIndex, ∏ i,X (i,z.val i)

def index (f : CNF) := let t := table f
  KleinOctantSATBipyramidNumbering.vertex (G (endpoints t)) (vertexNumber t.vertices t.rows) (edgeNumber t.vertices t.rows)

def replacement (f : CNF) (p : Address (mesh f)) : Label f ⊕ ℚ :=
  KleinOctantSATPathGraphCircuit.leaf (KleinOctantSATFirstTrueSignedProjection.leaf f) ((index f).symm p.1,p.2)

theorem projection (f : CNF) :
    bind₁ (OmegaMatching.leaf ∘ replacement f) (polynomial (mesh f)) = modelSum f := by
  let t := table f
  let d := G (endpoints t)
  let w := fun x a => OmegaMatching.leaf (KleinOctantSATPathGraphCircuit.leaf (E:=Fin t.rows)
    (KleinOctantSATFirstTrueSignedProjection.leaf f) (x,a))
  have transport := KleinOctantSATBipyramidNumbering.weighted d (vertexNumber t.vertices t.rows)
    (edgeNumber t.vertices t.rows) w
  rw [←KleinOctantSATFirstTrueSignedProjection.projection]
  simp only [polynomial,KleinOctantSATPathGraphCircuit.P,KleinOctantSATBipyramidProjection.polynomial,
    map_sum,map_prod,bind₁_X_right,Function.comp_apply]
  exact transport

theorem same_budget (f : CNF) {s : ℕ} (h : Statement.Computes (polynomial (mesh f)) s) :
    Statement.Computes (modelSum f) s := by
  rw [←projection]
  exact OmegaMatching.computes_project _ h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedFile
