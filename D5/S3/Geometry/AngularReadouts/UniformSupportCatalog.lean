/- GID: D5/S3/Geometry/AngularReadouts/UniformSupportCatalog
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UniformSupportCatalog
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly thirteen supports arise by intersecting uniform two-step masks. A single shared residue leaf realizing the repeated-step support has twice as many choices at zero as at either nonzero difference. -/
import D5.S3.Geometry.AngularReadouts.TwoStepUniformObstructions

namespace D5.S3.Geometry.AngularReadouts.UniformSupportCatalog
open TwoStepLiftMultiplicity TwoStepUniformObstructions
set_option autoImplicit false
abbrev Row := Option Z × Option Z
abbrev Code := Fin 13

/-- Bit z of the mask records acceptance of residue z. -/
def masks : Code → ℕ := ![0,1,48,72,120,132,180,204,258,306,330,390,511]
def contains (k : Code) (z : Z) := (masks k).testBit z.val

private theorem top : ∀ z, contains 12 z=true := by decide
private theorem rowCode : ∀ r : Row, repeated r.1 r.2=false → ∃ k : Code, ∀ z,
    contains k z=true ↔ (middles r.1 r.2 z).Nonempty := by decide +kernel
private theorem meetCode : ∀ i j : Code, ∃ k : Code, ∀ z, contains k z=(contains i z && contains j z) := by decide +kernel
theorem distinct : Function.Injective masks := by decide +revert

theorem complete (rows : List Row) (flat : ∀ r ∈ rows, repeated r.1 r.2=false) :
    ∃ k : Code, ∀ z, contains k z=true ↔ admits rows z := by
  induction rows with
  | nil => exact ⟨12,fun z => by simp [admits,top]⟩
  | cons r tail ih =>
    obtain ⟨i,hi⟩ := rowCode r (flat r (by simp))
    obtain ⟨j,hj⟩ := ih (fun s h => flat s (by simp [h]))
    obtain ⟨k,hk⟩ := meetCode i j
    exact ⟨k,fun z => by simp [hk,hi,hj,admits]⟩

private def row (a b : Z) : Row := (some a,some b)
def realizing : Code → List Row := ![[row 0 0,row 0 1],[row 0 0],[row 0 4],[row 0 3],
  [row 1 4],[row 0 2],[row 1 3],[row 2 4],[row 0 1],[row 2 3],[row 1 2],[row 3 4],[]]

theorem realized : ∀ k : Code, (∀ r ∈ realizing k, repeated r.1 r.2=false) ∧
    ∀ z, contains k z=true ↔ admits (realizing k) z := by
  unfold admits
  decide +kernel

def choices (i j : Code) (z : Z) :=
  (Finset.univ.filter (fun u : Z => contains i u && contains j (z-u))).card

def target (a z : Z) := decide (z=0 ∨ z=a+a ∨ z= -(a+a))

theorem single_leaf : ∀ (i j : Code) (a : Z), a≠0 →
    (∀ z, decide (0 < choices i j z)=target a z) →
    choices i j 0=2 ∧ choices i j (a+a)=1 ∧ choices i j (-(a+a))=1 := by decide +kernel

end D5.S3.Geometry.AngularReadouts.UniformSupportCatalog
