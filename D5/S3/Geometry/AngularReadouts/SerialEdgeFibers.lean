/- GID: D5/S3/Geometry/AngularReadouts/SerialEdgeFibers
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialEdgeFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native serialized traces and selected gate words are in bijection with normalized endpoint assignments and one two-step lift per edge. -/
import D5.S3.Geometry.AngularReadouts.SerialEdgeWindows

namespace D5.S3.Geometry.AngularReadouts.SerialEdgeFibers
open SerialEdgeWindows CanonicalGatePaths SixFrameResidueLifts GapStarEdges PartialSlotFeasibility
set_option autoImplicit false
variable {V I : Type} {n : ℕ}

abbrev Data (s : I → Names) (l r : I → V) :=
  (c : V → Z) × ((i : I) → Middle (s i) (c (r i)-c (l i)))

def paint (s : Fin n → Names) (l r : Fin n → V) (x : Data s l r) : Nodes V n → Z
  | none => 1
  | some (.inl v) => 1+x.1 v
  | some (.inr i) => 1+x.1 (l i)+(x.2 i).val

private theorem mem (s : Names) (x u : Z) :
    u ∈ TwoStepLiftMultiplicity.middles (s.1.map delta) (s.2.map delta) x ↔ step s.1 u ∧ step s.2 (x-u) := by
  simp [TwoStepLiftMultiplicity.middles,TwoStepLiftMultiplicity.accepts_name]

def siteColors (s : Fin n → Names) (l r : Fin n → V) : Data s l r ≃ {C // Good s l r C} where
  toFun x := ⟨paint s l r x,rfl,fun i => by
    obtain ⟨a,b⟩ := (mem ..).mp (x.2 i).property
    change step _ (1+x.1 (l i)+(x.2 i).val-(1+x.1 (l i))) ∧ step _ (1+x.1 (r i)-(1+x.1 (l i)+(x.2 i).val))
    constructor
    · simpa using a
    · simpa only [show 1+x.1 (r i)-(1+x.1 (l i)+(x.2 i).val)=x.1 (r i)-x.1 (l i)-(x.2 i).val by abel] using b⟩
  invFun C :=
    ⟨fun v => C.val (leftNode v)-1,fun i =>
      ⟨C.val (middleNode i)-C.val (leftNode (l i)),(mem ..).mpr ⟨(C.property.2 i).1,by
        apply (congrArg (step (s i).2) (show (C.val (leftNode (r i))-1)-(C.val (leftNode (l i))-1)-(C.val (middleNode i)-C.val (leftNode (l i)))=C.val (leftNode (r i))-C.val (middleNode i) by abel)).mpr
        exact (C.property.2 i).2⟩⟩⟩
  left_inv x := by
    apply Sigma.ext
    · funext v
      change 1+x.1 v-1=x.1 v
      abel
    · apply Function.hfunext (by rfl)
      intro i j h
      cases h.eq
      apply (Subtype.heq_iff_coe_eq (fun _ => by simp [paint,leftNode])).mpr
      change 1+x.1 (l i)+(x.2 i).val-(1+x.1 (l i))=(x.2 i).val
      abel
  right_inv C := by
    apply Subtype.ext
    funext v
    rcases v with _|v|i
    · exact C.property.1.symm
    · change 1+(C.val (leftNode v)-1)=C.val (leftNode v)
      abel
    · change 1+(C.val (leftNode (l i))-1)+(C.val (middleNode i)-C.val (leftNode (l i)))=C.val (middleNode i)
      abel

def traces [DecidableEq V] (s : Fin n → Names) (l r : Fin n → V) (all : Covered l r) :
    Data s l r ≃ Accepted (mask s) (windows l r) := (siteColors s l r).trans (colors s l r all)

noncomputable def words [DecidableEq V] (s : Fin n → Names) (l r : Fin n → V) (all : Covered l r) :
    Data s l r ≃ Gates (mask s) (windows l r) := (traces s l r all).trans (CanonicalGatePaths.paths ..).symm

/-- Only the choice of a per-edge middle is changed when replacing a local chunk by its increment. -/
def chunks (s : I → Names) (l r : I → V) (h : Z) :
    ((c : V → Z) × ((i : I) → Chunk (s i) h (c (l i)) (c (r i)))) ≃ Data s l r :=
  Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun i => middleEquiv (s i) h _ _

end D5.S3.Geometry.AngularReadouts.SerialEdgeFibers
