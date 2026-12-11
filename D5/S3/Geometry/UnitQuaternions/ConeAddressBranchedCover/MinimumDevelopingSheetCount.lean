/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDevelopingSheetCount
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDevelopingSheetCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single-valued spherical lift needs at least twenty-four sheets. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import Mathlib.Data.Fintype.Perm

/-! Closed chart walks give a lower bound on the size of a single-valued lift. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount

open CellGluing DevelopingTransport
open private tetrahedron_injective from D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy

private def referenceWalk (path : List Edge) (v : Vertex) : Option Reading :=
  follow (normalLabels false false) ⟨0,false,tetrahedron v⟩ path

/-- The comparison uses base loops that close in the reference cover. -/
def ClosedReferenceWalk :=
  {path : List Edge // ∃ s : Signs, referenceWalk path 0 = some ⟨0,false,s⟩}

private theorem realizesEveryFrame (σ : Equiv.Perm Vertex) :
    ∃ p : ClosedReferenceWalk, ∀ v, referenceWalk p.val v = some ⟨0,false,tetrahedron (σ v)⟩ := by
  obtain ⟨path, transported⟩ := normalized_cover_full_holonomy false false σ
  exact ⟨⟨path,⟨_,transported 0⟩⟩,transported⟩

/-- Every lift whose endpoint determines the developed chart has at least
24 sheets over the initial face. Four tetrahedral test directions distinguish
the frames realized by the actual closed walks. -/
theorem necessary_single_valued_cover_degree {n : ℕ}
    (liftEnd : ClosedReferenceWalk → Fin n)
    (singleValued : ∀ ⦃a b : ClosedReferenceWalk⦄, liftEnd a = liftEnd b →
       ∀ v : Vertex, referenceWalk a.val v = referenceWalk b.val v) :
    24 ≤ n := by
  classical
  let witness (σ : Equiv.Perm Vertex) := Classical.choose (realizesEveryFrame σ)
  have realizes (σ : Equiv.Perm Vertex) (v : Vertex) :
      referenceWalk (witness σ).val v = some ⟨0,false,tetrahedron (σ v)⟩ :=
    Classical.choose_spec (realizesEveryFrame σ) v
  have distinct : Function.Injective (liftEnd ∘ witness) := by
    intro a b endpoints
    apply Equiv.ext
    intro v
    apply tetrahedron_injective
    have observations := (realizes a v).symm.trans
      ((singleValued endpoints v).trans (realizes b v))
    exact congrArg Reading.signs (Option.some.inj observations)
  have bound := Fintype.card_le_of_injective _ distinct
  simpa only [Fintype.card_perm,Fintype.card_fin,show Nat.factorial 4 = 24 by decide] using bound

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount
