/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantVertexGrid
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantVertexGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At any grid denominator, exact joint feasibility reduces to twelve vertex profiles with binary constraints. Every slack variable is recovered uniquely from the two incident coordinates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFifths

namespace D5.S3.Geometry.AngularReadouts.KleinOctantVertexGrid
open KleinOctantThirdsLink KleinOctantFifths
open ColorFaceFifths (Box)
set_option autoImplicit false
abbrev Profile := Vertex → Color → ℤ × ℤ
def remainder (n : ℕ) (p : Profile) (e : Edge) :=
  ((n : ℤ),1)-p (forbid e).1 (forbid e).2.2-p (forbid e).2.1 (forbid e).2.2

def localGrid (n : ℕ) (Q : Query) (p : Profile) :=
  (∀ v k, Box n (p v k)) ∧ (∀ v, p v 0+p v 1+p v 2=((n : ℤ),1)) ∧
  (∀ e, Box n (remainder n p e)) ∧ ∀ v k, Q v k → p v k=((n : ℤ),1)

theorem eliminate (n : ℕ) (Q : Query) : Grid n Q ↔ ∃ p, localGrid n Q p := by
  constructor
  · rintro ⟨w,box,eqs,pins⟩
    let p : Profile := fun v k => w (coord v k)
    refine ⟨p,fun v k => box _,fun v => ?_,fun e => ?_,pins⟩
    · simpa [rows,vertexRow,p] using eqs (vertexRow v)
    · have h := eqs (edgeRow e)
      simp [rows,edgeRow] at h
      have same : remainder n p e=w (slack e) := by
        unfold remainder p; rw [←h]; abel
      rw [same]; exact box _
  · rintro ⟨p,box,vertices,edges,pins⟩
    let s := remainder n p
    refine ⟨pack p s,?_,?_,?_⟩
    · intro i
      obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
      · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
        change Box n (pack p s (coord v k)); rw [read_coord]; exact box _ _
      · change Box n (pack p s (slack e)); rw [read_slack]; exact edges _
    · intro c
      obtain ⟨v|e,rfl⟩ := (@finSumFinEquiv 12 71).surjective c
      · simpa [rows] using vertices v
      · simp [rows,s,remainder]
    · intro v k hk; rw [read_coord]; exact pins v k hk

end D5.S3.Geometry.AngularReadouts.KleinOctantVertexGrid
