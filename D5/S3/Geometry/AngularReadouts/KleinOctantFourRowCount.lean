/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFourRowCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFourRowCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the four unfixed vertices all internal edges form a complete bipartite graph. Exact support and product-weight counts reduce to two independent common-neighbor sums after the left rows are chosen. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointMixtures

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFourRowCount
set_option autoImplicit false

open KleinOctantThirdsLink
abbrev Side := Fin 2
def left : Side → Vertex := ![3,8]
def right : Side → Vertex := ![7,10]
def internal (u v : Vertex) := ∃ i j, (u=left i ∧ v=right j) ∨ (v=left i ∧ u=right j)
def isFree (v : Vertex) := KleinOctantFoldedAnchors.free v

theorem incidence :
    (∀ e : Edge, isFree (forbid e).1 → isFree (forbid e).2.1 → internal (forbid e).1 (forbid e).2.1) ∧
    (∀ i j, ∀ k : Fin 3, ∃ e : Edge, forbid e=(left i,right j,k) ∨ forbid e=(right j,left i,k)) ∧
    (∀ e∈KleinOctantFoldedInterval.marks, ¬isFree (forbid e).1 ∧ ¬isFree (forbid e).2.1) := by
  unfold internal isFree KleinOctantFoldedAnchors.free
  constructor
  · decide +kernel
  constructor <;> decide +kernel

-- L and R are the finite lists of locally allowed vertex rows. T also permits arbitrary local weights.
variable {S K : Type*} [CommSemiring K]
def factor (R : Finset S) (T : S → K) (edge : S → S → Bool) (u v : S) :=
  ∑ x ∈ R, if edge u x && edge v x then T x else 0

theorem weight (L₀ L₁ R₀ R₁ : Finset S) (A B C D : S → K) (edge : S → S → Bool) :
    (∑ a ∈ L₀, ∑ b ∈ L₁, ∑ c ∈ R₀, ∑ d ∈ R₁,
      if (edge a c && edge b c) && (edge a d && edge b d)
      then A a*B b*C c*D d else 0) =
    ∑ a ∈ L₀, ∑ b ∈ L₁, A a*B b*factor R₀ C edge a b*factor R₁ D edge a b := by
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold factor
  rw [Finset.mul_sum R₀,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
  cases p : (edge a c && edge b c) <;> cases q : (edge a d && edge b d) <;> simp



end D5.S3.Geometry.AngularReadouts.KleinOctantFourRowCount
