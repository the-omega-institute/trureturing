/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPaletteObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPaletteObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pinning color two at the first vertex forces three rational slacks to vanish. Imposing those zeros on an integral solution yields the odd triangle equations. This obstruction survives every occurrence embedding. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPaletteSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPaletteObstruction
open KleinOctantPaletteLink KleinOctantOccurrenceCopy KleinOctantPaletteSupport ExactOneRookBlocks
open KleinOctantIntegralLink (linear bit)
open KleinOctantIntegralSupport (pinned)
set_option autoImplicit false

private theorem vertex_sum {R : Type*} [CommRing R] {a : Fin 29 → R} (h : linear rows a) (v : Vertex) :
    a (coord v 0)+a (coord v 1)+a (coord v 2)=1 := by
  simpa [rows,vertexRow] using h (vertexRow v)

private theorem edge_sum {R : Type*} [CommRing R] {a : Fin 29 → R} (h : linear rows a) (e : Edge) :
    a (coord (forbid e).1 (forbid e).2.2)+a (coord (forbid e).2.1 (forbid e).2.2)+a (slack e)=1 := by
  simpa [rows,edgeRow] using h (edgeRow e)

/-- The three remaining red vertices would form a triangle with complementary values at each edge. -/
theorem impossible (a : Fin 29 → ℚ) (z : Fin 29 → ℤ) (ha : linear rows a) (hz : linear rows z)
    (pos : ∀ x, 0≤a x) (blue : a (coord 0 2)=1) (zeros : ∀ x, a x=0 → z x=0) : False := by
  have noBlue (x s : ℚ) (hx : 0≤x) (hs : 0≤s) (e : a (coord 0 2)+x+s=1) : x=0 := by linarith
  have b := noBlue _ _ (pos (coord 1 2)) (pos (slack 2)) (edge_sum ha 2)
  have c := noBlue _ _ (pos (coord 2 2)) (pos (slack 5)) (edge_sum ha 5)
  have d := noBlue _ _ (pos (coord 3 2)) (pos (slack 8)) (edge_sum ha 8)
  have saturated (u v : Vertex) (e f : Edge) (bu : a (coord u 2)=0) (bv : a (coord v 2)=0)
      (red : a (coord u 0)+a (coord v 0)+a (slack e)=1)
      (green : a (coord u 1)+a (coord v 1)+a (slack f)=1) : z (slack e)=0 := by
    apply zeros
    linarith only [vertex_sum ha u,vertex_sum ha v,red,green,bu,bv,pos (slack e),pos (slack f)]
  have bc := saturated 1 2 9 10 b c (edge_sum ha 9) (edge_sum ha 10)
  have bd := saturated 1 3 12 13 b d (edge_sum ha 12) (edge_sum ha 13)
  have cd := saturated 2 3 15 16 c d (edge_sum ha 15) (edge_sum ha 16)
  have p : z (coord 1 0)+z (coord 2 0)+z (slack 9)=1 := edge_sum hz 9
  have q : z (coord 1 0)+z (coord 3 0)+z (slack 12)=1 := edge_sum hz 12
  have r : z (coord 2 0)+z (coord 3 0)+z (slack 15)=1 := edge_sum hz 15
  omega

variable {v m : ℕ} (F : Formula v m) (o : Occ m)

private def pull {R : Type*} (a : Fin (v+(m*3)*28) → R) : Fin 29 → R :=
  fun x => a (port F o (reorder x))

private theorem pull_linear {R : Type*} [CommRing R] {a : Fin (v+(m*3)*28) → R}
    (h : linear (expanded F) a) : linear rows (pull F o a) := by
  intro c
  simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,link,pull] using h (index (.inr (o,c)))

theorem incompatible (a : Fin (v+(m*3)*28) → ℚ) (z : Fin (v+(m*3)*28) → ℤ)
    (ha : linear (expanded F) a) (hz : linear (expanded F) z) (pos : ∀ x, 0≤a x)
    (pin : pinned (expanded F) a (index (.inr (o,vertexRow 0))) 2)
    (zeros : ∀ x, a x=0 → z x=0) : False := by
  apply impossible (pull F o a) (pull F o z) (pull_linear F o ha) (pull_linear F o hz)
    (fun _ => pos _) _ (fun _ => zeros _)
  simpa [expanded,formula,copier,link,rows,vertexRow,pull,bit] using pin 2

end D5.S3.Geometry.AngularReadouts.KleinOctantPaletteObstruction
