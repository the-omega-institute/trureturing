/- GID: D5/S3/Geometry/AngularReadouts/AxisFrameFamily
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AxisFrameFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomially bounded frame counts and two smaller coordinate bounds suffice for nonuniform rational VP with independent variables at each frame and arbitrary sparse observations. -/
import D5.S3.Geometry.AngularReadouts.AxisFramePolynomial
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.AxisFrameFamily
open AxisFramePolynomial AxisRaySums BlueprintRayAddress IntervalTape SparseSlotOrientations
set_option autoImplicit false

private theorem envelope (n y z : ℕ) :
    gatesBound n y z≤(n+y+z+4)^6 ∧ 36*n≤(n+y+z+4)^6 := by
  unfold gatesBound headBound
  constructor <;> ring_nf <;> omega

variable (frames : ℕ → ℕ) (pins : (k : ℕ) → Pins (frames k)) (ws : ℕ → List Window)
    (color : ℕ → Fin 3) (box : ℕ → Ray)
noncomputable def family : Statement.Family ℚ where
  vars k := Var (frames k)
  poly k := polynomial (pins k) (ws k) (color k) (box k)

theorem member (bounded : ∃ a : ℕ, ∀ k,
    let q := (orient (color k) (box k)).2
    frames k+q.2.1+q.2.2≤k^a+a) : family frames pins ws color box ∈ Statement.VP ℚ := by
  obtain ⟨a,bnd⟩ := bounded
  let K := max (6*(a+5)) ((a+5)^6)
  refine ⟨K,fun k => ?_⟩
  let q := (orient (color k) (box k)).2
  let n := frames k
  have h : n+q.2.1+q.2.2≤k^a+a := bnd k
  have major := SharedSlotBoxVP.power_envelope 6 a k (n+q.2.1+q.2.2+4) (by omega)
  obtain ⟨g,v⟩ := envelope n q.2.1 q.2.2
  have small := size (pins k) (ws k) (color k) (box k)
  change Nc.CSize _ (gatesBound n q.2.1 q.2.2) n at small
  have varCard : Fintype.card (Var n)=36*n := by
    simp only [Var,Fintype.card_prod,Fintype.card_fin,FreeSlotPolynomial.names,Nat.mul_comm n]
  have vc : 36*n≤k^K+K := v.trans major
  exact ⟨varCard ▸ vc,small.2.trans (by omega),small.1.mono (g.trans major)⟩

end D5.S3.Geometry.AngularReadouts.AxisFrameFamily
