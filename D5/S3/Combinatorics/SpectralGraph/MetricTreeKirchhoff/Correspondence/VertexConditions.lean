/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/VertexConditions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: VertexConditions. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.ModeRealization

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaGeometry PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339.GraphMode

variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} {k : ℝ}
variable (f : GraphMode (G := G) w k) (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

include hw in
/-- The two spine traces and the contributions from every other actual neighbor
satisfy the same velocity balance used in the shooting model. -/
theorem attachment_velocity_balance {x v y : V} (hx : G.Adj x v) (hy : G.Adj v y) (hne : x ≠ y) :
    let X : G.neighborSet v := ⟨x,hx.symm⟩
    let Y : G.neighborSet v := ⟨y,hy⟩
    (f.profile hy).velocity 0 +
      (∑ u ∈ ((Finset.univ : Finset (G.neighborSet v)).erase X).erase Y,
        (f.profile u.property).velocity 0) =
      (f.profile hx).velocity (w s(x,v)) := by
  let X : G.neighborSet v := ⟨x,hx.symm⟩
  let Y : G.neighborSet v := ⟨y,hy⟩
  let d (z : G.neighborSet v) := (f.profile z.property).velocity 0
  have hXY : X ≠ Y := fun he => hne (congrArg Subtype.val he)
  have hX : X ∈ (Finset.univ : Finset (G.neighborSet v)) := Finset.mem_univ _
  have hY : Y ∈ (Finset.univ : Finset (G.neighborSet v)).erase X :=
    Finset.mem_erase.mpr ⟨Ne.symm hXY,Finset.mem_univ _⟩
  have h₁ := Finset.sum_erase_add _ d hX
  have h₂ := Finset.sum_erase_add _ d hY
  have h₃ : ∑ u, d u = 0 := f.kirchhoff v
  have he := congrArg Prod.snd (f.reverse hx _ ⟨(hw s(x,v) hx).le,le_rfl⟩)
  change (f.profile hx.symm).velocity (w s(x,v) - w s(x,v)) =
    -(f.profile hx).velocity (w s(x,v)) at he
  rw [sub_self] at he
  change d X = -(f.profile hx).velocity (w s(x,v)) at he
  have he' : d Y = (f.profile hy).velocity 0 := rfl
  change d Y + (∑ u ∈ (Finset.univ.erase X).erase Y, d u) = _
  linarith

/-- The actual off-spine component has one classical closed-interval profile
with the inherited root value and a Neumann condition at its actual leaf. -/
theorem pendant_suppression {s : G.Walk a b}
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support) (C : OffComponent s) :
    let p := componentPath ht s hbranch C
    let L := walkLength w p.walk
    ∃ (h0 : 0 < p.walk.length) (e : CauchyEdge k L),
      e.state 0 = (f.walkEdge p.walk 0 h0).state 0 ∧
      e.value 0 = f.vertexValue p.root ∧ e.velocity L = 0 ∧
      ∀ t : Icc 0 L, e.value t.val = f.valueOn ht hw (pathPoint ht w hw p.walk t) := by
  let p := componentPath ht s hbranch C
  have hp := p.isPath
  have h0 : 0 < p.walk.length := Nat.pos_of_ne_zero
    (fun hz => p.nonempty (Walk.length_eq_zero_iff.mp hz))
  obtain ⟨e,hstart,hvalue,_,_,hprofile,_,hvel⟩ :=
    f.walk_suppression_valueOn ht hw hp (pendant_degree_two hp p.leaves hbranch) h0
  exact ⟨h0,e,hstart,hvalue,hvel (componentPath_tip_degree ht hbranch C),hprofile⟩

include hw in
theorem component_cos_pos {s : G.Walk a b} (hs : s.IsPath)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (hk : k ∈ Ioo 0 (Real.pi / walkLength w s)) (C : OffComponent s) :
    0 < Real.cos (k * walkLength w (componentPath ht s hbranch C).walk) := by
  let p := componentPath ht s hbranch C
  let L := walkLength w p.walk
  let D := walkLength w s
  obtain ⟨hx,hxd,hL,hfit⟩ := pendant_fits_diameter ht w hw hs hd p
  have hD : 0 < D := hx.trans hxd
  have hleft := (le_min_iff.mp hfit).1
  have hright := (le_min_iff.mp hfit).2
  have hhalf : L ≤ D/2 := by linarith
  have hfreq : k*D < Real.pi := (lt_div_iff₀ hD).mp hk.2
  have hmul := mul_le_mul_of_nonneg_left hhalf hk.1.le
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hk.1 hL,Real.pi_pos],by linarith⟩

end Pineda42339.GraphMode
