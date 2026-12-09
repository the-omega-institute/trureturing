/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/SuppressionBridge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: SuppressionBridge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Kirchhoff
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Extrema
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.SpinalRealization

set_option autoImplicit false
noncomputable section

open Set SimpleGraph
open scoped Sym2 BigOperators
namespace Pineda42339

theorem edgeProfile_add (k : ℝ) (z : State) (s t : ℝ) :
    edgeProfile k (edgeProfile k z s) t = edgeProfile k z (s + t) := by
  rw [edgeProfile, edgeProfile, rotate_rotate, ← mul_add, ← edgeProfile]

namespace CauchyEdge

/-- Both input states agree at the join precisely when they can be represented
by one solution on the longer closed interval. -/
theorem state_concatenation_iff {k L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (e : CauchyEdge k L) (f : CauchyEdge k M) :
    e.state L = f.state 0 ↔
      ∃ g : CauchyEdge k (L + M),
        (∀ t ∈ Icc 0 L, g.state t = e.state t) ∧
        (∀ t ∈ Icc 0 M, g.state (L + t) = f.state t) := by
  constructor
  · intro he
    refine ⟨ofState k (L + M) (e.state 0), ?_, ?_⟩
    · intro t ht
      exact (e.state_eq_profile hL ht).symm
    · intro t ht
      change edgeProfile k (e.state 0) (L + t) = f.state t
      rw [f.state_eq_profile hM ht, ← he, e.state_eq_profile hL ⟨hL.le, le_rfl⟩, edgeProfile_add]
  · rintro ⟨g, hleft, hright⟩
    simpa using (hleft L ⟨hL.le, le_rfl⟩).symm.trans
      (show g.state L = f.state 0 from by simpa using hright 0 ⟨le_rfl,hM.le⟩)

theorem join_kirchhoff_iff {k L M : ℝ} (hk : k ≠ 0)
    (e : CauchyEdge k L) (f : CauchyEdge k M) :
    e.state L = f.state 0 ↔
      e.value L = f.value 0 ∧ -(-k * e.velocity L) + -k * f.velocity 0 = 0 := by
  rw [state,state,Prod.mk.injEq]
  constructor
  · rintro ⟨hv,hs⟩
    exact ⟨hv,by rw [hs]; ring⟩
  · rintro ⟨hv,hs⟩
    refine ⟨hv, ?_⟩
    apply (mul_right_inj' hk).mp
    linarith

theorem ofSecondOrder {k L : ℝ} (hk : k ≠ 0) (u du : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (du t) (Icc 0 L) t)
    (hdu : ∀ t ∈ Icc 0 L, HasDerivWithinAt du (-(k ^ 2) * u t) (Icc 0 L) t) :
    ∃ e : CauchyEdge k L, e.value = u ∧ e.velocity = fun t => -du t / k := by
  refine ⟨⟨u, fun t => -du t / k, ?_, ?_⟩, rfl, rfl⟩
  · intro t ht
    convert hu t ht using 1
    field_simp
  · intro t ht
    convert ((hdu t ht).neg.div_const k) using 1
    field_simp

theorem physicalDerivatives {k L : ℝ} (e : CauchyEdge k L) :
    (∀ t ∈ Icc 0 L, HasDerivWithinAt e.value (-k * e.velocity t) (Icc 0 L) t) ∧
    (∀ t ∈ Icc 0 L, HasDerivWithinAt (fun s => -k * e.velocity s)
      (-(k ^ 2) * e.value t) (Icc 0 L) t) := by
  refine ⟨e.valueDeriv, fun t ht => ?_⟩
  convert (e.velocityDeriv t ht).const_mul (-k) using 1
  ring

end CauchyEdge

variable {V : Type*} {G : SimpleGraph V}

/-- Classical edge equations with consistent oriented traces on actual graph edges.
The outward derivative at the initial vertex is `-k * velocity 0`. -/
structure GraphMode [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → ℝ) (k : ℝ) where
  vertexValue : V → ℝ
  profile : ∀ {x y : V}, G.Adj x y → CauchyEdge k (w s(x,y))
  starts : ∀ {x y : V} (h : G.Adj x y), (profile h).value 0 = vertexValue x
  reverse : ∀ {x y : V} (h : G.Adj x y) (t : ℝ), t ∈ Icc 0 (w s(x,y)) →
    (profile h.symm).state (w s(x,y) - t) = ((profile h).value t, -(profile h).velocity t)
  kirchhoff : ∀ v, ∑ y : G.neighborSet v, (profile y.property).velocity 0 = 0

namespace GraphMode
variable [Fintype V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} {k : ℝ}

theorem ends {x y : V} (f : GraphMode (G := G) w k) (h : G.Adj x y)
    (hl : 0 ≤ w s(x,y)) : (f.profile h).value (w s(x,y)) = f.vertexValue y := by
  have he := congrArg Prod.fst (f.reverse h _ ⟨hl, le_rfl⟩)
  change (f.profile h.symm).value (w s(x,y) - w s(x,y)) = (f.profile h).value (w s(x,y)) at he
  rw [sub_self, f.starts] at he
  exact he.symm

theorem kirchhoff_physical (f : GraphMode (G := G) w k) (v : V) :
    ∑ y : G.neighborSet v, -k * (f.profile y.property).velocity 0 = 0 := by
  rw [← Finset.mul_sum, f.kirchhoff, mul_zero]

theorem join_state [DecidableEq V] (f : GraphMode (G := G) w k)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {x v y : V} (hx : G.Adj x v) (hy : G.Adj v y)
    (hne : x ≠ y) (hd : G.degree v = 2) :
    (f.profile hx).state (w s(x,v)) = (f.profile hy).state 0 := by
  let X : G.neighborSet v := ⟨x,hx.symm⟩
  let Y : G.neighborSet v := ⟨y,hy⟩
  have hXY : X ≠ Y := fun he => hne (congrArg Subtype.val he)
  have hset : (Finset.univ : Finset (G.neighborSet v)) = {X,Y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, G.card_neighborSet_eq_degree, hd, Finset.card_pair hXY]
  have hs := f.kirchhoff v
  rw [hset,Finset.sum_pair hXY] at hs
  change (f.profile hx.symm).velocity 0 + (f.profile hy).velocity 0 = 0 at hs
  have hl := (hw s(x,v) hx).le
  have hv := congrArg Prod.snd (f.reverse hx _ ⟨hl,le_rfl⟩)
  change (f.profile hx.symm).velocity (w s(x,v) - w s(x,v)) = -(f.profile hx).velocity (w s(x,v)) at hv
  rw [sub_self] at hv
  rw [hv] at hs
  apply Prod.ext ((f.ends hx hl).trans (f.starts hy).symm)
  change (f.profile hx).velocity (w s(x,v)) = (f.profile hy).velocity 0
  linarith

theorem degree_two_suppression [DecidableEq V] (f : GraphMode (G := G) w k)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {x v y : V} (hx : G.Adj x v) (hy : G.Adj v y)
    (hne : x ≠ y) (hd : G.degree v = 2) :
    ∃ g : CauchyEdge k (w s(x,v) + w s(v,y)),
      (∀ t ∈ Icc 0 (w s(x,v)), g.state t = (f.profile hx).state t) ∧
      (∀ t ∈ Icc 0 (w s(v,y)), g.state (w s(x,v) + t) = (f.profile hy).state t) :=
  (CauchyEdge.state_concatenation_iff (hw s(x,v) hx) (hw s(v,y) hy) _ _).mp (f.join_state hw hx hy hne hd)

end GraphMode
end Pineda42339
