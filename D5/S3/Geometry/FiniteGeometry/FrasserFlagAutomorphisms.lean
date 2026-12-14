/- GID: D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms
   mirror-E: none(waiver:symbolic-incidence-proof)
   anchors: []
   utility: none
   digest: Automorphisms of Frasser's expanded incidence flag graph. -/

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card

/-!
# Automorphisms of expanded flag graphs

Frasser, *Regular K-Geodetic Graphs from Symmetric Balanced Incomplete Block
Designs*, arXiv:2612.17499v1, Definition 2.2, Theorem 4.1 and §6.5, Problem 3.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms

variable {P B : Type*} (I : P → B → Prop) (K : ℕ)

/-- An incident point-block pair. -/
def Flag := {x : P × B // I x.1 x.2}

abbrev Vertex := (P × Fin K) ⊕ Flag I

variable {I K}

private def adjacency : Vertex I K → Vertex I K → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
  | .inl x, .inr f => x.1 = f.val.1
  | .inr f, .inl x => x.1 = f.val.1
  | .inr f, .inr g => f.val.2 = g.val.2 ∧ f ≠ g

/-- The expansion of the point vertices into cliques of size `K`. -/
def graph (I : P → B → Prop) (K : ℕ) : SimpleGraph (Vertex I K) where
  Adj := adjacency
  symm := ⟨by
    rintro (x | f) (y | g) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | f) h <;> exact h.2 rfl⟩

/-- Each block has a triple of distinct incident points. -/
def ThreePoints (I : P → B → Prop) : Prop :=
  ∀ b, ∃ p q r, I p b ∧ I q b ∧ I r b ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

private def ClosedAdj (x y : Vertex I K) : Prop := x = y ∨ (graph I K).Adj x y

private def SameClosedNeighborhood (x y : Vertex I K) : Prop :=
  ∀ z, ClosedAdj x z ↔ ClosedAdj y z

private def InTriangle (x : Vertex I K) : Prop :=
  ∃ y z, (graph I K).Adj x y ∧ (graph I K).Adj x z ∧ (graph I K).Adj y z

private theorem closedAdj_points (x y : P × Fin K) :
    @ClosedAdj P B I K (.inl x) (.inl y) ↔ x.1 = y.1 := by
  change (Sum.inl x = Sum.inl y ∨ x.1 = y.1 ∧ x ≠ y) ↔ x.1 = y.1
  constructor
  · rintro (h | h)
    · exact congrArg Prod.fst (Sum.inl.inj h)
    · exact h.1
  · intro h
    by_cases hxy : x = y
    · exact Or.inl (congrArg Sum.inl hxy)
    · exact Or.inr ⟨h, hxy⟩

private theorem closedAdj_flags (f g : Flag I) :
    @ClosedAdj P B I K (.inr f) (.inr g) ↔ f.val.2 = g.val.2 := by
  change (Sum.inr f = Sum.inr g ∨ f.val.2 = g.val.2 ∧ f ≠ g) ↔ f.val.2 = g.val.2
  constructor
  · rintro (h | h)
    · exact congrArg (fun a : Flag I => a.val.2) (Sum.inr.inj h)
    · exact h.1
  · intro h
    by_cases hfg : f = g
    · exact Or.inl (congrArg Sum.inr hfg)
    · exact Or.inr ⟨h, hfg⟩

private theorem closedAdj_point_flag (x : P × Fin K) (f : Flag I) :
    ClosedAdj (.inl x) (.inr f) ↔ x.1 = f.val.1 := by
  change (Sum.inl x = Sum.inr f ∨ x.1 = f.val.1) ↔ _
  simp

private theorem closedAdj_flag_point (f : Flag I) (x : P × Fin K) :
    ClosedAdj (.inr f) (.inl x) ↔ x.1 = f.val.1 := by
  change (Sum.inr f = Sum.inl x ∨ x.1 = f.val.1) ↔ _
  simp

private theorem sameClosedNeighborhood_points (x y : P × Fin K) :
    @SameClosedNeighborhood P B I K (.inl x) (.inl y) ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact ((closedAdj_points y x).mp ((h (.inl x)).mp (Or.inl rfl))).symm
  · intro h z
    cases z with
    | inl z => rw [closedAdj_points, closedAdj_points, h]
    | inr f => rw [closedAdj_point_flag, closedAdj_point_flag, h]

private theorem different_flags_in_block (h : ThreePoints I) (f : Flag I) :
    ∃ g j : Flag I, f.val.2 = g.val.2 ∧ f.val.2 = j.val.2 ∧
      f.val.1 ≠ g.val.1 ∧ f.val.1 ≠ j.val.1 ∧ g.val.1 ≠ j.val.1 := by
  classical
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h f.val.2
  by_cases hfp : f.val.1 = p
  · exact ⟨⟨(q, f.val.2), hq⟩, ⟨(r, f.val.2), hr⟩, rfl, rfl,
      hfp.trans_ne hpq, hfp.trans_ne hpr, hqr⟩
  by_cases hfq : f.val.1 = q
  · exact ⟨⟨(p, f.val.2), hp⟩, ⟨(r, f.val.2), hr⟩, rfl, rfl,
      hfp, hfq.trans_ne hqr, hpr⟩
  exact ⟨⟨(p, f.val.2), hp⟩, ⟨(q, f.val.2), hq⟩, rfl, rfl, hfp, hfq, hpq⟩

private theorem not_sameClosedNeighborhood_point_flag (h : ThreePoints I)
    (x : P × Fin K) (f : Flag I) : ¬ SameClosedNeighborhood (.inl x) (.inr f) := by
  intro he
  have hp := (closedAdj_point_flag x f).mp ((he (.inr f)).mpr (Or.inl rfl))
  obtain ⟨g, _, hb, _, hfg, _, _⟩ := different_flags_in_block h f
  exact hfg (hp.symm.trans ((closedAdj_point_flag x g).mp
    ((he (.inr g)).mpr ((closedAdj_flags f g).mpr hb))))

private theorem sameClosedNeighborhood_flags (i : Fin K) (f g : Flag I)
    (h : @SameClosedNeighborhood P B I K (.inr f) (.inr g)) : f = g := by
  have hb := (closedAdj_flags f g).mp ((h (.inr g)).mpr (Or.inl rfl))
  have hp : f.val.1 = g.val.1 :=
    (closedAdj_flag_point g (f.val.1, i)).mp
      ((h (.inl (f.val.1, i))).mp ((closedAdj_flag_point f (f.val.1, i)).mpr rfl))
  exact Subtype.ext (Prod.ext hp hb)

private theorem flag_in_triangle (h : ThreePoints I) (f : Flag I) :
    @InTriangle P B I K (.inr f) := by
  obtain ⟨g, j, hfg, hfj, hpg, hpj, hgj⟩ := different_flags_in_block h f
  refine ⟨.inr g, .inr j, ⟨hfg, ?_⟩, ⟨hfj, ?_⟩, ⟨hfg.symm.trans hfj, ?_⟩⟩
  · exact fun e => hpg (congrArg (fun a : Flag I => a.val.1) e)
  · exact fun e => hpj (congrArg (fun a : Flag I => a.val.1) e)
  · exact fun e => hgj (congrArg (fun a : Flag I => a.val.1) e)

private theorem point_not_in_triangle (x : P × Fin 1) :
    ¬ @InTriangle P B I 1 (.inl x) := by
  rintro ⟨y | f, z | g, hxy, hxz, hyz⟩
  · exact hxy.2 (Prod.ext hxy.1 (Subsingleton.elim _ _))
  · exact hxy.2 (Prod.ext hxy.1 (Subsingleton.elim _ _))
  · exact hxz.2 (Prod.ext hxz.1 (Subsingleton.elim _ _))
  · change x.1 = f.val.1 at hxy
    exact hyz.2 (Subtype.ext (Prod.ext (hxy.symm.trans hxz) hyz.1))

private theorem map_sameClosedNeighborhood (a : graph I K ≃g graph I K)
    (x y : Vertex I K) : SameClosedNeighborhood (a x) (a y) ↔
      SameClosedNeighborhood x y := by
  have mapClosed (u v : Vertex I K) : ClosedAdj (a u) (a v) ↔ ClosedAdj u v :=
    or_congr a.injective.eq_iff a.map_rel_iff
  constructor
  · intro h z
    exact (mapClosed x z).symm.trans ((h (a z)).trans (mapClosed y z))
  · intro h z
    obtain ⟨w, rfl⟩ := a.surjective z
    exact (mapClosed x w).trans ((h w).trans (mapClosed y w).symm)

private theorem map_inTriangle (a : graph I K ≃g graph I K) (x : Vertex I K) :
    InTriangle (a x) ↔ InTriangle x := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    obtain ⟨y, rfl⟩ := a.surjective u
    obtain ⟨z, rfl⟩ := a.surjective v
    exact ⟨y, z, a.map_rel_iff.mp hu, a.map_rel_iff.mp hv, a.map_rel_iff.mp huv⟩
  · rintro ⟨y, z, hy, hz, hyz⟩
    exact ⟨a y, a z, a.map_rel_iff.mpr hy, a.map_rel_iff.mpr hz, a.map_rel_iff.mpr hyz⟩

private def IsPoint : Vertex I K → Prop
  | .inl _ => True
  | .inr _ => False

private theorem isPoint_iff_has_twin (h : ThreePoints I) (hK : 2 ≤ K) (x : Vertex I K) :
    IsPoint x ↔ ∃ y, x ≠ y ∧ SameClosedNeighborhood x y := by
  cases x with
  | inl x =>
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    let i : Fin K := ⟨0, by omega⟩
    let j : Fin K := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have ine (t : Fin K) (ht : x.2 ≠ t) :
        Sum.inl x ≠ (Sum.inl (x.1, t) : Vertex I K) :=
      fun e => ht (congrArg Prod.snd (Sum.inl.inj e))
    by_cases hx : x.2 = i
    · exact ⟨.inl (x.1, j), ine j (hx.trans_ne hij),
        (sameClosedNeighborhood_points _ _).mpr rfl⟩
    · exact ⟨.inl (x.1, i), ine i hx, (sameClosedNeighborhood_points _ _).mpr rfl⟩
  | inr f =>
    refine ⟨False.elim, ?_⟩
    rintro ⟨y | g, hn, he⟩
    · exact not_sameClosedNeighborhood_point_flag h y f (fun z => (he z).symm)
    · exact hn (congrArg Sum.inr (sameClosedNeighborhood_flags ⟨0, by omega⟩ f g he))

private theorem map_isPoint (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (x : Vertex I K) : IsPoint (a x) ↔ IsPoint x := by
  by_cases h1 : K = 1
  · subst K
    have criterion (z : Vertex I 1) : IsPoint z ↔ ¬ InTriangle z := by
      cases z with
      | inl y => exact ⟨fun _ => point_not_in_triangle y, fun _ => trivial⟩
      | inr f => exact ⟨False.elim, fun hn => hn (flag_in_triangle h f)⟩
    rw [criterion, criterion, map_inTriangle]
  · have h2 : 2 ≤ K := by omega
    rw [isPoint_iff_has_twin h h2, isPoint_iff_has_twin h h2]
    constructor
    · rintro ⟨z, hn, he⟩
      obtain ⟨y, rfl⟩ := a.surjective z
      exact ⟨y, fun e => hn (congrArg a e), (map_sameClosedNeighborhood a x y).mp he⟩
    · rintro ⟨y, hn, he⟩
      exact ⟨a y, fun e => hn (a.injective e), (map_sameClosedNeighborhood a x y).mpr he⟩

end D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
