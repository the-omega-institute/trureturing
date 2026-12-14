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

Carlos E. Frasser, *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*,
arXiv:2612.17499v1, Definition 3.1 (Definition 2.2 for `K = 1`), Theorem 4.1,
and §6.5, Problem 3. DOI: https://doi.org/10.48550/arXiv.2612.17499.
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

/-- An automorphism of the two-sorted incidence relation. -/
@[ext]
structure IncidencePerm (I : P → B → Prop) where
  point : Equiv.Perm P
  block : Equiv.Perm B
  preserves : ∀ p b, I (point p) (block b) ↔ I p b

/-- Incidence automorphism and one coordinate permutation at each source point. -/
@[ext]
structure AutomorphismData (I : P → B → Prop) (K : ℕ) where
  incidence : IncidencePerm I
  coordinate : P → Equiv.Perm (Fin K)

namespace AutomorphismData

/-- Lift a design automorphism with identity coordinate permutations. -/
def ofIncidence (s : IncidencePerm I) : AutomorphismData I K :=
  ⟨s, fun _ => Equiv.refl _⟩

/-- Compose the two actions, applying `second` first. -/
def comp (first second : AutomorphismData I K) : AutomorphismData I K where
  incidence :=
    ⟨second.incidence.point.trans first.incidence.point,
      second.incidence.block.trans first.incidence.block,
      fun p b => (first.incidence.preserves _ _).trans (second.incidence.preserves p b)⟩
  coordinate p := (second.coordinate p).trans (first.coordinate (second.incidence.point p))

private def pointPerm (d : AutomorphismData I K) : Equiv.Perm (P × Fin K) :=
  (Equiv.sigmaEquivProd P (Fin K)).symm.trans
    ((Equiv.sigmaCongr d.incidence.point d.coordinate).trans (Equiv.sigmaEquivProd P (Fin K)))

private def flagPerm (s : IncidencePerm I) : Equiv.Perm (Flag I) :=
  (s.point.prodCongr s.block).subtypeEquiv preservesPair
where
  preservesPair (x : P × B) :
      I x.1 x.2 ↔ I ((s.point.prodCongr s.block) x).1 ((s.point.prodCongr s.block) x).2 :=
    (s.preserves x.1 x.2).symm

/-- Act on both vertex sorts with the given incidence and coordinate permutations. -/
def lift (d : AutomorphismData I K) : graph I K ≃g graph I K where
  toEquiv := d.pointPerm.sumCongr (flagPerm d.incidence)
  map_rel_iff' := by
    rintro (x | f) (y | g)
    · change (d.incidence.point x.1 = d.incidence.point y.1 ∧
          d.pointPerm x ≠ d.pointPerm y) ↔ x.1 = y.1 ∧ x ≠ y
      exact and_congr d.incidence.point.injective.eq_iff
        (not_congr d.pointPerm.injective.eq_iff)
    · exact d.incidence.point.injective.eq_iff
    · exact d.incidence.point.injective.eq_iff
    · change (d.incidence.block f.val.2 = d.incidence.block g.val.2 ∧
          flagPerm d.incidence f ≠ flagPerm d.incidence g) ↔ f.val.2 = g.val.2 ∧ f ≠ g
      exact and_congr d.incidence.block.injective.eq_iff
        (not_congr (flagPerm d.incidence).injective.eq_iff)

/-- The coordinate at `p` in a composite is the second map at `p`, followed by
the first map at the image of `p` under the second point permutation. -/
theorem lift_comp (first second : AutomorphismData I K) :
    lift (comp first second) = (lift first).comp (lift second) := by
  apply RelIso.ext
  rintro (x | f)
  · rfl
  · rfl

end AutomorphismData

private def pointRestriction (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (x : P × Fin K) : P × Fin K :=
  match ha : a (.inl x) with
  | .inl y => y
  | .inr f => False.elim (show IsPoint (.inr f : Vertex I K) from
      ha ▸ (map_isPoint h hK a (.inl x)).mpr trivial)

private theorem pointRestriction_apply (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (x : P × Fin K) :
    a (.inl x) = .inl (pointRestriction h hK a x) := by
  unfold pointRestriction
  split
  · assumption
  · rename_i f hf
    have hp := (map_isPoint h hK a (.inl x)).mpr trivial
    rw [hf] at hp
    exact hp.elim

private def flagRestriction (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (f : Flag I) : Flag I :=
  match ha : a (.inr f) with
  | .inl _ => False.elim ((map_isPoint h hK a (.inr f)).mp (ha ▸ trivial))
  | .inr g => g

private theorem flagRestriction_apply (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (f : Flag I) :
    a (.inr f) = .inr (flagRestriction h hK a f) := by
  unfold flagRestriction
  split
  · rename_i x hx
    exact ((map_isPoint h hK a (.inr f)).mp (hx ▸ trivial)).elim
  · assumption

private def pointRestrictionPerm (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) : Equiv.Perm (P × Fin K) where
  toFun := pointRestriction h hK a
  invFun := pointRestriction h hK a.symm
  left_inv x := Sum.inl.inj (by
    rw [← pointRestriction_apply, ← pointRestriction_apply, RelIso.symm_apply_apply])
  right_inv x := Sum.inl.inj (by
    rw [← pointRestriction_apply, ← pointRestriction_apply, RelIso.apply_symm_apply])

private def flagRestrictionPerm (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) : Equiv.Perm (Flag I) where
  toFun := flagRestriction h hK a
  invFun := flagRestriction h hK a.symm
  left_inv f := Sum.inr.inj (by
    rw [← flagRestriction_apply, ← flagRestriction_apply, RelIso.symm_apply_apply])
  right_inv f := Sum.inr.inj (by
    rw [← flagRestriction_apply, ← flagRestriction_apply, RelIso.apply_symm_apply])

private theorem pointRestriction_fiber (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (x y : P × Fin K) :
    (pointRestrictionPerm h hK a x).1 = (pointRestrictionPerm h hK a y).1 ↔ x.1 = y.1 := by
  change (pointRestriction h hK a x).1 = (pointRestriction h hK a y).1 ↔ _
  rw [← sameClosedNeighborhood_points, ← pointRestriction_apply, ← pointRestriction_apply,
    map_sameClosedNeighborhood, sameClosedNeighborhood_points]

private theorem flagRestriction_block (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) (f g : Flag I) :
    (flagRestrictionPerm h hK a f).val.2 = (flagRestrictionPerm h hK a g).val.2 ↔
      f.val.2 = g.val.2 := by
  have mapClosed : ClosedAdj (a (.inr f)) (a (.inr g)) ↔ ClosedAdj (.inr f) (.inr g) :=
    or_congr a.injective.eq_iff a.map_rel_iff
  rw [flagRestriction_apply h hK a f, flagRestriction_apply h hK a g,
    closedAdj_flags, closedAdj_flags] at mapClosed
  exact mapClosed

/-- Descend a permutation to the labels of the fibers of a surjection. -/
private noncomputable def descend {X Y : Type*} (e : Equiv.Perm X) (label : X → Y)
    (rep : Y → X) (hrep : ∀ y, label (rep y) = y)
    (h : ∀ x y, label (e x) = label (e y) ↔ label x = label y) : Equiv.Perm Y :=
  Equiv.ofBijective (fun y => label (e (rep y))) ⟨by
    intro y z he
    simpa only [hrep] using (h _ _).mp he, by
    intro y
    refine ⟨label (e.symm (rep y)), ?_⟩
    rw [← hrep y, ← e.apply_symm_apply (rep y)]
    apply (h _ _).mpr
    simp only [hrep, Equiv.apply_symm_apply]⟩

private theorem descend_apply_label {X Y : Type*} (e : Equiv.Perm X) (label : X → Y)
    (rep : Y → X) (hrep : ∀ y, label (rep y) = y)
    (h : ∀ x y, label (e x) = label (e y) ↔ label x = label y) (x : X) :
    descend e label rep hrep h (label x) = label (e x) :=
  (h _ _).mpr (hrep (label x))

private noncomputable def fiberPerm {A X : Type*} (e : Equiv.Perm (A × X)) (s : Equiv.Perm A)
    (hs : ∀ x, s x.1 = (e x).1) (p : A) : Equiv.Perm X :=
  Equiv.ofBijective (fun i => (e (p, i)).2) ⟨by
    intro i j hij
    exact congrArg Prod.snd
      (e.injective (Prod.ext ((hs (p, i)).symm.trans (hs (p, j))) hij)), by
    intro j
    obtain ⟨⟨q, i⟩, he⟩ := e.surjective (s p, j)
    have hqp : q = p := s.injective ((hs (q, i)).trans (congrArg Prod.fst he))
    subst q
    exact ⟨i, congrArg Prod.snd he⟩⟩

private noncomputable def recover (h : ThreePoints I) (hK : 0 < K)
    (a : graph I K ≃g graph I K) : {d : AutomorphismData I K // d.lift = a} := by
  let i : Fin K := ⟨0, hK⟩
  let pointRep (p : P) : P × Fin K := (p, i)
  have blockNonempty (b : B) : ∃ p, I p b := by
    obtain ⟨p, _, _, hp, _⟩ := h b
    exact ⟨p, hp⟩
  let blockRep (b : B) : Flag I := ⟨((blockNonempty b).choose, b), (blockNonempty b).choose_spec⟩
  let eP := pointRestrictionPerm h hK a
  let eB := flagRestrictionPerm h hK a
  let s := descend eP Prod.fst pointRep (fun _ => rfl) (pointRestriction_fiber h hK a)
  let t := descend eB (fun f => f.val.2) blockRep (fun _ => rfl) (flagRestriction_block h hK a)
  have hs (x : P × Fin K) : s x.1 = (eP x).1 :=
    descend_apply_label eP Prod.fst pointRep (fun _ => rfl) _ x
  have ht (f : Flag I) : t f.val.2 = (eB f).val.2 :=
    descend_apply_label eB (fun f => f.val.2) blockRep (fun _ => rfl) _ f
  have hp (f : Flag I) : s f.val.1 = (eB f).val.1 := by
    rw [hs (f.val.1, i)]
    have hadj := a.map_adj_iff.mpr (show (graph I K).Adj (.inl (f.val.1, i)) (.inr f) from rfl)
    rwa [pointRestriction_apply h hK a, flagRestriction_apply h hK a] at hadj
  have preserves (p : P) (b : B) : I (s p) (t b) ↔ I p b := by
    constructor
    · intro hpt
      obtain ⟨f, hf⟩ := eB.surjective ⟨(s p, t b), hpt⟩
      have hfp : (eB f).val.1 = s p := congrArg (fun g : Flag I => g.val.1) hf
      have hfb : (eB f).val.2 = t b := by rw [hf]
      have ep : f.val.1 = p := s.injective ((hp f).trans hfp)
      have eb : f.val.2 = b := t.injective ((ht f).trans hfb)
      simpa only [ep, eb] using f.property
    · intro hpb
      let f : Flag I := ⟨(p, b), hpb⟩
      rw [hp f, ht f]
      exact (eB f).property
  refine ⟨⟨⟨s, t, preserves⟩, fiberPerm eP s hs⟩, ?_⟩
  apply RelIso.ext
  rintro (x | f)
  · rw [pointRestriction_apply h hK a x]
    exact congrArg Sum.inl (Prod.ext (hs x) rfl)
  · rw [flagRestriction_apply h hK a f]
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (hp f) (ht f)))

private theorem lift_injective (h : ThreePoints I) (hK : 0 < K) :
    Function.Injective (AutomorphismData.lift (I := I) (K := K)) := by
  intro d e he
  have points (p : P) (i : Fin K) :
      (d.incidence.point p, d.coordinate p i) = (e.incidence.point p, e.coordinate p i) :=
    Sum.inl.inj (congrArg (fun a : graph I K ≃g graph I K => a (.inl (p, i))) he)
  have pointEq : d.incidence.point = e.incidence.point :=
    Equiv.ext fun p => congrArg Prod.fst (points p ⟨0, hK⟩)
  have blockEq : d.incidence.block = e.incidence.block := by
    apply Equiv.ext
    intro b
    obtain ⟨p, _, _, hp, _⟩ := h b
    let f : Flag I := ⟨(p, b), hp⟩
    exact congrArg (fun g : Flag I => g.val.2)
      (Sum.inr.inj (congrArg (fun a : graph I K ≃g graph I K => a (.inr f)) he))
  apply AutomorphismData.ext
  · exact IncidencePerm.ext pointEq blockEq
  · funext p
    exact Equiv.ext fun i => congrArg Prod.snd (points p i)

/-- Every automorphism has exactly one incidence automorphism and family of
coordinate permutations that induce it. -/
theorem classification (h : ThreePoints I) (hK : 0 < K) (a : graph I K ≃g graph I K) :
    ∃! d : AutomorphismData I K, d.lift = a := by
  obtain ⟨d, hd⟩ := recover h hK a
  exact ⟨d, hd, fun _ he => lift_injective h hK (he.trans hd.symm)⟩

end D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
