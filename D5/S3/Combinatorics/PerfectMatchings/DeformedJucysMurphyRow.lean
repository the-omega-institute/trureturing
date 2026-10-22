/- GID: D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyRow
   generality: I
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyRow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyCharge]
   utility: none
   digest: Exact complete-partition occurrence row and C1 for the literal native operator. -/

import D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyCharge
import D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch
import Mathlib.Order.Partition.Finpartition
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Choose.Cast

/-! Native coset types retain all identity-edge components. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyRow

open Equiv
open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation
open D5.S3.Combinatorics.PerfectMatchings.InvolutionOrbitSplit
open D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyWalk
open D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyCharge
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The lower endpoint of the h-th literal identity edge. -/
def edgeVertex {k : ℕ} (h : Fin k) : Fin (2 * k) := ⟨2 * h.val, by omega⟩

/-- The identity edge containing a native vertex. -/
def edgeIndex {k : ℕ} (x : Fin (2 * k)) : Fin k := ⟨x.val / 2, by omega⟩

private theorem vertex_on_identity_edge {k : ℕ} (x : Fin (2 * k)) :
    x = edgeVertex (edgeIndex x) ∨ x = (e k).val (edgeVertex (edgeIndex x)) := by
  by_cases hx : x.val % 2 = 0
  · left
    apply Fin.ext
    change x.val = 2 * (x.val / 2)
    omega
  · right
    apply Fin.ext
    change x.val = if (2 * (x.val / 2)) % 2 = 0 then 2 * (x.val / 2) + 1
      else 2 * (x.val / 2) - 1
    simp only [Nat.mul_mod_right, if_true]
    omega

private instance componentSymmetric {k : ℕ} (p : P k) : Std.Symm (Component p) := by
  haveI : Std.Symm (fun u v : Fin (2 * k) =>
      matchingPerm p u = v ∨ matchingPerm (e k) u = v) := ⟨by
    intro u v huv
    rcases huv with hp | he
    · left
      rw [← hp]
      exact p.property.1 u
    · right
      rw [← he]
      exact (e k).property.1 u⟩
  change Std.Symm (Relation.ReflTransGen (fun u v =>
    matchingPerm p u = v ∨ matchingPerm (e k) u = v))
  infer_instance

private theorem vertex_connected_edge {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    Component p x (edgeVertex (edgeIndex x)) := by
  rcases vertex_on_identity_edge x with hx | hx
  · exact (congrArg (fun z => Component p z (edgeVertex (edgeIndex x))) hx).mpr .refl
  · have he : Component p (edgeVertex (edgeIndex x)) x := by
      apply (congrArg (Component p (edgeVertex (edgeIndex x))) hx).mpr
      exact .single (Or.inr rfl)
    exact symm he

private theorem component_symm {k : ℕ} (p : P k) {x y : Fin (2 * k)}
    (h : Component p x y) : Component p y x := by
  exact symm h

/-- Native connectivity restricted to the identity edges. -/
def edgeSetoid {k : ℕ} (p : P k) : Setoid (Fin k) where
  r h i := Component p (edgeVertex h) (edgeVertex i)
  iseqv := {
    refl := fun _ => .refl
    symm := by
      intro h i hi
      exact symm hi
    trans := fun hhi hij => hhi.trans hij }

/-- Each part is an actual component's set of identity-edge occurrences. -/
noncomputable def edgeComponents {k : ℕ} (p : P k) :
    Finpartition (Finset.univ : Finset (Fin k)) :=
  Finpartition.ofSetoid (edgeSetoid p)

/-- Complete coset type: count identity edges in every native component.
Doubled edges give singleton parts, so parts of size one are retained. -/
noncomputable def ct {k : ℕ} (p : P k) : Nat.Partition k where
  parts := (edgeComponents p).parts.val.map Finset.card
  parts_pos := by
    intro r hr
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hr
    exact Finset.card_pos.mpr ((edgeComponents p).nonempty_of_mem_parts hC)
  parts_sum := by
    have hs := (edgeComponents p).sum_card_parts
    rw [← Finset.sum_eq_multiset_sum]
    simpa only [Finset.card_univ, Fintype.card_fin] using hs

private theorem component_iff_edge_components {k : ℕ} (p : P k) (x y : Fin (2 * k)) :
    Component p x y ↔ (edgeSetoid p).r (edgeIndex x) (edgeIndex y) := by
  constructor
  · intro h
    exact (component_symm p (vertex_connected_edge p x)).trans
      (h.trans (vertex_connected_edge p y))
  · intro h
    exact (vertex_connected_edge p x).trans
      (h.trans (component_symm p (vertex_connected_edge p y)))

private theorem edge_component_membership {k : ℕ} (p : P k) (h i : Fin k) :
    i ∈ (edgeComponents p).part h ↔ Component p (edgeVertex h) (edgeVertex i) := by
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Both literal endpoints of an identity edge; the second coordinate is the parity. -/
def edgeEndpoint {k : ℕ} (h : Fin k) (eps : Fin 2) : Fin (2 * k) :=
  ⟨eps.val + 2 * h.val, by omega⟩

private theorem edgeIndex_endpoint {k : ℕ} (h : Fin k) (eps : Fin 2) :
    edgeIndex (edgeEndpoint h eps) = h := by
  apply Fin.ext
  dsimp [edgeIndex, edgeEndpoint]
  omega

private theorem edgeIndex_vertex {k : ℕ} (h : Fin k) :
    edgeIndex (edgeVertex h) = h := by
  apply Fin.ext
  dsimp [edgeIndex, edgeVertex]
  omega

private noncomputable def componentCoordinates {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    {y : Fin (2 * k) // Component p x y} ≃
      {h : Fin k // h ∈ (edgeComponents p).part (edgeIndex x)} × Fin 2 where
  toFun y := (⟨edgeIndex y.val, (edge_component_membership p _ _).mpr
    ((component_iff_edge_components p x y.val).mp y.property)⟩,
    ⟨y.val.val % 2, Nat.mod_lt _ (by omega)⟩)
  invFun he := ⟨edgeEndpoint he.1.val he.2,
    (component_iff_edge_components p x _).mpr (by
      rw [edgeIndex_endpoint]
      exact (edge_component_membership p _ _).mp he.1.property)⟩
  left_inv y := by
    apply Subtype.ext
    apply Fin.ext
    dsimp [edgeEndpoint, edgeIndex]
    omega
  right_inv he := by
    apply Prod.ext
    · apply Subtype.ext
      exact edgeIndex_endpoint _ _
    · apply Fin.ext
      dsimp [edgeEndpoint]
      omega

private theorem component_card {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    Fintype.card {y : Fin (2 * k) // Component p x y} =
      2 * ((edgeComponents p).part (edgeIndex x)).card := by
  classical
  rw [Fintype.card_congr (componentCoordinates p x), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, Nat.mul_comm]

private theorem endpoint_surjective {k : ℕ} (x : Fin (2 * k)) :
    ∃ (h : Fin k) (eps : Fin 2), edgeEndpoint h eps = x := by
  refine ⟨edgeIndex x, ⟨x.val % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  apply Fin.ext
  dsimp [edgeEndpoint, edgeIndex]
  omega

private theorem identity_endpoint_zero {k : ℕ} (h : Fin k) :
    (e k).val (edgeEndpoint h 0) = edgeEndpoint h 1 := by
  apply Fin.ext
  change (if (0 + 2 * h.val) % 2 = 0 then 0 + 2 * h.val + 1
    else 0 + 2 * h.val - 1) = 1 + 2 * h.val
  simp [Nat.mul_mod_right, Nat.add_comm]

private theorem identity_endpoint_one {k : ℕ} (h : Fin k) :
    (e k).val (edgeEndpoint h 1) = edgeEndpoint h 0 := by
  rw [← identity_endpoint_zero, (e k).property.1]

private def orientedMap {k : ℕ} (sigma : Perm (Fin k)) (x : Fin (2 * k)) : Fin (2 * k) :=
  if x.val % 2 = 0 then edgeEndpoint (sigma (edgeIndex x)) 1
  else edgeEndpoint (sigma.symm (edgeIndex x)) 0

private theorem orientedMap_zero {k : ℕ} (sigma : Perm (Fin k)) (h : Fin k) :
    orientedMap sigma (edgeEndpoint h 0) = edgeEndpoint (sigma h) 1 := by
  simp only [orientedMap, edgeIndex_endpoint]
  have he : (edgeEndpoint h 0).val % 2 = 0 := by
    dsimp [edgeEndpoint]
    omega
  rw [if_pos he]

private theorem orientedMap_one {k : ℕ} (sigma : Perm (Fin k)) (h : Fin k) :
    orientedMap sigma (edgeEndpoint h 1) = edgeEndpoint (sigma.symm h) 0 := by
  simp only [orientedMap, edgeIndex_endpoint]
  have he : ¬ (edgeEndpoint h 1).val % 2 = 0 := by
    dsimp [edgeEndpoint]
    omega
  rw [if_neg he]

/-- An actual native matching attached to an arbitrary edge permutation.
The two orientations use sigma and its inverse, including fixed edges. -/
private def oriented {k : ℕ} (sigma : Perm (Fin k)) : P k := ⟨orientedMap sigma, by
  constructor
  · intro x
    obtain ⟨h, eps, rfl⟩ := endpoint_surjective x
    fin_cases eps
    · change orientedMap sigma (orientedMap sigma (edgeEndpoint h 0)) = edgeEndpoint h 0
      rw [orientedMap_zero, orientedMap_one, sigma.symm_apply_apply]
    · change orientedMap sigma (orientedMap sigma (edgeEndpoint h 1)) = edgeEndpoint h 1
      rw [orientedMap_one, orientedMap_zero, sigma.apply_symm_apply]
  · intro x heq
    obtain ⟨h, eps, rfl⟩ := endpoint_surjective x
    fin_cases eps
    · change orientedMap sigma (edgeEndpoint h 0) = edgeEndpoint h 0 at heq
      rw [orientedMap_zero] at heq
      have hv := congrArg Fin.val heq
      dsimp [edgeEndpoint] at hv
      omega
    · change orientedMap sigma (edgeEndpoint h 1) = edgeEndpoint h 1 at heq
      rw [orientedMap_one] at heq
      have hv := congrArg Fin.val heq
      dsimp [edgeEndpoint] at hv
      omega⟩

private theorem oriented_edge_step {k : ℕ} (sigma : Perm (Fin k)) (h : Fin k) :
    Component (oriented sigma) (edgeEndpoint h 0) (edgeEndpoint (sigma h) 0) := by
  apply Relation.ReflTransGen.trans
    (show Component (oriented sigma) (edgeEndpoint h 0) (edgeEndpoint (sigma h) 1) from
      .single (Or.inl (orientedMap_zero sigma h)))
  exact .single (Or.inr (identity_endpoint_one (sigma h)))

private theorem oriented_index_step {k : ℕ} (sigma : Perm (Fin k)) (x : Fin (2 * k)) :
    sigma.SameCycle (edgeIndex x) (edgeIndex ((oriented sigma).val x)) := by
  obtain ⟨h, eps, rfl⟩ := endpoint_surjective x
  fin_cases eps
  · change sigma.SameCycle (edgeIndex (edgeEndpoint h 0))
      (edgeIndex (orientedMap sigma (edgeEndpoint h 0)))
    rw [orientedMap_zero, edgeIndex_endpoint, edgeIndex_endpoint]
    exact (Perm.SameCycle.refl sigma h).apply_right
  · change sigma.SameCycle (edgeIndex (edgeEndpoint h 1))
      (edgeIndex (orientedMap sigma (edgeEndpoint h 1)))
    rw [orientedMap_one, edgeIndex_endpoint, edgeIndex_endpoint]
    exact (Perm.SameCycle.refl sigma h).symm_apply_right

/-- The original class indicator, on literal native partner maps. -/
noncomputable def indicator {K : Type*} [Zero K] [One K] {k : ℕ}
    (lam : Nat.Partition k) (p : P k) : K := if ct p = lam then 1 else 0

/-- The exact sum J_1+...+J_k; Fin k indexes i-1. -/
noncomputable def S {K : Type*} [CommRing K] (b : K) (k : ℕ) :
    (P k → K) →ₗ[K] (P k → K) := ∑ i : Fin k, J b k (i.val + 1)

/-- The two earlier endpoints in the native J_(q+1) summation. -/
def earlierVertex {k : ℕ} (q : Fin k) (h : Fin q.val) (eps : Fin 2) : Fin (2 * k) :=
  ⟨eps.val + 2 * h.val, by omega⟩

private theorem earlier_identity_partner {k : ℕ} (q : Fin k) (h : Fin q.val) :
    (e k).val (earlierVertex q h 0) = earlierVertex q h 1 := by
  apply Fin.ext
  change (if (0 + 2 * h.val) % 2 = 0 then 0 + 2 * h.val + 1
    else 0 + 2 * h.val - 1) = 1 + 2 * h.val
  simp [Nat.mul_mod_right, Nat.add_comm]

private theorem J_pair_expansion {K : Type*} [CommRing K] (b : K) {k : ℕ}
    (q : Fin k) (f : P k → K) (p : P k) :
    J b k (q.val + 1) f p = ∑ h : Fin q.val,
      (weight b p (earlierVertex q h 0) (edgeVertex q) *
        f (act (earlierVertex q h 0) (edgeVertex q) p) +
       weight b p (earlierVertex q h 1) (edgeVertex q) *
        f (act (earlierVertex q h 1) (edgeVertex q) p)) := by
  have hi : 0 < q.val + 1 ∧ q.val + 1 ≤ k := by omega
  change (if hi : 0 < q.val + 1 ∧ q.val + 1 ≤ k then
    ∑ a : Fin (2 * (q.val + 1) - 2),
      weight b p ⟨a.val, by omega⟩ ⟨2 * (q.val + 1) - 2, by omega⟩ *
        f (act ⟨a.val, by omega⟩ ⟨2 * (q.val + 1) - 2, by omega⟩ p)
    else 0) = _
  rw [dif_pos hi]
  have hsize : 2 * (q.val + 1) - 2 = 2 * q.val := by omega
  simp only [hsize]
  let F : Fin (2 * q.val) → K := fun a =>
    weight b p ⟨a.val, by omega⟩ (edgeVertex q) *
      f (act ⟨a.val, by omega⟩ (edgeVertex q) p)
  change (∑ a, F a) = _
  let equiv : Fin q.val × Fin 2 ≃ Fin (2 * q.val) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm q.val 2))
  rw [← equiv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fin.sum_univ_two]
  rfl

private theorem sameCycle_partner_excluded {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    ¬ (matchingPerm p * matchingPerm (e k)).SameCycle x (p.val x) := by
  exact (fixedPointFree_iff_rotation_separation (matchingPerm p) (matchingPerm (e k))
    p.property.1 (e k).property.1).mp ⟨p.property.2, (e k).property.2⟩ x

private theorem charge_partner {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    charge p (p.val x) = !(charge p x) := by
  classical
  let R := matchingPerm p * matchingPerm (e k)
  obtain ⟨m, hm, _, hcharge⟩ := charge_maximum_characterization p x
  have hx : Component p x x := .refl
  have hp : Component p x (p.val x) := .single (Or.inl rfl)
  rw [hcharge _ hp, hcharge _ hx]
  have hsplit : R.SameCycle x m ∨ R.SameCycle (p.val x) m :=
    (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 x m).mp hm
  have hsep : ¬ R.SameCycle x (p.val x) := sameCycle_partner_excluded p x
  rcases hsplit with h | h
  · have hn : ¬ R.SameCycle (p.val x) m := fun h' => hsep (h.trans h'.symm)
    simp [R] at h hn ⊢
    simp_all
  · have hn : ¬ R.SameCycle x m := fun h' => hsep (h'.trans h.symm)
    simp_all [R]

private theorem charge_identity_partner {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    charge p ((e k).val x) = !(charge p x) := by
  classical
  let R := matchingPerm p * matchingPerm (e k)
  obtain ⟨m, hm, _, hcharge⟩ := charge_maximum_characterization p x
  have hx : Component p x x := .refl
  have he : Component p x ((e k).val x) := .single (Or.inr rfl)
  rw [hcharge _ he, hcharge _ hx]
  have hep : R.SameCycle ((e k).val x) (p.val x) := by
    have h := (Perm.SameCycle.refl R ((e k).val x)).apply_right
    change R.SameCycle ((e k).val x) (p.val ((e k).val ((e k).val x))) at h
    rwa [(e k).property.1 x] at h
  have hsplit : R.SameCycle x m ∨ R.SameCycle (p.val x) m :=
    (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 x m).mp hm
  have hsep : ¬ R.SameCycle x (p.val x) := sameCycle_partner_excluded p x
  rcases hsplit with h | h
  · have hn : ¬ R.SameCycle ((e k).val x) m :=
      fun h' => hsep (h.trans h'.symm |>.trans hep)
    simp_all [R]
  · have hh : R.SameCycle ((e k).val x) m := hep.trans h
    have hn : ¬ R.SameCycle x m := fun h' => hsep (h'.trans h.symm)
    simp_all [R]

private theorem charge_of_sameCycle {k : ℕ} (p : P k) {x y : Fin (2 * k)}
    (h : (matchingPerm p * matchingPerm (e k)).SameCycle x y) :
    charge p x = charge p y := by
  have hc : Component p x y :=
    (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 x y).mpr (Or.inl h)
  obtain ⟨m, _, _, hcharge⟩ := charge_maximum_characterization p x
  rw [hcharge x .refl, hcharge y hc]
  have hi : (matchingPerm p * matchingPerm (e k)).SameCycle x m ↔
      (matchingPerm p * matchingPerm (e k)).SameCycle y m :=
    ⟨fun hm => h.symm.trans hm, fun hm => h.trans hm⟩
  simp only [hi]

private theorem same_charge_iff {k : ℕ} (p : P k) {x y : Fin (2 * k)}
    (hc : Component p x y) : charge p x = charge p y ↔
      (matchingPerm p * matchingPerm (e k)).SameCycle x y := by
  constructor
  · intro heq
    rcases (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 x y).mp hc with h | h
    · exact h
    · have hy := charge_of_sameCycle p h
      change charge p (p.val x) = charge p y at hy
      rw [charge_partner] at hy
      rw [← heq] at hy
      cases charge p x <;> simp_all
  · exact charge_of_sameCycle p

private theorem edgeIndex_identity_partner {k : ℕ} (x : Fin (2 * k)) :
    edgeIndex ((e k).val x) = edgeIndex x := by
  apply Fin.ext
  change (if x.val % 2 = 0 then x.val + 1 else x.val - 1) / 2 = x.val / 2
  split <;> omega

private theorem oriented_components {k : ℕ} (sigma : Perm (Fin k))
    (x y : Fin (2 * k)) : Component (oriented sigma) x y ↔
      sigma.SameCycle (edgeIndex x) (edgeIndex y) := by
  constructor
  · intro hc
    induction hc with
    | refl => exact Perm.SameCycle.refl _ _
    | @tail u v h huv ih =>
      apply ih.trans
      rcases huv with hp | he
      · change (oriented sigma).val u = v at hp
        rw [← hp]
        exact oriented_index_step sigma u
      · change (e k).val u = v at he
        rw [← he, edgeIndex_identity_partner]
  · intro hc
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    have hpath : ∀ m : ℕ, Component (oriented sigma)
        (edgeEndpoint (edgeIndex x) 0)
        (edgeEndpoint ((sigma ^ m) (edgeIndex x)) 0) := by
      intro m
      induction m with
      | zero => exact .refl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (oriented_edge_step sigma ((sigma ^ m) (edgeIndex x)))
    have hp := hpath n
    rw [hn] at hp
    have hp' : Component (oriented sigma)
        (edgeVertex (edgeIndex x)) (edgeVertex (edgeIndex y)) := by
      simpa only [edgeEndpoint, edgeVertex, Fin.val_zero, zero_add] using hp
    exact (vertex_connected_edge (oriented sigma) x).trans
      (hp'.trans (component_symm (oriented sigma) (vertex_connected_edge (oriented sigma) y)))

private theorem oriented_edgeSetoid {k : ℕ} (sigma : Perm (Fin k)) :
    edgeSetoid (oriented sigma) = Perm.SameCycle.setoid sigma := by
  apply Setoid.ext
  intro h i
  change Component (oriented sigma) (edgeVertex h) (edgeVertex i) ↔ sigma.SameCycle h i
  rw [oriented_components, edgeIndex_vertex, edgeIndex_vertex]

private theorem ct_oriented {k : ℕ} (sigma : Perm (Fin k)) :
    (ct (oriented sigma)).parts =
      (Finpartition.ofSetoid (Perm.SameCycle.setoid sigma)).parts.val.map Finset.card := by
  change (Finpartition.ofSetoid (edgeSetoid (oriented sigma))).parts.val.map Finset.card = _
  rw [oriented_edgeSetoid]

private theorem edgeIndex_charge_injective {k : ℕ} (p : P k) {x y : Fin (2 * k)}
    (hi : edgeIndex x = edgeIndex y) (hc : charge p x = charge p y) : x = y := by
  have he : edgeVertex (edgeIndex x) = edgeVertex (edgeIndex y) := congrArg edgeVertex hi
  rcases vertex_on_identity_edge x with hx | hx <;>
    rcases vertex_on_identity_edge y with hy | hy
  · exact hx.trans (he.trans hy.symm)
  · have hc' : charge p (edgeVertex (edgeIndex x)) =
        charge p ((e k).val (edgeVertex (edgeIndex y))) :=
      (congrArg (charge p) hx).symm.trans (hc.trans (congrArg (charge p) hy))
    rw [he, charge_identity_partner] at hc'
    have hn : ∀ b : Bool, b ≠ !b := by intro b; cases b <;> decide
    exact False.elim (hn _ hc')
  · have hc' : charge p ((e k).val (edgeVertex (edgeIndex x))) =
        charge p (edgeVertex (edgeIndex y)) :=
      (congrArg (charge p) hx).symm.trans (hc.trans (congrArg (charge p) hy))
    rw [he, charge_identity_partner] at hc'
    have hn : ∀ b : Bool, b ≠ !b := by intro b; cases b <;> decide
    exact False.elim (hn _ hc'.symm)
  · exact hx.trans ((congrArg (e k).val he).trans hy.symm)

private theorem rotation_connected {k : ℕ} (p : P k) {x y : Fin (2 * k)}
    (hy : (matchingPerm p * matchingPerm (e k)).SameCycle x y) : Component p x y :=
  (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
    p.property.1 (e k).property.1 x y).mpr (Or.inl hy)

private def orbitEdge {k : ℕ} (p : P k) (x : Fin (2 * k))
    (y : {y : Fin (2 * k) // (matchingPerm p * matchingPerm (e k)).SameCycle x y}) :
    {h : Fin k // h ∈ (edgeComponents p).part (edgeIndex x)} :=
  ⟨edgeIndex y.val, (edge_component_membership p _ _).mpr
    ((component_iff_edge_components p x y.val).mp (rotation_connected p y.property))⟩

private theorem orbitEdge_bijective {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    Function.Bijective (orbitEdge p x) := by
  constructor
  · intro y z heq
    apply Subtype.ext
    apply edgeIndex_charge_injective p (congrArg Subtype.val heq)
    exact charge_of_sameCycle p (y.property.symm.trans z.property)
  · intro h
    have hc : Component p x (edgeVertex h.val) :=
      (component_iff_edge_components p x _).mpr (by
        have hi : edgeIndex (edgeVertex h.val) = h.val := edgeIndex_vertex h.val
        rw [hi]
        exact (edge_component_membership p _ _).mp h.property)
    rcases (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 x (edgeVertex h.val)).mp hc with hr | hr
    · refine ⟨⟨edgeVertex h.val, hr⟩, ?_⟩
      apply Subtype.ext
      exact edgeIndex_vertex h.val
    · change edgeVertex h.val ∈
        RotationOrbit (matchingPerm p * matchingPerm (e k)) ((matchingPerm p) x) at hr
      rw [← (component_split (matchingPerm p) (matchingPerm (e k))
        p.property.1 (e k).property.1 p.property.2 (e k).property.2 x).2.2.2.2.2] at hr
      obtain ⟨z, hz, heq⟩ := hr
      refine ⟨⟨z, hz⟩, ?_⟩
      apply Subtype.ext
      have hi := congrArg edgeIndex heq
      change edgeIndex ((e k).val z) = edgeIndex (edgeVertex h.val) at hi
      rw [edgeIndex_identity_partner] at hi
      exact hi.trans (edgeIndex_vertex h.val)

private theorem rotation_card {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    Fintype.card {y : Fin (2 * k) // (matchingPerm p * matchingPerm (e k)).SameCycle x y} =
      ((edgeComponents p).part (edgeIndex x)).card := by
  classical
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (Equiv.ofBijective (orbitEdge p x) (orbitEdge_bijective p x))

private theorem rotation_act {k : ℕ} (p : P k) (a b : Fin (2 * k)) :
    matchingPerm (act a b p) * matchingPerm (e k) =
      Equiv.swap a b * Equiv.swap (p.val a) (p.val b) *
        (matchingPerm p * matchingPerm (e k)) := by
  apply Equiv.ext
  intro x
  change Equiv.swap a b (p.val (Equiv.swap a b ((e k).val x))) =
    Equiv.swap a b (Equiv.swap (p.val a) (p.val b) (p.val ((e k).val x)))
  exact congrArg (Equiv.swap a b) (p.property.1.injective.map_swap a b _)

private theorem rotation_component_size {k : ℕ} (p : P k) (x : Fin (2 * k)) :
    Fintype.card {y : Fin (2 * k) // Component p x y} =
      2 * Fintype.card {y : Fin (2 * k) //
        (matchingPerm p * matchingPerm (e k)).SameCycle x y} := by
  classical
  rw [component_card, rotation_card]

private theorem act_partner {k : ℕ} (p : P k) (a : Fin (2 * k)) :
    act a (p.val a) p = p := by
  apply Subtype.ext
  funext x
  change Equiv.swap a (p.val a) (p.val (Equiv.swap a (p.val a) x)) = p.val x
  by_cases hxa : x = a
  · subst x
    rw [Equiv.swap_apply_left, p.property.1 a, Equiv.swap_apply_left]
  · by_cases hxp : x = p.val a
    · subst x
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, p.property.1 a]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxp]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => hxp (by have hh := congrArg p.val h; rwa [p.property.1 x] at hh))
        (fun h => hxa (by
          have hh := congrArg p.val h
          rwa [p.property.1 x, p.property.1 a] at hh))

private theorem partner_term {K : Type*} [CommRing K] (b : K) {k : ℕ}
    (p : P k) (a : Fin (2 * k)) (f : P k → K) :
    weight b p a (p.val a) * f (act a (p.val a) p) = b * f p := by
  rw [act_partner]
  have hc := charge_partner p a
  have hn : charge p a ≠ charge p (p.val a) := by
    rw [hc]
    cases charge p a <;> decide
  simp [weight, hn]

/-- Select the earlier endpoint whose OUTPUT charge agrees with the fixed endpoint. -/
def equalChargeVertex {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val) : Fin (2 * k) :=
  if charge p (earlierVertex q h 0) = charge p (edgeVertex q)
    then earlierVertex q h 0 else earlierVertex q h 1

/-- The other earlier endpoint, with the opposite OUTPUT charge. -/
def oppositeChargeVertex {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val) : Fin (2 * k) :=
  if charge p (earlierVertex q h 0) = charge p (edgeVertex q)
    then earlierVertex q h 1 else earlierVertex q h 0

private theorem selected_charges {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val) :
    charge p (equalChargeVertex p q h) = charge p (edgeVertex q) ∧
      charge p (oppositeChargeVertex p q h) = !(charge p (edgeVertex q)) := by
  have hc : charge p (earlierVertex q h 1) = !(charge p (earlierVertex q h 0)) := by
    rw [← earlier_identity_partner]
    exact charge_identity_partner p _
  unfold equalChargeVertex oppositeChargeVertex
  simp only [apply_ite, hc]
  cases hzero : charge p (earlierVertex q h 0) <;>
    cases hq : charge p (edgeVertex q) <;> simp [hzero, hq]

private theorem selected_rotation_cases {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val)
    (hc : Component p (edgeVertex q) (earlierVertex q h 0)) :
    (matchingPerm p * matchingPerm (e k)).SameCycle
      (edgeVertex q) (equalChargeVertex p q h) ∧
    ¬ (matchingPerm p * matchingPerm (e k)).SameCycle
      (edgeVertex q) (oppositeChargeVertex p q h) := by
  have hc1 : Component p (edgeVertex q) (earlierVertex q h 1) := by
    rw [← earlier_identity_partner]
    exact hc.tail (Or.inr rfl)
  have he : Component p (edgeVertex q) (equalChargeVertex p q h) := by
    unfold equalChargeVertex
    split <;> assumption
  have ho : Component p (edgeVertex q) (oppositeChargeVertex p q h) := by
    unfold oppositeChargeVertex
    split <;> assumption
  constructor
  · exact (same_charge_iff p he).mp (selected_charges p q h).1.symm
  · intro hr
    have hh := (same_charge_iff p ho).mpr hr
    rw [(selected_charges p q h).2] at hh
    cases charge p (edgeVertex q) <;> simp_all

private theorem paired_term {K : Type*} [CommRing K] (b : K) {k : ℕ}
    (p : P k) (q : Fin k) (h : Fin q.val) (f : P k → K) :
    weight b p (earlierVertex q h 0) (edgeVertex q) *
        f (act (earlierVertex q h 0) (edgeVertex q) p) +
      weight b p (earlierVertex q h 1) (edgeVertex q) *
        f (act (earlierVertex q h 1) (edgeVertex q) p) =
      f (act (equalChargeVertex p q h) (edgeVertex q) p) +
        b * f (act (oppositeChargeVertex p q h) (edgeVertex q) p) := by
  have hc : charge p (earlierVertex q h 1) = !(charge p (earlierVertex q h 0)) := by
    rw [← earlier_identity_partner]
    exact charge_identity_partner p _
  unfold weight equalChargeVertex oppositeChargeVertex
  rw [hc]
  cases hzero : charge p (earlierVertex q h 0) <;>
    cases hq : charge p (edgeVertex q) <;> simp [hzero, hq, add_comm]

theorem native_pair_expansion (b : RatFunc ℂ) {k : ℕ}
    (f : P k → RatFunc ℂ) (p : P k) :
    S b k f p = ∑ q : Fin k, ∑ h : Fin q.val,
      (f (act (equalChargeVertex p q h) (edgeVertex q) p) +
        b * f (act (oppositeChargeVertex p q h) (edgeVertex q) p)) := by
  simp only [S, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [J_pair_expansion]
  exact Finset.sum_congr rfl (fun h _ => paired_term b p q h f)

private theorem native_indicator_pair_expansion {k : ℕ}
    (lam : Nat.Partition k) (p : P k) :
    S (RatFunc.X : RatFunc ℂ) k (indicator lam) p =
      ∑ q : Fin k, ∑ h : Fin q.val,
        (indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) +
          (RatFunc.X : RatFunc ℂ) *
            indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p)) :=
  native_pair_expansion _ _ _

private theorem component_swap {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hab : Component p a b) (x : Fin (2 * k)) :
    Component p x (Equiv.swap a b x) := by
  by_cases hxa : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using hab
  · by_cases hxb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using component_symm p hab
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact .refl

private theorem component_act_le {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hab : Component p a b) {x y : Fin (2 * k)}
    (hxy : Component (act a b p) x y) : Component p x y := by
  induction hxy with
  | refl => exact .refl
  | @tail u v h huv ih =>
    apply ih.trans
    rcases huv with hp | he
    · change Equiv.swap a b (p.val (Equiv.swap a b u)) = v at hp
      rw [← hp]
      exact (component_swap p hab u).trans
        ((show Component p (Equiv.swap a b u) (p.val (Equiv.swap a b u)) from
          .single (Or.inl rfl)).trans
          (component_swap p hab (p.val (Equiv.swap a b u))))
    · exact .single (Or.inr he)

private theorem act_involutive {k : ℕ} (p : P k) (a b : Fin (2 * k)) :
    act a b (act a b p) = p := by
  apply Subtype.ext
  funext x
  simp only [act, Equiv.swap_apply_self]

private theorem component_act_iff {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hab : Component p a b) (hnew : Component (act a b p) a b)
    (x y : Fin (2 * k)) :
    Component (act a b p) x y ↔ Component p x y := by
  constructor
  · exact component_act_le p hab
  · intro h
    apply component_act_le (act a b p) hnew
    simpa only [act_involutive] using h

private theorem matching_inverse {k : ℕ} (p : P k) :
    (matchingPerm p)⁻¹ = matchingPerm p := by
  apply Equiv.ext
  intro x
  apply (matchingPerm p).injective
  exact ((matchingPerm p).apply_symm_apply x).trans (p.property.1 x).symm

private theorem reverse_rotation {k : ℕ} (p : P k) (x y : Fin (2 * k)) :
    (matchingPerm (e k) * matchingPerm p).SameCycle x y ↔
      (matchingPerm p * matchingPerm (e k)).SameCycle x y := by
  have hi : matchingPerm (e k) * matchingPerm p =
      (matchingPerm p * matchingPerm (e k))⁻¹ := by
    rw [mul_inv_rev, matching_inverse, matching_inverse]
  rw [hi, Perm.sameCycle_inv]

private theorem boundary_injective {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hab : a ≠ b) (hpartner : p.val a ≠ b) :
    Function.Injective
      (D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.OriginalCut.boundaryLabel
        (matchingPerm p) (p.val a) (p.val b)) := by
  have hpa := p.property.2 a
  have hpb := p.property.2 b
  have hpab : p.val a ≠ p.val b := p.property.1.injective.ne hab
  have hpba : p.val b ≠ a := by
    intro h
    apply hpartner
    have hh := congrArg p.val h
    exact (p.property.1 b).symm.trans hh |>.symm
  intro i j hij
  change ![p.val a, p.val b, p.val (p.val a), p.val (p.val b)] i =
    ![p.val a, p.val b, p.val (p.val a), p.val (p.val b)] j at hij
  rw [p.property.1, p.property.1] at hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hij
    first
    | exact False.elim (hab hij)
    | exact False.elim (hab hij.symm)
    | exact False.elim (hpa hij)
    | exact False.elim (hpa hij.symm)
    | exact False.elim (hpb hij)
    | exact False.elim (hpb hij.symm)
    | exact False.elim (hpab hij)
    | exact False.elim (hpab hij.symm)
    | exact False.elim (hpba hij)
    | exact False.elim (hpba hij.symm)
    | exact False.elim (hpartner hij)
    | exact False.elim (hpartner hij.symm)

private theorem opposite_act_connected {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hc : Component p a b) (hcharge : charge p a ≠ charge p b) :
    Component (act a b p) a b := by
  by_cases hp : p.val a = b
  · subst b
    rw [act_partner]
    exact hc
  have hab : a ≠ b := fun h => hcharge (congrArg (charge p) h)
  have hbad : (matchingPerm p * matchingPerm (e k)).SameCycle (p.val a) b := by
    rcases (connected_iff_rotation_orbits (matchingPerm p) (matchingPerm (e k))
      p.property.1 (e k).property.1 a b).mp hc with h | h
    · exact False.elim (hcharge (charge_of_sameCycle p h))
    · exact h
  have hold : (matchingPerm (e k) * matchingPerm p).SameCycle
      ((e k).val (p.val a)) (p.val b) := by
    apply (reverse_rotation p _ _).mpr
    have hstep : (matchingPerm p * matchingPerm (e k)).SameCycle
        ((e k).val (p.val a)) a := by
      have h := (Perm.SameCycle.refl (matchingPerm p * matchingPerm (e k))
        ((e k).val (p.val a))).apply_right
      change (matchingPerm p * matchingPerm (e k)).SameCycle
        ((e k).val (p.val a)) (p.val ((e k).val ((e k).val (p.val a)))) at h
      rwa [(e k).property.1, p.property.1] at h
    exact hstep.trans (by
      have hconn : Component p a (p.val b) := hc.tail (Or.inl rfl)
      apply (same_charge_iff p hconn).mp
      rw [charge_partner]
      cases ha : charge p a <;> cases hb : charge p b <;> simp_all)
  have hs := D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.band_switch
    (matchingPerm (e k)) (matchingPerm p) (e k).property.1 p.property.1
    (e k).property.2 p.property.2 (p.val a) (p.val b) (boundary_injective p hab hp)
  have hswap :
      D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.OriginalCut.switchSwap
        (matchingPerm p) (p.val a) (p.val b) = Equiv.swap a b := by
    unfold D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.OriginalCut.switchSwap
    have ha : matchingPerm p (p.val a) = a := p.property.1 a
    have hb : matchingPerm p (p.val b) = b := p.property.1 b
    ext x
    simp only [Equiv.swap_apply_def, ha, hb]
    split_ifs <;> rfl
  have hact : Equiv.swap a b * matchingPerm p * Equiv.swap a b =
      matchingPerm (act a b p) := by rfl
  have hh := hs.2.1.mpr hold
  rw [hswap, hact] at hh
  change (matchingPerm (e k) * matchingPerm (act a b p)).SameCycle
    ((e k).val (p.val a)) (p.val b) at hh
  have hconn : Component (act a b p) ((e k).val (p.val a)) (p.val b) :=
    rotation_connected (act a b p) ((reverse_rotation (act a b p) _ _).mp hh)
  have hleft : Component (act a b p) b ((e k).val (p.val a)) := by
    have hp' : (act a b p).val b = p.val a := by
      change Equiv.swap a b (p.val (Equiv.swap a b b)) = p.val a
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (p.property.2 a) hp]
    exact (show Component (act a b p) b (p.val a) from
      .single (Or.inl hp')).tail (Or.inr rfl)
  have hright : Component (act a b p) a (p.val b) := by
    apply Relation.ReflTransGen.single
    left
    change Equiv.swap a b (p.val (Equiv.swap a b a)) = p.val b
    rw [Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      apply hp
      have hh := congrArg p.val h
      exact ((p.property.1 b).symm.trans hh).symm
    · exact p.property.2 b
  exact hright.trans (component_symm _ (hleft.trans hconn))

private theorem ct_opposite_act {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hc : Component p a b) (hcharge : charge p a ≠ charge p b) :
    ct (act a b p) = ct p := by
  have hnew := opposite_act_connected p hc hcharge
  have he : edgeSetoid (act a b p) = edgeSetoid p := by
    apply Setoid.ext
    intro h i
    exact component_act_iff p hc hnew _ _
  apply Nat.Partition.ext
  change (Finpartition.ofSetoid (edgeSetoid (act a b p))).parts.val.map Finset.card =
    (Finpartition.ofSetoid (edgeSetoid p)).parts.val.map Finset.card
  rw [he]

private theorem two_triangular_sum {K : Type*} [CommRing K] (k : ℕ)
    (g : Fin k → Fin k → K) (hs : ∀ i j, g i j = g j i)
    (hd : ∀ i, g i i = 0) :
    2 * (∑ q : Fin k, ∑ h : Fin q.val,
      g q ⟨h.val, by omega⟩) = ∑ i : Fin k, ∑ j : Fin k, g i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : (∑ q : Fin (k + 1), ∑ h : Fin q.val, g q ⟨h.val, by omega⟩) =
        (∑ q : Fin k, ∑ h : Fin q.val, g q.castSucc ⟨h.val, by omega⟩) +
          ∑ h : Fin k, g (Fin.last k) h.castSucc := by
      rw [Fin.sum_univ_castSucc]
      congr 1
    have hf : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), g i j) =
        (∑ i : Fin k, ∑ j : Fin k, g i.castSucc j.castSucc) +
        (∑ i : Fin k, g i.castSucc (Fin.last k)) +
        ∑ j : Fin k, g (Fin.last k) j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib, hd, add_zero]
    have hc : (∑ i : Fin k, g i.castSucc (Fin.last k)) =
        ∑ i : Fin k, g (Fin.last k) i.castSucc :=
      Finset.sum_congr rfl (fun i _ => hs _ _)
    have hi := ih (fun i j => g i.castSucc j.castSucc)
      (fun i j => hs _ _) (fun i => hd _)
    change 2 * (∑ q : Fin k, ∑ h : Fin q.val,
      g q.castSucc ⟨h.val, by omega⟩) =
      ∑ i : Fin k, ∑ j : Fin k, g i.castSucc j.castSucc at hi
    rw [ht, hf, hc]
    linear_combination hi

private theorem component_sum {K : Type*} [CommSemiring K] {k : ℕ}
    (p : P k) (f : Finset (Fin k) → K) :
    (∑ i : Fin k, f ((edgeComponents p).part i)) =
      ∑ C ∈ (edgeComponents p).parts, (C.card : K) * f C := by
  let Q := edgeComponents p
  calc
    _ = ∑ i : (Finset.univ : Finset (Fin k)), f (Q.part i.val) := by simp [Q]
    _ = ∑ C : Q.parts, ∑ i : C.val, f (Q.part i.val) := by
      calc
        _ = ∑ c : (Σ C : Q.parts, C.val), f (Q.part c.2.val) :=
          Q.equivSigmaParts.sum_comp (fun c => f (Q.part c.2.val))
        _ = _ := Fintype.sum_sigma _
    _ = ∑ C : Q.parts, (C.val.card : K) * f C.val := by
      apply Finset.sum_congr rfl
      intro C _
      have he : ∀ i : C.val, Q.part i.val = C.val := fun i =>
        Q.part_eq_of_mem C.property i.property
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = _ := Finset.sum_coe_sort Q.parts (fun C => (C.card : K) * f C)

private theorem component_pair_sum {K : Type*} [CommSemiring K] {k : ℕ}
    (p : P k) (f : Finset (Fin k) → Finset (Fin k) → K) :
    (∑ i : Fin k, ∑ j : Fin k,
      f ((edgeComponents p).part i) ((edgeComponents p).part j)) =
      ∑ C ∈ (edgeComponents p).parts, ∑ D ∈ (edgeComponents p).parts,
        (C.card : K) * (D.card : K) * f C D := by
  rw [component_sum p (fun C => ∑ j : Fin k, f C ((edgeComponents p).part j))]
  apply Finset.sum_congr rfl
  intro C _
  rw [component_sum p (f C), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  exact (mul_assoc _ _ _).symm

private theorem internal_pair_count {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (p : P k) :
    (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then (1 : K) else 0) =
      ((ct p).parts.map fun r => (Nat.choose r 2 : K)).sum := by
  let Q := edgeComponents p
  let g : Fin k → Fin k → K := fun i j =>
    if i ≠ j ∧ (edgeSetoid p).r i j then 1 else 0
  have hs : ∀ i j, g i j = g j i := by
    intro i j
    simp only [g]
    congr 1
    exact propext (and_congr ne_comm ⟨(edgeSetoid p).symm, (edgeSetoid p).symm⟩)
  have hd : ∀ i, g i i = 0 := by intro i; simp [g]
  have hg : ∀ i, (∑ j, g i j) = ((Q.part i).card - 1 : ℕ) := by
    intro i
    have he : (Finset.univ.filter fun j => i ≠ j ∧ (edgeSetoid p).r i j) =
        (Q.part i).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [show j ∈ Q.part i ↔ (edgeSetoid p).r i j from edge_component_membership p i j]
      exact and_congr ne_comm Iff.rfl
    rw [show (∑ j, g i j) = ∑ j ∈ Finset.univ.filter
      (fun j => i ≠ j ∧ (edgeSetoid p).r i j), (1 : K) from
        (Finset.sum_filter _ _).symm, he]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Q.mem_part (Finset.mem_univ i))]
  have hparts : (∑ i : Fin k, (((Q.part i).card - 1 : ℕ) : K)) =
      ∑ C ∈ Q.parts, (C.card : K) * (((C.card - 1 : ℕ) : K)) := by
    exact component_sum p (fun C => (((C.card - 1 : ℕ) : K)))
  have hp : ∀ C ∈ Q.parts, (C.card : K) * (((C.card - 1 : ℕ) : K)) =
      2 * (Nat.choose C.card 2 : K) := by
    intro C hC
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr (Q.nonempty_of_mem_parts hC)
    rw [Nat.cast_sub hpos, Nat.cast_one, Nat.cast_choose_two]
    ring
  have ht := two_triangular_sum k g hs hd
  have htri : (∑ q : Fin k, ∑ h : Fin q.val, g q ⟨h.val, by omega⟩) =
      ∑ q : Fin k, ∑ h : Fin q.val,
        if Component p (edgeVertex q) (earlierVertex q h 0) then (1 : K) else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro h _
    have hne : q ≠ (⟨h.val, by omega⟩ : Fin k) := by
      intro he
      exact (Nat.ne_of_gt h.isLt) (congrArg Fin.val he)
    have hv : edgeVertex (⟨h.val, by omega⟩ : Fin k) = earlierVertex q h 0 := by
      apply Fin.ext
      simp only [edgeVertex, earlierVertex, Fin.val_zero, zero_add]
    change (if q ≠ (⟨h.val, by omega⟩ : Fin k) ∧
      Component p (edgeVertex q) (edgeVertex ⟨h.val, by omega⟩) then (1 : K) else 0) = _
    rw [hv]
    split_ifs <;> simp_all
  rw [htri] at ht
  simp_rw [hg] at ht
  rw [hparts] at ht
  have htwice : (∑ C ∈ Q.parts, (C.card : K) * (((C.card - 1 : ℕ) : K))) =
      2 * ∑ C ∈ Q.parts, (Nat.choose C.card 2 : K) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hp
  rw [htwice] at ht
  apply (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0))
  convert ht using 1
  simp only [ct, Q, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]

private theorem opposite_internal_indicator {k : ℕ} (lam : Nat.Partition k) (p : P k)
    (q : Fin k) (h : Fin q.val)
    (hc : Component p (edgeVertex q) (earlierVertex q h 0)) :
    indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p) =
      (indicator lam p : RatFunc ℂ) := by
  have hc1 : Component p (edgeVertex q) (earlierVertex q h 1) := by
    rw [← earlier_identity_partner]
    exact hc.tail (Or.inr rfl)
  have ho : Component p (edgeVertex q) (oppositeChargeVertex p q h) := by
    unfold oppositeChargeVertex
    split <;> assumption
  have hcharge : charge p (oppositeChargeVertex p q h) ≠ charge p (edgeVertex q) := by
    rw [(selected_charges p q h).2]
    cases charge p (edgeVertex q) <;> decide
  unfold indicator
  rw [ct_opposite_act p (component_symm p ho) hcharge]

private theorem native_internal_row (b : RatFunc ℂ) {k : ℕ}
    (lam : Nat.Partition k) (p : P k) :
    S b k (indicator lam) p =
      (∑ q : Fin k, ∑ h : Fin q.val,
        (indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) +
          b * (if Component p (edgeVertex q) (earlierVertex q h 0) then 0 else
            indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p)))) +
      b * ((ct p).parts.map fun r => (Nat.choose r 2 : RatFunc ℂ)).sum *
        indicator lam p := by
  rw [native_pair_expansion]
  have hterm (q : Fin k) (h : Fin q.val) :
      indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) +
        b * indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p) =
      (indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) +
        b * (if Component p (edgeVertex q) (earlierVertex q h 0) then 0 else
          indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p))) +
        (if Component p (edgeVertex q) (earlierVertex q h 0) then
          b * indicator lam p else 0) := by
    by_cases hc : Component p (edgeVertex q) (earlierVertex q h 0)
    · rw [if_pos hc, if_pos hc, opposite_internal_indicator lam p q h hc]
      ring
    · simp only [if_neg hc, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  calc
    _ = (∑ q : Fin k, ∑ h : Fin q.val,
        if Component p (edgeVertex q) (earlierVertex q h 0) then (1 : RatFunc ℂ) else 0) *
          (b * indicator lam p) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      split <;> simp
    _ = _ := by rw [internal_pair_count]; ring

private theorem act_boundary_connected {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hp : p.val a ≠ b)
    (hc : Component (act a b p) (p.val a) (p.val b)) :
    Component (act a b p) a b := by
  have ha : Component (act a b p) a (p.val b) := by
    apply Relation.ReflTransGen.single
    left
    change Equiv.swap a b (p.val (Equiv.swap a b a)) = p.val b
    rw [Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      apply hp
      exact ((p.property.1 b).symm.trans (congrArg p.val h)).symm
    · exact p.property.2 b
  have hb : Component (act a b p) b (p.val a) := by
    apply Relation.ReflTransGen.single
    left
    change Equiv.swap a b (p.val (Equiv.swap a b b)) = p.val a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (p.property.2 a) hp]
  exact ha.trans ((component_symm _ hc).trans (component_symm _ hb))

private theorem separate_act_connected {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) : Component (act a b p) a b := by
  have hab : a ≠ b := by rintro rfl; exact hnot .refl
  have hp : p.val a ≠ b := by
    intro h
    exact hnot (.single (Or.inl h))
  have hr : D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.RegularAt
      (matchingPerm (e k)) (matchingPerm p) (p.val a) (p.val b) := by
    constructor
    · intro h
      apply hnot
      have hh := rotation_connected p ((reverse_rotation p _ _).mp h)
      exact (show Component p a (p.val a) from .single (Or.inl rfl)).trans
        (hh.trans (show Component p (p.val b) b from .single (Or.inl (p.property.1 b))))
    · intro h
      apply hnot
      have hh := rotation_connected p ((reverse_rotation p _ _).mp h)
      exact (show Component p a (p.val a) from .single (Or.inl rfl)).trans
        ((show Component p (p.val a) ((e k).val (p.val a)) from
          .single (Or.inr rfl)).trans
          (hh.trans (show Component p (p.val b) b from .single (Or.inl (p.property.1 b)))))
  have hs := D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.band_switch
    (matchingPerm (e k)) (matchingPerm p) (e k).property.1 p.property.1
    (e k).property.2 p.property.2 (p.val a) (p.val b) (boundary_injective p hab hp)
  have hswap : D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.OriginalCut.switchSwap
      (matchingPerm p) (p.val a) (p.val b) = Equiv.swap a b := by
    unfold D5.S3.Combinatorics.PerfectMatchings.FiniteBandSwitch.OriginalCut.switchSwap
    have ha : matchingPerm p (p.val a) = a := p.property.1 a
    have hb : matchingPerm p (p.val b) = b := p.property.1 b
    ext x
    simp only [Equiv.swap_apply_def, ha, hb]
    split_ifs <;> rfl
  have hact : Equiv.swap a b * matchingPerm p * Equiv.swap a b =
      matchingPerm (act a b p) := by rfl
  have hh := hs.1.mpr hr
  rw [hswap, hact] at hh
  exact act_boundary_connected p hp
    (rotation_connected (act a b p) ((reverse_rotation (act a b p) _ _).mp hh))

private theorem component_act_invariant {k : ℕ} (p : P k) (a b : Fin (2 * k))
    (T : Fin (2 * k) → Prop)
    (hs : ∀ x, T x → T (Equiv.swap a b x))
    (hp : ∀ x, T x → T (p.val x))
    (he : ∀ x, T x → T ((e k).val x))
    {x y : Fin (2 * k)} (hx : T x) (hxy : Component (act a b p) x y) : T y := by
  induction hxy with
  | refl => exact hx
  | @tail u v h huv ih =>
    rcases huv with h | h
    · change Equiv.swap a b (p.val (Equiv.swap a b u)) = v at h
      rw [← h]
      exact hs _ (hp _ (hs _ ih))
    · change (e k).val u = v at h
      rw [← h]
      exact he _ ih

private theorem join_component_iff {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) (x : Fin (2 * k)) :
    Component (act a b p) a x ↔ Component p a x ∨ Component p b x := by
  have hn := separate_act_connected p hnot
  have old_le {u v : Fin (2 * k)} (h : Component p u v) :
      Component (act a b p) u v := by
    apply component_act_le (act a b p) hn
    simpa only [act_involutive] using h
  constructor
  · intro h
    apply component_act_invariant p a b
      (fun z => Component p a z ∨ Component p b z) _ _ _ (Or.inl .refl) h
    · intro z hz
      by_cases ha : z = a
      · subst z
        rw [Equiv.swap_apply_left]
        exact Or.inr .refl
      · by_cases hb : z = b
        · subst z
          rw [Equiv.swap_apply_right]
          exact Or.inl .refl
        · rwa [Equiv.swap_apply_of_ne_of_ne ha hb]
    · intro z hz
      exact hz.imp (fun h => h.tail (Or.inl rfl)) (fun h => h.tail (Or.inl rfl))
    · intro z hz
      exact hz.imp (fun h => h.tail (Or.inr rfl)) (fun h => h.tail (Or.inr rfl))
  · rintro (h | h)
    · exact old_le h
    · exact hn.trans (old_le h)

private theorem edge_component_at {k : ℕ} (p : P k) (a : Fin (2 * k)) (h : Fin k) :
    h ∈ (edgeComponents p).part (edgeIndex a) ↔ Component p a (edgeVertex h) := by
  rw [edge_component_membership, component_iff_edge_components,
    component_iff_edge_components, edgeIndex_vertex]

private theorem join_edge_component {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) :
    (edgeComponents (act a b p)).part (edgeIndex a) =
      (edgeComponents p).part (edgeIndex a) ∪ (edgeComponents p).part (edgeIndex b) := by
  ext h
  simp only [Finset.mem_union, edge_component_at, join_component_iff p hnot]

private theorem join_component_size {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) :
    ((edgeComponents (act a b p)).part (edgeIndex a)).card =
      ((edgeComponents p).part (edgeIndex a)).card +
      ((edgeComponents p).part (edgeIndex b)).card := by
  rw [join_edge_component p hnot, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro h ha hb
  exact hnot (((edge_component_at p a h).mp ha).trans
    (component_symm p ((edge_component_at p b h).mp hb)))

private theorem untouched_component_iff {k : ℕ} (p : P k) {a b x : Fin (2 * k)}
    (hnot : ¬ Component p a b) (ha : ¬ Component p a x) (hb : ¬ Component p b x)
    (y : Fin (2 * k)) : Component (act a b p) x y ↔ Component p x y := by
  constructor
  · intro h
    apply component_act_invariant p a b (Component p x) _ _ _ .refl h
    · intro z hz
      have hza : z ≠ a := by
        rintro rfl
        exact ha (component_symm p hz)
      have hzb : z ≠ b := by
        rintro rfl
        exact hb (component_symm p hz)
      rwa [Equiv.swap_apply_of_ne_of_ne hza hzb]
    · intro z hz
      exact hz.tail (Or.inl rfl)
    · intro z hz
      exact hz.tail (Or.inr rfl)
  · intro h
    apply component_act_le (act a b p) (separate_act_connected p hnot)
    simpa only [act_involutive] using h

private theorem untouched_edge_component {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) (i : Fin k)
    (ha : i ∉ (edgeComponents p).part (edgeIndex a))
    (hb : i ∉ (edgeComponents p).part (edgeIndex b)) :
    (edgeComponents (act a b p)).part i = (edgeComponents p).part i := by
  have ha' : ¬ Component p a (edgeVertex i) := fun h => ha ((edge_component_at p a i).mpr h)
  have hb' : ¬ Component p b (edgeVertex i) := fun h => hb ((edge_component_at p b i).mpr h)
  ext j
  rw [edge_component_membership, edge_component_membership]
  exact untouched_component_iff p hnot ha' hb' _

private theorem join_parts {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) :
    (edgeComponents (act a b p)).parts =
      insert ((edgeComponents p).part (edgeIndex a) ∪ (edgeComponents p).part (edgeIndex b))
        (((edgeComponents p).parts.erase ((edgeComponents p).part (edgeIndex a))).erase
          ((edgeComponents p).part (edgeIndex b))) := by
  let Q := edgeComponents p
  let R := edgeComponents (act a b p)
  let A := Q.part (edgeIndex a)
  let B := Q.part (edgeIndex b)
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hmerged : R.part (edgeIndex a) = A ∪ B := join_edge_component p hnot
  have hR : A ∪ B ∈ R.parts := by
    rw [← hmerged]
    exact R.part_mem.mpr (Finset.mem_univ _)
  have change_at (i : Fin k) (hi : i ∈ A ∪ B) : R.part i = A ∪ B := by
    have hm : i ∈ R.part (edgeIndex a) := by rwa [hmerged]
    exact (R.part_eq_of_mem (R.part_mem.mpr (Finset.mem_univ _)) hm).trans hmerged
  have unchanged_at (i : Fin k) (hi : i ∉ A ∪ B) : R.part i = Q.part i := by
    exact untouched_edge_component p hnot i
      (fun h => hi (Finset.mem_union_left B h)) (fun h => hi (Finset.mem_union_right A h))
  change R.parts = insert (A ∪ B) ((Q.parts.erase A).erase B)
  ext C
  constructor
  · intro hC
    obtain ⟨i, hi⟩ := R.nonempty_of_mem_parts hC
    have heq : R.part i = C := R.part_eq_of_mem hC hi
    by_cases hiu : i ∈ A ∪ B
    · exact Finset.mem_insert.mpr (Or.inl (heq.symm.trans (change_at i hiu)))
    · apply Finset.mem_insert.mpr
      right
      have old : Q.part i = C := (unchanged_at i hiu).symm.trans heq
      have hCQ : C ∈ Q.parts := old ▸ Q.part_mem.mpr (Finset.mem_univ _)
      have hCA : C ≠ A := by
        intro h
        apply hiu
        exact Finset.mem_union_left B (h ▸ (old ▸ Q.mem_part (Finset.mem_univ i)))
      have hCB : C ≠ B := by
        intro h
        apply hiu
        exact Finset.mem_union_right A (h ▸ (old ▸ Q.mem_part (Finset.mem_univ i)))
      exact Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hCQ⟩⟩
  · intro hC
    rcases Finset.mem_insert.mp hC with hC | hC
    · exact hC ▸ hR
    · obtain ⟨hCB, hC⟩ := Finset.mem_erase.mp hC
      obtain ⟨hCA, hCQ⟩ := Finset.mem_erase.mp hC
      obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hCQ
      have old : Q.part i = C := Q.part_eq_of_mem hCQ hi
      have hiu : i ∉ A ∪ B := by
        intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hCA (old.symm.trans (Q.part_eq_of_mem hA hm))
        · exact hCB (old.symm.trans (Q.part_eq_of_mem hB hm))
      have heq : R.part i = C := (unchanged_at i hiu).trans old
      exact heq ▸ R.part_mem.mpr (Finset.mem_univ _)

private theorem ct_join {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (hnot : ¬ Component p a b) :
    (ct (act a b p)).parts =
      (((ct p).parts.erase (((edgeComponents p).part (edgeIndex a)).card)).erase
        (((edgeComponents p).part (edgeIndex b)).card)) +
      {((edgeComponents p).part (edgeIndex a)).card +
        ((edgeComponents p).part (edgeIndex b)).card} := by
  let Q := edgeComponents p
  let A := Q.part (edgeIndex a)
  let B := Q.part (edgeIndex b)
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hAB : A ≠ B := by
    intro h
    apply hnot
    apply (component_iff_edge_components p a b).mpr
    apply (edge_component_membership p (edgeIndex a) (edgeIndex b)).mp
    change edgeIndex b ∈ A
    rw [h]
    exact Q.mem_part (Finset.mem_univ _)
  have hU : A ∪ B ∉ Q.parts := by
    intro h
    have hAU : A = A ∪ B := Q.eq_of_mem_parts hA h
      (Q.mem_part (Finset.mem_univ (edgeIndex a)))
      (Finset.mem_union_left B (Q.mem_part (Finset.mem_univ (edgeIndex a))))
    have hbA : edgeIndex b ∈ A := by
      rw [hAU]
      exact Finset.mem_union_right A (Q.mem_part (Finset.mem_univ (edgeIndex b)))
    exact hAB (Q.eq_of_mem_parts hA hB hbA (Q.mem_part (Finset.mem_univ _)))
  have hU' : A ∪ B ∉ (Q.parts.erase A).erase B := fun h =>
    hU (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hB' : B ∈ Q.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have hcard : (A ∪ B).card = A.card + B.card := by
    have h := join_component_size p hnot
    rwa [join_edge_component p hnot] at h
  change (edgeComponents (act a b p)).parts.val.map Finset.card =
    (((Q.parts.val.map Finset.card).erase A.card).erase B.card) + {A.card + B.card}
  rw [join_parts p hnot]
  change (insert (A ∪ B) ((Q.parts.erase A).erase B)).val.map Finset.card = _
  rw [Finset.insert_val_of_notMem hU', Multiset.map_cons, Finset.erase_val,
    Multiset.map_erase_of_mem Finset.card _ hB', Finset.erase_val,
    Multiset.map_erase_of_mem Finset.card _ hA, hcard]
  simpa only [Multiset.singleton_add] using
    (add_comm ({A.card + B.card} : Multiset ℕ)
      (((Q.parts.val.map Finset.card).erase A.card).erase B.card))

private theorem earlier_index {k : ℕ} (q : Fin k) (h : Fin q.val) (eps : Fin 2) :
    edgeIndex (earlierVertex q h eps) = (⟨h.val, by omega⟩ : Fin k) := by
  apply Fin.ext
  dsimp only [edgeIndex, earlierVertex]
  omega

private theorem selected_indices {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val) :
    edgeIndex (equalChargeVertex p q h) = (⟨h.val, by omega⟩ : Fin k) ∧
      edgeIndex (oppositeChargeVertex p q h) = (⟨h.val, by omega⟩ : Fin k) := by
  unfold equalChargeVertex oppositeChargeVertex
  split <;> exact ⟨earlier_index q h _, earlier_index q h _⟩

private theorem selected_join_parts {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val)
    (hc : ¬ Component p (edgeVertex q) (earlierVertex q h 0)) :
    let rho := (ct p).parts
    let r := ((edgeComponents p).part q).card
    let s := ((edgeComponents p).part (⟨h.val, by omega⟩ : Fin k)).card
    (ct (act (equalChargeVertex p q h) (edgeVertex q) p)).parts =
        ((rho.erase r).erase s) + {r + s} ∧
      (ct (act (oppositeChargeVertex p q h) (edgeVertex q) p)).parts =
        ((rho.erase r).erase s) + {r + s} := by
  have hn (a : Fin (2 * k))
      (ha : edgeIndex a = (⟨h.val, by omega⟩ : Fin k)) :
      ¬ Component p a (edgeVertex q) := by
    intro hh
    apply hc
    apply (component_iff_edge_components p _ _).mpr
    have hr := (component_iff_edge_components p a (edgeVertex q)).mp hh
    rw [ha, edgeIndex_vertex] at hr
    simpa only [earlier_index, edgeIndex_vertex] using (edgeSetoid p).symm hr
  constructor
  · have he := ct_join p (hn _ (selected_indices p q h).1)
    simpa only [(selected_indices p q h).1, edgeIndex_vertex,
      Multiset.erase_comm, add_comm] using he
  · have he := ct_join p (hn _ (selected_indices p q h).2)
    simpa only [(selected_indices p q h).2, edgeIndex_vertex,
      Multiset.erase_comm, add_comm] using he

private noncomputable def joinIndicator {K : Type*} [Zero K] [One K]
    {k : ℕ} (lam : Nat.Partition k) (p : P k) (q : Fin k) (h : Fin q.val) : K :=
  let r := ((edgeComponents p).part q).card
  let s := ((edgeComponents p).part (⟨h.val, by omega⟩ : Fin k)).card
  if lam.parts = (((ct p).parts.erase r).erase s) + {r + s} then 1 else 0

private theorem selected_join_indicators {k : ℕ} (lam : Nat.Partition k)
    (p : P k) (q : Fin k) (h : Fin q.val)
    (hc : ¬ Component p (edgeVertex q) (earlierVertex q h 0)) :
    indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) =
        (joinIndicator lam p q h : RatFunc ℂ) ∧
      indicator lam (act (oppositeChargeVertex p q h) (edgeVertex q) p) =
        (joinIndicator lam p q h : RatFunc ℂ) := by
  constructor
  · unfold indicator joinIndicator
    apply if_congr _ rfl rfl
    exact (Nat.Partition.ext_iff).trans
      (by rw [(selected_join_parts p q h hc).1]; exact eq_comm)
  · unfold indicator joinIndicator
    apply if_congr _ rfl rfl
    exact (Nat.Partition.ext_iff).trans
      (by rw [(selected_join_parts p q h hc).2]; exact eq_comm)

private theorem native_surgery_row (b : RatFunc ℂ) {k : ℕ}
    (lam : Nat.Partition k) (p : P k) :
    S b k (indicator lam) p =
      (∑ q : Fin k, ∑ h : Fin q.val,
        if Component p (edgeVertex q) (earlierVertex q h 0) then
          indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p)
        else (1 + b) * joinIndicator lam p q h) +
      b * ((ct p).parts.map fun r => (Nat.choose r 2 : RatFunc ℂ)).sum *
        indicator lam p := by
  rw [native_internal_row]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro h _
  by_cases hc : Component p (edgeVertex q) (earlierVertex q h 0)
  · simp only [if_pos hc, mul_zero, add_zero]
  · rw [if_neg hc, if_neg hc, (selected_join_indicators lam p q h hc).1,
      (selected_join_indicators lam p q h hc).2]
    ring

private noncomputable def joinKernel {K : Type*} [Zero K] [One K] {k : ℕ}
    (lam : Nat.Partition k) (p : P k) (C D : Finset (Fin k)) : K :=
  if lam.parts = (((ct p).parts.erase C.card).erase D.card) + {C.card + D.card}
    then 1 else 0

private theorem external_pair_count {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (lam : Nat.Partition k) (p : P k) :
    2 * (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then 0 else
        (joinIndicator lam p q h : K)) =
      (((ct p).parts.map fun r =>
        (((ct p).parts.erase r).map fun (s : ℕ) => (r : K) * (s : K) *
          if lam.parts = (((ct p).parts.erase r).erase s) + {r + s} then 1 else 0).sum).sum) := by
  let Q := edgeComponents p
  let g : Fin k → Fin k → K := fun i j =>
    if Q.part i = Q.part j then 0 else joinKernel lam p (Q.part i) (Q.part j)
  have hsymm (C D : Finset (Fin k)) :
      (joinKernel lam p C D : K) = joinKernel lam p D C := by
    unfold joinKernel
    rw [Multiset.erase_comm, Nat.add_comm C.card D.card]
  have hs : ∀ i j, g i j = g j i := by
    intro i j
    dsimp only [g]
    by_cases h : Q.part i = Q.part j
    · simp only [h, if_true]
    · rw [if_neg h, if_neg (Ne.symm h), hsymm]
  have hd : ∀ i, g i i = 0 := by intro i; simp only [g, if_true]
  have hrelation (i j : Fin k) : Component p (edgeVertex i) (edgeVertex j) ↔
      Q.part i = Q.part j := by
    rw [← edge_component_membership]
    exact (Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).trans eq_comm
  have htri : (∑ q : Fin k, ∑ h : Fin q.val, g q ⟨h.val, by omega⟩) =
      ∑ q : Fin k, ∑ h : Fin q.val,
        if Component p (edgeVertex q) (earlierVertex q h 0) then 0 else
          (joinIndicator lam p q h : K) := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro h _
    have hv : earlierVertex q h 0 = edgeVertex (⟨h.val, by omega⟩ : Fin k) := by
      apply Fin.ext
      simp only [earlierVertex, edgeVertex, Fin.val_zero, zero_add]
    rw [hv, hrelation]
    by_cases hi : Q.part q = Q.part (⟨h.val, by omega⟩ : Fin k)
    · simp [g, hi]
    · simp [g, hi, joinKernel, joinIndicator, Q]
  have hfull := component_pair_sum p (fun C D =>
    if C = D then (0 : K) else joinKernel lam p C D)
  change (∑ i : Fin k, ∑ j : Fin k, g i j) = _ at hfull
  have herase (C : Finset (Fin k)) :
      (∑ D ∈ Q.parts, (C.card : K) * (D.card : K) *
        (if C = D then 0 else joinKernel lam p C D)) =
      ∑ D ∈ Q.parts.erase C, (C.card : K) * (D.card : K) * joinKernel lam p C D := by
    calc
      _ = ∑ D ∈ Q.parts.erase C, (C.card : K) * (D.card : K) *
          (if C = D then 0 else joinKernel lam p C D) := by
        symm
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro D hD hnot
        have he : D = C := by
          by_contra hn
          exact hnot (Finset.mem_erase.mpr ⟨hn, hD⟩)
        subst D
        simp only [if_true, mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro D hD
        rw [if_neg (Finset.ne_of_mem_erase hD).symm]
  have hmap (C : Finset (Fin k)) (hC : C ∈ Q.parts) :
      (∑ D ∈ Q.parts.erase C, (C.card : K) * (D.card : K) * joinKernel lam p C D) =
      ((((ct p).parts.erase C.card).map fun (s : ℕ) => (C.card : K) * (s : K) *
        if lam.parts = (((ct p).parts.erase C.card).erase s) + {C.card + s} then 1 else 0).sum) := by
    change _ = (((Q.parts.val.map Finset.card).erase C.card).map _).sum
    rw [← Multiset.map_erase_of_mem Finset.card _ hC, Multiset.map_map]
    rw [← Finset.erase_val, ← Finset.sum_eq_multiset_sum]
    rfl
  have hocc : (∑ C ∈ Q.parts, ∑ D ∈ Q.parts,
      (C.card : K) * (D.card : K) *
        (if C = D then 0 else joinKernel lam p C D)) =
      (((ct p).parts.map fun r =>
        (((ct p).parts.erase r).map fun (s : ℕ) => (r : K) * (s : K) *
          if lam.parts = (((ct p).parts.erase r).erase s) + {r + s} then 1 else 0).sum).sum) := by
    change _ = ((Q.parts.val.map Finset.card).map _).sum
    rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    apply Finset.sum_congr rfl
    intro C hC
    exact (herase C).trans (hmap C hC)
  have ht := two_triangular_sum k g hs hd
  rw [htri, hfull, hocc] at ht
  exact ht

private theorem native_counted_join_row (b : RatFunc ℂ) {k : ℕ}
    (lam : Nat.Partition k) (p : P k) :
    S b k (indicator lam) p =
      (∑ q : Fin k, ∑ h : Fin q.val,
        if Component p (edgeVertex q) (earlierVertex q h 0) then
          indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) else 0) +
      (1 + b) / 2 * (((ct p).parts.map fun r =>
        (((ct p).parts.erase r).map fun (s : ℕ) => (r : RatFunc ℂ) * (s : RatFunc ℂ) *
          if lam.parts = (((ct p).parts.erase r).erase s) + {r + s} then 1 else 0).sum).sum) +
      b * ((ct p).parts.map fun r => (Nat.choose r 2 : RatFunc ℂ)).sum *
        indicator lam p := by
  rw [native_surgery_row]
  have hs : (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then
        indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p)
      else (1 + b) * joinIndicator lam p q h) =
    (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then
        indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) else 0) +
    (1 + b) * (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then 0 else
        (joinIndicator lam p q h : RatFunc ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    split <;> simp
  rw [hs]
  have he := external_pair_count (K := RatFunc ℂ) lam p
  linear_combination (1 + b) / 2 * he

private theorem orbit_card_of_period {A : Type*} [Fintype A] (f : Perm A) (a : A)
    (r : ℕ) (hr : 0 < r) (hperiod : (f ^ r) a = a)
    (hinj : Function.Injective (fun i : Fin r => (f ^ i.val) a)) :
    Nat.card {x : A // f.SameCycle a x} = r := by
  classical
  have hmod (n : ℕ) : (f ^ n) a = (f ^ (n % r)) a := by
    conv_lhs => rw [← Nat.mod_add_div n r]
    rw [pow_add, Perm.mul_apply, pow_mul,
      Perm.pow_apply_eq_self_of_apply_eq_self hperiod]
  let F : Fin r → {x : A // f.SameCycle a x} := fun i =>
    ⟨(f ^ i.val) a, (Perm.SameCycle.refl f a).pow_right⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j h
      exact hinj (congrArg Subtype.val h)
    · intro x
      obtain ⟨n, hn⟩ := x.property.exists_nat_pow_eq
      refine ⟨⟨n % r, Nat.mod_lt _ hr⟩, Subtype.ext ?_⟩
      exact (hmod n).symm.trans hn
  simpa only [Nat.card_fin] using
    (Nat.card_congr (Equiv.ofBijective F hF)).symm

private noncomputable def rotationOrbitFinset {k : ℕ} (p : P k) (a : Fin (2 * k)) :
    Finset (Fin (2 * k)) :=
  Finset.univ.filter fun x => (matchingPerm p * matchingPerm (e k)).SameCycle a x

private theorem rotation_orbit_mem {k : ℕ} (p : P k) (a x : Fin (2 * k)) :
    x ∈ rotationOrbitFinset p a ↔
      (matchingPerm p * matchingPerm (e k)).SameCycle a x := by
  simp only [rotationOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem rotation_orbit_cycle {k : ℕ} (p : P k) (a : Fin (2 * k)) :
    (matchingPerm p * matchingPerm (e k)).IsCycleOn (rotationOrbitFinset p a) := by
  let R := matchingPerm p * matchingPerm (e k)
  constructor
  · refine ⟨?_, R.injective.injOn, ?_⟩
    · intro x hx
      exact (rotation_orbit_mem p a _).mpr
        (((rotation_orbit_mem p a x).mp hx).apply_right)
    · intro y hy
      refine ⟨R.symm y, (rotation_orbit_mem p a _).mpr ?_, R.apply_symm_apply y⟩
      exact ((rotation_orbit_mem p a y).mp hy).symm_apply_right
  · intro x hx y hy
    exact ((rotation_orbit_mem p a x).mp hx).symm.trans
      ((rotation_orbit_mem p a y).mp hy)

private theorem rotation_orbit_card {k : ℕ} (p : P k) (a : Fin (2 * k)) :
    (rotationOrbitFinset p a).card = ((edgeComponents p).part (edgeIndex a)).card := by
  let F : (rotationOrbitFinset p a) ≃
      {x : Fin (2 * k) // (matchingPerm p * matchingPerm (e k)).SameCycle a x} :=
    Equiv.subtypeEquivRight (fun x => rotation_orbit_mem p a x)
  have h := Fintype.card_congr F
  rw [Fintype.card_coe, rotation_card] at h
  exact h

private theorem charge_swap {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (h : charge p a = charge p b) (x : Fin (2 * k)) :
    charge p (Equiv.swap a b x) = charge p x := by
  by_cases ha : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using h.symm
  · by_cases hb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using h
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem equal_act_rotation_charge {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (h : charge p a = charge p b) (x : Fin (2 * k)) :
    charge p ((matchingPerm (act a b p) * matchingPerm (e k)) x) = charge p x := by
  have hp : charge p (p.val a) = charge p (p.val b) := by
    rw [charge_partner, charge_partner, h]
  rw [rotation_act]
  simp only [Perm.mul_apply]
  rw [charge_swap p h, charge_swap p hp]
  exact (charge_of_sameCycle p
    ((Perm.SameCycle.refl (matchingPerm p * matchingPerm (e k)) x).apply_right)).symm

private theorem equal_act_on_rotation_orbit {k : ℕ} (p : P k) {a b x : Fin (2 * k)}
    (hab : charge p a = charge p b)
    (hx : (matchingPerm p * matchingPerm (e k)).SameCycle a x) :
    (matchingPerm (act a b p) * matchingPerm (e k)) x =
      Equiv.swap a b ((matchingPerm p * matchingPerm (e k)) x) := by
  have hne {u v : Fin (2 * k)} (h : charge p u = charge p v) : u ≠ p.val v := by
    intro he
    rw [he, charge_partner] at h
    cases charge p v <;> simp_all
  have hc : charge p ((matchingPerm p * matchingPerm (e k)) x) = charge p a :=
    (charge_of_sameCycle p hx.apply_right).symm
  rw [rotation_act]
  simp only [Perm.mul_apply]
  change Equiv.swap a b (Equiv.swap (p.val a) (p.val b)
    ((matchingPerm p * matchingPerm (e k)) x)) = _
  rw [Equiv.swap_apply_of_ne_of_ne (hne hc) (hne (hc.trans hab))]
  simp only [Perm.mul_apply]

private theorem cut_rotation_prefix {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    ∀ n : ℕ, n < d →
      ((matchingPerm (act a b p) * matchingPerm (e k)) ^ n) a =
        ((matchingPerm p * matchingPerm (e k)) ^ n) a := by
  let R := matchingPerm p * matchingPerm (e k)
  let T := matchingPerm (act a b p) * matchingPerm (e k)
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hf := rotation_orbit_cycle p a
  have hcharge : charge p a = charge p b :=
    charge_of_sameCycle p ((Perm.SameCycle.refl R a).pow_right |>.trans (hb.sameCycle R))
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hi := ih (by omega)
    have hnlt : n + 1 < (rotationOrbitFinset p a).card := lt_trans hn hd
    have hna : (R ^ (n + 1)) a ≠ a := by
      intro h
      have he := hf.injOn_pow_apply ha hnlt
        (show 0 < (rotationOrbitFinset p a).card by omega)
        (show (R ^ (n + 1)) a = (R ^ 0) a from h)
      omega
    have hnb : (R ^ (n + 1)) a ≠ b := by
      intro h
      have he := hf.injOn_pow_apply ha hnlt hd (h.trans hb.symm)
      omega
    change (T ^ (n + 1)) a = (R ^ (n + 1)) a
    rw [pow_succ', Perm.mul_apply, hi]
    rw [equal_act_on_rotation_orbit p hcharge ((Perm.SameCycle.refl R a).pow_right)]
    change Equiv.swap a b (R ((R ^ n) a)) = (R ^ (n + 1)) a
    rw [show R ((R ^ n) a) = (R ^ (n + 1)) a by
      simp only [pow_succ', Perm.mul_apply, R]]
    exact Equiv.swap_apply_of_ne_of_ne hna hnb

private theorem cut_rotation_period {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hdpos : 0 < d) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    ((matchingPerm (act a b p) * matchingPerm (e k)) ^ d) a = a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
  let R := matchingPerm p * matchingPerm (e k)
  have hsame : R.SameCycle a b := by
    rw [← hb]
    exact (Perm.SameCycle.refl R a).pow_right
  have hc := charge_of_sameCycle p hsame
  rw [pow_succ', Perm.mul_apply, cut_rotation_prefix p (m + 1) hd hb m (by omega)]
  rw [equal_act_on_rotation_orbit p hc ((Perm.SameCycle.refl R a).pow_right)]
  change Equiv.swap a b (R ((R ^ m) a)) = a
  rw [show R ((R ^ m) a) = (R ^ (m + 1)) a by
    simp only [pow_succ', Perm.mul_apply, R]]
  rw [hb, Equiv.swap_apply_right]

private theorem cut_rotation_size {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hdpos : 0 < d) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    ((edgeComponents (act a b p)).part (edgeIndex a)).card = d := by
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hi : Function.Injective (fun i : Fin d =>
      ((matchingPerm (act a b p) * matchingPerm (e k)) ^ i.val) a) := by
    intro i j hij
    dsimp only at hij
    rw [cut_rotation_prefix p d hd hb i.val i.isLt,
      cut_rotation_prefix p d hd hb j.val j.isLt] at hij
    apply Fin.ext
    exact (rotation_orbit_cycle p a).injOn_pow_apply ha
      (lt_trans i.isLt hd) (lt_trans j.isLt hd) hij
  have h := orbit_card_of_period
    (matchingPerm (act a b p) * matchingPerm (e k)) a d hdpos
    (cut_rotation_period p d hdpos hd hb) hi
  have hr : Nat.card {x : Fin (2 * k) //
      (matchingPerm (act a b p) * matchingPerm (e k)).SameCycle a x} =
      ((edgeComponents (act a b p)).part (edgeIndex a)).card := by
    rw [Nat.card_eq_fintype_card]
    exact rotation_card (act a b p) a
  exact hr.symm.trans h

private theorem bounded_power_of_period {A : Type*} [Finite A]
    (f : Perm A) {a b : A} (d : ℕ) (hd : 0 < d) (hp : (f ^ d) a = a)
    (hb : f.SameCycle a b) : ∃ n : Fin d, (f ^ n.val) a = b := by
  obtain ⟨n, hn⟩ := hb.exists_nat_pow_eq
  refine ⟨⟨n % d, Nat.mod_lt _ hd⟩, ?_⟩
  have hmod : (f ^ n) a = (f ^ (n % d)) a := by
    conv_lhs => rw [← Nat.mod_add_div n d]
    rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self hp]
  exact hmod.symm.trans hn

private theorem equal_act_sameCycle_charge {k : ℕ} (p : P k) {a b x y : Fin (2 * k)}
    (hab : charge p a = charge p b)
    (hxy : (matchingPerm (act a b p) * matchingPerm (e k)).SameCycle x y) :
    charge p x = charge p y := by
  let T := matchingPerm (act a b p) * matchingPerm (e k)
  have hpown (n : ℕ) : charge p ((T ^ n) x) = charge p x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, equal_act_rotation_charge p hab]
      exact ih
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn]
  exact (hpown n).symm

private theorem cut_separates {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hdpos : 0 < d) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    ¬ Component (act a b p) a b := by
  let R := matchingPerm p * matchingPerm (e k)
  let q := act a b p
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hsame : R.SameCycle a b := by
    rw [← hb]
    exact (Perm.SameCycle.refl R a).pow_right
  have hc := charge_of_sameCycle p hsame
  intro hconn
  rcases (connected_iff_rotation_orbits (matchingPerm q) (matchingPerm (e k))
    q.property.1 (e k).property.1 a b).mp hconn with h | h
  · obtain ⟨n, hn⟩ := bounded_power_of_period
      (matchingPerm q * matchingPerm (e k)) d hdpos
      (cut_rotation_period p d hdpos hd hb) h
    rw [cut_rotation_prefix p d hd hb n.val n.isLt] at hn
    have he := (rotation_orbit_cycle p a).injOn_pow_apply ha
      (lt_trans n.isLt hd) hd (hn.trans hb.symm)
    exact (Nat.ne_of_lt n.isLt) he
  · have he := equal_act_sameCycle_charge p hc h
    change charge p (Equiv.swap a b (p.val (Equiv.swap a b a))) = charge p b at he
    rw [charge_swap p hc, Equiv.swap_apply_left, charge_partner] at he
    cases charge p b <;> simp_all

private theorem act_comm {k : ℕ} (p : P k) (a b : Fin (2 * k)) :
    act b a p = act a b p := by
  apply Subtype.ext
  funext x
  change Equiv.swap b a (p.val (Equiv.swap b a x)) =
    Equiv.swap a b (p.val (Equiv.swap a b x))
  rw [Equiv.swap_comm b a]

private theorem cut_rotation_other_size {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hdpos : 0 < d) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    ((edgeComponents (act a b p)).part (edgeIndex b)).card =
      (rotationOrbitFinset p a).card - d := by
  let R := matchingPerm p * matchingPerm (e k)
  let r := (rotationOrbitFinset p a).card
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hsame : R.SameCycle a b := by
    rw [← hb]
    exact (Perm.SameCycle.refl R a).pow_right
  have heq : rotationOrbitFinset p b = rotationOrbitFinset p a := by
    ext x
    rw [rotation_orbit_mem, rotation_orbit_mem]
    exact ⟨fun h => hsame.trans h, fun h => hsame.symm.trans h⟩
  have hback : (R ^ (r - d)) b = a := by
    rw [← hb, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hd.le]
    exact (rotation_orbit_cycle p a).pow_card_apply ha
  have hpos : 0 < r - d := Nat.sub_pos_of_lt hd
  have hlt : r - d < (rotationOrbitFinset p b).card := by
    rw [heq]
    dsimp [r] at *
    omega
  have h := cut_rotation_size p (a := b) (b := a) (r - d) hpos hlt hback
  rwa [act_comm] at h

private theorem ct_cut {k : ℕ} (p : P k) {a b : Fin (2 * k)}
    (d : ℕ) (hdpos : 0 < d) (hd : d < (rotationOrbitFinset p a).card)
    (hb : ((matchingPerm p * matchingPerm (e k)) ^ d) a = b) :
    (ct (act a b p)).parts =
      (ct p).parts.erase (rotationOrbitFinset p a).card +
        {d, (rotationOrbitFinset p a).card - d} := by
  let q := act a b p
  let Q := edgeComponents q
  let A := Q.part (edgeIndex a)
  let B := Q.part (edgeIndex b)
  let r := (rotationOrbitFinset p a).card
  let ms := (ct q).parts
  let base := (ms.erase d).erase (r - d)
  have hsep := cut_separates p d hdpos hd hb
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hAc : A.card = d := cut_rotation_size p d hdpos hd hb
  have hBc : B.card = r - d := cut_rotation_other_size p d hdpos hd hb
  have hAB : A ≠ B := by
    intro h
    apply hsep
    apply (component_iff_edge_components q a b).mpr
    apply (edge_component_membership q (edgeIndex a) (edgeIndex b)).mp
    change edgeIndex b ∈ A
    rw [h]
    exact Q.mem_part (Finset.mem_univ _)
  have hdm : d ∈ ms := by
    change d ∈ Q.parts.val.map Finset.card
    exact Multiset.mem_map.mpr ⟨A, hA, hAc⟩
  have hem : r - d ∈ ms.erase d := by
    change r - d ∈ (Q.parts.val.map Finset.card).erase d
    rw [← hAc, ← Multiset.map_erase_of_mem Finset.card _ hA]
    exact Multiset.mem_map.mpr ⟨B, Finset.mem_erase.mpr ⟨hAB.symm, hB⟩,
      hBc.trans (congrArg (r - ·) hAc).symm⟩
  have hrestore : ms = base + {d, r - d} := by
    calc
      ms = d ::ₘ ms.erase d := (Multiset.cons_erase hdm).symm
      _ = d ::ₘ (r - d) ::ₘ base :=
        congrArg (Multiset.cons d) (Multiset.cons_erase hem).symm
      _ = _ := by simp only [← Multiset.singleton_add]; ac_rfl
  have hjoin : (ct p).parts = base + {r} := by
    have h := ct_join q hsep
    rw [act_involutive, hAc, hBc,
      show d + (r - d) = r by dsimp [r]; omega] at h
    exact h
  have herase : (ct p).parts.erase r = base := by
    rw [hjoin, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  change ms = (ct p).parts.erase r + {d, r - d}
  rw [herase]
  exact hrestore

private theorem rotation_identity_reverse {k : ℕ} (p : P k) (n : ℕ)
    (x : Fin (2 * k)) :
    ((matchingPerm p * matchingPerm (e k)) ^ n)
      ((e k).val (((matchingPerm p * matchingPerm (e k)) ^ n) x)) = (e k).val x := by
  let R := matchingPerm p * matchingPerm (e k)
  have hstep (y : Fin (2 * k)) : R ((e k).val (R y)) = (e k).val y := by
    change p.val ((e k).val ((e k).val (p.val ((e k).val y)))) = (e k).val y
    rw [(e k).property.1, p.property.1]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (R ^ (n + 1)) ((e k).val ((R ^ (n + 1)) x)) = (e k).val x
    calc
      _ = (R ^ n) (R ((e k).val (R ((R ^ n) x)))) := by
        rw [pow_succ R n]
        simp only [Perm.mul_apply]
        rw [show (R ^ n) (R x) = R ((R ^ n) x) by
          have he : R ^ n * R = R * R ^ n := by rw [← pow_succ, ← pow_succ']
          exact congrArg (fun f : Perm (Fin (2 * k)) => f x) he]
      _ = (R ^ n) ((e k).val ((R ^ n) x)) := by rw [hstep]
      _ = (e k).val x := ih

private theorem ct_equal_act_identity_partners {k : ℕ} (p : P k)
    {a b : Fin (2 * k)} (hc : Component p a b)
    (hcharge : charge p a = charge p b) (hne : a ≠ b) :
    ct (act a b p) = ct (act ((e k).val b) ((e k).val a) p) := by
  let R := matchingPerm p * matchingPerm (e k)
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hb : b ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a b).mpr ((same_charge_iff p hc).mp hcharge)
  obtain ⟨d, hd, hdb⟩ := (rotation_orbit_cycle p a).exists_pow_eq ha hb
  have hdpos : 0 < d := by
    by_contra h
    have hz : d = 0 := by omega
    exact hne (by simpa only [hz, pow_zero, Perm.one_apply] using hdb)
  have hback : (R ^ d) ((e k).val b) = (e k).val a := by
    rw [← hdb]
    exact rotation_identity_reverse p d a
  have hpart : (edgeComponents p).part (edgeIndex b) =
      (edgeComponents p).part (edgeIndex a) := by
    apply (edgeComponents p).part_eq_of_mem
      ((edgeComponents p).part_mem.mpr (Finset.mem_univ _))
    exact (edge_component_membership p _ _).mpr
      ((component_iff_edge_components p a b).mp hc)
  have hr : (rotationOrbitFinset p ((e k).val b)).card =
      (rotationOrbitFinset p a).card := by
    rw [rotation_orbit_card, rotation_orbit_card, edgeIndex_identity_partner, hpart]
  apply Nat.Partition.ext
  rw [ct_cut p d hdpos hd hdb,
    ct_cut p d hdpos (by rwa [hr]) hback, hr]

private def sameVertex {k : ℕ} (p : P k) (a : Fin (2 * k)) (j : Fin k) :
    Fin (2 * k) :=
  if charge p (edgeVertex j) = charge p a then edgeVertex j
    else (e k).val (edgeVertex j)

private theorem sameVertex_index {k : ℕ} (p : P k) (a : Fin (2 * k)) (j : Fin k) :
    edgeIndex (sameVertex p a j) = j := by
  unfold sameVertex
  split
  · exact edgeIndex_vertex j
  · rw [edgeIndex_identity_partner, edgeIndex_vertex]

private theorem sameVertex_charge {k : ℕ} (p : P k) (a : Fin (2 * k)) (j : Fin k) :
    charge p (sameVertex p a j) = charge p a := by
  unfold sameVertex
  split
  · assumption
  · rw [charge_identity_partner]
    cases hj : charge p (edgeVertex j) <;> cases ha : charge p a <;> simp_all

private theorem sameVertex_selected {k : ℕ} (p : P k) (q : Fin k) (h : Fin q.val) :
    sameVertex p (edgeVertex q) (⟨h.val, by omega⟩ : Fin k) =
      equalChargeVertex p q h := by
  apply edgeIndex_charge_injective p
  · rw [sameVertex_index, (selected_indices p q h).1]
  · exact (sameVertex_charge p _ _).trans (selected_charges p q h).1.symm

private theorem sameVertex_act_ct_symm {k : ℕ} (p : P k) (i j : Fin k)
    (hc : Component p (edgeVertex i) (edgeVertex j)) (hne : i ≠ j) :
    ct (act (sameVertex p (edgeVertex i) j) (edgeVertex i) p) =
      ct (act (sameVertex p (edgeVertex j) i) (edgeVertex j) p) := by
  by_cases h : charge p (edgeVertex i) = charge p (edgeVertex j)
  · simp only [sameVertex, if_pos h, if_pos h.symm]
    rw [act_comm p (edgeVertex j) (edgeVertex i)]
  · have hh : charge p (edgeVertex j) ≠ charge p (edgeVertex i) := Ne.symm h
    simp only [sameVertex, if_neg h, if_neg hh]
    have hc' : Component p (edgeVertex i) ((e k).val (edgeVertex j)) :=
      hc.tail (Or.inr rfl)
    have he : charge p (edgeVertex i) = charge p ((e k).val (edgeVertex j)) := by
      rw [charge_identity_partner]
      cases hi : charge p (edgeVertex i) <;> cases hj : charge p (edgeVertex j) <;>
        simp_all
    have hn : edgeVertex i ≠ (e k).val (edgeVertex j) := by
      intro heq
      apply hne
      have hi := congrArg edgeIndex heq
      simpa only [edgeIndex_vertex, edgeIndex_identity_partner] using hi
    have ht := ct_equal_act_identity_partners p hc' he hn
    rw [(e k).property.1] at ht
    rw [act_comm p (edgeVertex i) ((e k).val (edgeVertex j)), ht,
      act_comm p ((e k).val (edgeVertex i)) (edgeVertex j)]

private noncomputable def cutPair {k : ℕ} (lam : Nat.Partition k) (p : P k)
    (i j : Fin k) : RatFunc ℂ :=
  if i = j then 0 else
    if Component p (edgeVertex i) (edgeVertex j) then
      indicator lam (act (sameVertex p (edgeVertex i) j) (edgeVertex i) p) else 0

private noncomputable def cutKernel {k : ℕ} (lam : Nat.Partition k) (p : P k)
    (r : ℕ) : RatFunc ℂ :=
  ∑ d ∈ Finset.Ioo 0 r,
    if lam.parts = (ct p).parts.erase r + {d, r - d} then 1 else 0

private theorem cutPair_symm {k : ℕ} (lam : Nat.Partition k) (p : P k)
    (i j : Fin k) : cutPair lam p i j = cutPair lam p j i := by
  by_cases he : i = j
  · subst j; rfl
  · by_cases hc : Component p (edgeVertex i) (edgeVertex j)
    · simp only [cutPair, if_neg he, if_neg (Ne.symm he), if_pos hc,
        if_pos (component_symm p hc), indicator,
        sameVertex_act_ct_symm p i j hc he]
    · have hc' : ¬ Component p (edgeVertex j) (edgeVertex i) :=
        fun h => hc (component_symm p h)
      simp only [cutPair, if_neg he, if_neg (Ne.symm he), if_neg hc, if_neg hc']

private theorem cutPair_root_sum {k : ℕ} (lam : Nat.Partition k) (p : P k)
    (i : Fin k) :
    (∑ j : Fin k, cutPair lam p i j) =
      cutKernel lam p ((edgeComponents p).part i).card := by
  let a := edgeVertex i
  let R := matchingPerm p * matchingPerm (e k)
  let C := (edgeComponents p).part i
  let r := (rotationOrbitFinset p a).card
  have ha : a ∈ rotationOrbitFinset p a :=
    (rotation_orbit_mem p a a).mpr (Perm.SameCycle.refl _ _)
  have hr : 0 < r := Finset.card_pos.mpr ⟨a, ha⟩
  have hrc : r = C.card := by
    dsimp only [r, C, a]
    rw [rotation_orbit_card, edgeIndex_vertex]
  let F : Fin r → {x : Fin (2 * k) // R.SameCycle a x} :=
    fun d => ⟨(R ^ d.val) a, (Perm.SameCycle.refl R a).pow_right⟩
  have hF : Function.Bijective F := by
    constructor
    · intro d e he
      apply Fin.ext
      exact (rotation_orbit_cycle p a).injOn_pow_apply ha d.isLt e.isLt
        (congrArg Subtype.val he)
    · intro x
      obtain ⟨n, hn, he⟩ := (rotation_orbit_cycle p a).exists_pow_eq ha
        ((rotation_orbit_mem p a x.val).mpr x.property)
      exact ⟨⟨n, hn⟩, Subtype.ext he⟩
  let G : {x : Fin (2 * k) // R.SameCycle a x} → C := fun x =>
    ⟨edgeIndex x.val, by
      simpa only [orbitEdge, a, edgeIndex_vertex, C] using (orbitEdge p a x).property⟩
  have hG : Function.Bijective G := by
    constructor
    · intro x y he
      apply (orbitEdge_bijective p a).1
      apply Subtype.ext
      change edgeIndex x.val = edgeIndex y.val
      exact congrArg (fun z : C => z.val) he
    · intro j
      obtain ⟨x, hx⟩ := (orbitEdge_bijective p a).2
        ⟨j.val, by simpa only [a, edgeIndex_vertex, C] using j.property⟩
      refine ⟨x, Subtype.ext ?_⟩
      change edgeIndex x.val = j.val
      exact congrArg (fun z : {j : Fin k //
        j ∈ (edgeComponents p).part (edgeIndex a)} => z.val) hx
  let E : Fin r ≃ C := (Equiv.ofBijective F hF).trans (Equiv.ofBijective G hG)
  have hidx (d : Fin r) : (E d).val = edgeIndex ((R ^ d.val) a) := rfl
  have hv (d : Fin r) : sameVertex p a (E d).val = (R ^ d.val) a := by
    apply edgeIndex_charge_injective p
    · rw [sameVertex_index, hidx]
    · exact (sameVertex_charge p a _).trans
        (charge_of_sameCycle p ((Perm.SameCycle.refl R a).pow_right))
  have hz : (E ⟨0, hr⟩).val = i := by
    rw [hidx]
    exact edgeIndex_vertex i
  have hdiag (d : Fin r) : (E d).val = i ↔ d.val = 0 := by
    constructor
    · intro h
      exact congrArg Fin.val (E.injective (Subtype.ext (h.trans hz.symm)))
    · intro h
      have he : d = ⟨0, hr⟩ := Fin.ext h
      rw [he, hz]
  have hrestrict : (∑ j : Fin k, cutPair lam p i j) =
      ∑ j ∈ C, if j = i then 0 else
        indicator lam (act (sameVertex p a j) a p) := by
    have hzero (j : Fin k) (hj : j ∉ C) : cutPair lam p i j = 0 := by
      have hc : ¬ Component p (edgeVertex i) (edgeVertex j) :=
        fun h => hj ((edge_component_membership p i j).mpr h)
      simp only [cutPair, if_neg hc, ite_self]
    calc
      _ = ∑ j ∈ C, cutPair lam p i j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ C)
        intro j _ hj
        exact hzero j hj
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hc := (edge_component_membership p i j).mp hj
        simp only [cutPair, if_pos hc, a, eq_comm]
  have hpoint (d : Fin r) :
      (if (E d).val = i then (0 : RatFunc ℂ) else
        indicator lam (act (sameVertex p a (E d).val) a p)) =
      if d.val = 0 then 0 else
        if lam.parts = (ct p).parts.erase r + {d.val, r - d.val} then 1 else 0 := by
    by_cases hd : d.val = 0
    · rw [if_pos hd, if_pos ((hdiag d).mpr hd)]
    · rw [if_neg hd, if_neg (fun h => hd ((hdiag d).mp h)), hv,
        act_comm p a ((R ^ d.val) a)]
      unfold indicator
      apply if_congr _ rfl rfl
      exact Nat.Partition.ext_iff.trans (by
        rw [ct_cut p d.val (by omega) d.isLt rfl]
        exact eq_comm)
  calc
    _ = ∑ j ∈ C, if j = i then 0 else
        indicator lam (act (sameVertex p a j) a p) := hrestrict
    _ = ∑ j : C, if j.val = i then 0 else
        indicator lam (act (sameVertex p a j.val) a p) :=
      (Finset.sum_coe_sort C _).symm
    _ = ∑ d : Fin r, if (E d).val = i then 0 else
        indicator lam (act (sameVertex p a (E d).val) a p) :=
      (E.sum_comp _).symm
    _ = ∑ d : Fin r, if d.val = 0 then 0 else
        if lam.parts = (ct p).parts.erase r + {d.val, r - d.val} then 1 else 0 :=
      Finset.sum_congr rfl (fun d _ => hpoint d)
    _ = ∑ d ∈ (Finset.univ.filter fun d : Fin r => 0 < d.val),
        if lam.parts = (ct p).parts.erase r + {d.val, r - d.val} then 1 else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.val = 0
      · simp [hd]
      · rw [if_neg hd, if_pos (show 0 < d.val by omega)]
    _ = cutKernel lam p r := by
      unfold cutKernel
      apply Finset.sum_bij (fun d _ => d.val)
      · intro d hd
        exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hd).2, d.isLt⟩
      · intro d hd e he h
        exact Fin.ext h
      · intro d hd
        obtain ⟨hpos, hlt⟩ := Finset.mem_Ioo.mp hd
        exact ⟨⟨d, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
      · intro d hd
        rfl
    _ = _ := by rw [hrc]

private theorem native_cut_count {k : ℕ} (lam : Nat.Partition k) (p : P k) :
    (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then
        indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) else 0) =
    (((ct p).parts.map fun (r : ℕ) => (r : RatFunc ℂ) / 2 *
      ∑ d ∈ Finset.Ioo 0 r,
        if lam.parts = (ct p).parts.erase r + {d, r - d} then 1 else 0).sum) := by
  have ht := two_triangular_sum k (cutPair lam p) (cutPair_symm lam p)
    (by intro i; simp only [cutPair, if_true])
  have htri : (∑ q : Fin k, ∑ h : Fin q.val,
      cutPair lam p q ⟨h.val, by omega⟩) =
    (∑ q : Fin k, ∑ h : Fin q.val,
      if Component p (edgeVertex q) (earlierVertex q h 0) then
        indicator lam (act (equalChargeVertex p q h) (edgeVertex q) p) else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro h _
    have hne : q ≠ (⟨h.val, by omega⟩ : Fin k) := by
      intro he
      have hh := congrArg Fin.val he
      change q.val = h.val at hh
      omega
    have hv : edgeVertex (⟨h.val, by omega⟩ : Fin k) = earlierVertex q h 0 := by
      apply Fin.ext
      simp only [edgeVertex, earlierVertex, Fin.val_zero, zero_add]
    simp only [cutPair, if_neg hne, hv, sameVertex_selected]
  rw [htri] at ht
  simp_rw [cutPair_root_sum] at ht
  rw [component_sum p (fun C => cutKernel lam p C.card)] at ht
  have hmap : (∑ C ∈ (edgeComponents p).parts,
      (C.card : RatFunc ℂ) * cutKernel lam p C.card) =
    2 * (((ct p).parts.map fun (r : ℕ) => (r : RatFunc ℂ) / 2 *
      ∑ d ∈ Finset.Ioo 0 r,
        if lam.parts = (ct p).parts.erase r + {d, r - d} then 1 else 0).sum) := by
    change _ = 2 * (((edgeComponents p).parts.val.map Finset.card).map _).sum
    rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C hC
    dsimp only [Function.comp_def, cutKernel]
    ring
  rw [hmap] at ht
  exact (mul_left_cancel₀ (two_ne_zero : (2 : RatFunc ℂ) ≠ 0)) ht

/-- Exact occurrence formula, indexed by a source partition and a target partition.
The ordered join sum removes two occurrences and divides by two. -/
noncomputable def rowCoefficient {K : Type*} [Field K] [CharZero K] (b : K)
    {k : ℕ} (rho lam : Nat.Partition k) : K :=
  ((rho.parts.map fun (r : ℕ) =>
      (r : K) / 2 * ∑ d ∈ Finset.Ioo 0 r,
        if lam.parts = (rho.parts.erase r) + {d, r - d} then 1 else 0).sum) +
  (1 + b) / 2 * ((rho.parts.map fun (r : ℕ) =>
    ((rho.parts.erase r).map fun (s : ℕ) =>
      (r : K) * (s : K) *
        if lam.parts = ((rho.parts.erase r).erase s) + {r + s} then 1 else 0).sum).sum) +
  b * ((rho.parts.map fun (r : ℕ) => (Nat.choose r 2 : K)).sum) *
    (if lam = rho then 1 else 0)

/-- The exact native row goal, with no correspondence hypothesis. -/
def NativeRow : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (lam : Nat.Partition k) (p : P k),
    S (RatFunc.X : RatFunc ℂ) k (indicator lam) p =
      rowCoefficient (RatFunc.X : RatFunc ℂ) (ct p) lam

/-- The literal native operator has the occurrence row, for every actual output. -/
theorem native_row (b : RatFunc ℂ) {k : ℕ} (lam : Nat.Partition k) (p : P k) :
    S b k (indicator lam) p = rowCoefficient b (ct p) lam := by
  rw [native_counted_join_row, native_cut_count]
  simp only [rowCoefficient, indicator, eq_comm]

/-- C1 with the concrete coefficients c_lambda(rho) = rowCoefficient X rho lambda. -/
theorem native_C1 (k : ℕ) (lam : Nat.Partition k) :
    S (RatFunc.X : RatFunc ℂ) k (indicator lam) =
      fun p => rowCoefficient (RatFunc.X : RatFunc ℂ) (ct p) lam := by
  funext p
  exact native_row _ lam p

theorem nativeRow : NativeRow := by
  intro k _hk lam p
  exact native_row _ lam p

#check ct
#check component_card
#check rotation_card
#check rotation_component_size
#check same_charge_iff
#check rotation_act
#check partner_term
#check selected_rotation_cases
#check ct_oriented
#check native_pair_expansion
#check native_indicator_pair_expansion
#check NativeRow
#check ct_opposite_act
#check internal_pair_count
#check ct_join
#check native_surgery_row
#check external_pair_count
#check native_counted_join_row
#check native_row
#check native_C1
#check nativeRow
#print axioms component_card
#print axioms rotation_card
#print axioms rotation_component_size
#print axioms same_charge_iff
#print axioms rotation_act
#print axioms partner_term
#print axioms selected_rotation_cases
#print axioms ct_oriented
#print axioms native_pair_expansion
#print axioms native_indicator_pair_expansion
#print axioms ct_opposite_act
#print axioms internal_pair_count
#print axioms ct_join
#print axioms native_surgery_row
#print axioms external_pair_count
#print axioms native_counted_join_row
#print axioms ct_cut
#print axioms native_cut_count
#print axioms native_row
#print axioms native_C1
#print axioms nativeRow

end D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyRow
