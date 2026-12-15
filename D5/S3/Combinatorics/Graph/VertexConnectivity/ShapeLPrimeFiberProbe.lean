/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimeFiberProbe
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimeFiberProbe
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Type]
   utility: none
   digest: The prime internal degree excludes singly labeled atoms with small boundaries. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeEight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The prime two-fiber obstruction

In a regular bipartite relation, left transitivity makes the cardinality of an
identical-neighborhood class divide both the left part size and the right degree.
For the prime degree and equal fiber sizes considered here, this rules out twins.
A prime-order element of a left stabilizer then forces two fixed left vertices
to share the same right neighborhood.

In a singly labeled atom of internal degree `3 * p` and boundary size at most
five, every vertex has `p` neighbors in each of three distinct label fibers.
Four labels give a complete quotient and a relation of the above kind.
At five labels, every realized omission class in a fiber contains at least
`p` vertices. A fiber has fewer than `2 * p` vertices, so the omission is
constant and the resulting cubic quotient contradicts handshaking.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset Equiv MulAction

/-- The identical-neighborhood classes of a left-transitive relation have equal size.
That size divides the left part size and every positive right degree. -/
private theorem left_neighborhood_injective {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬p ∣ Fintype.card A)
    (hleft : ∀ a, (univ.filter (R a)).card = p)
    (hright : ∀ b, (univ.filter fun a => R a b).card = p)
    (H : Subgroup (Perm A × Perm B))
    (hpres : ∀ (g : H) a b, R (g.val.1 a) (g.val.2 b) ↔ R a b)
    (htrans : ∀ a a', ∃ g : H, g.val.1 a = a') :
    Function.Injective (fun a => univ.filter (R a)) := by
  classical
  let N (a : A) : Finset B := univ.filter (R a)
  change Function.Injective N
  intro a a' haa'
  let C (x : A) : Finset A := univ.filter fun y => N y = N x
  let m := (C a).card
  have hmem (x : A) (b : B) : b ∈ N x ↔ R x b := by simp [N]
  have hclass (x : A) : (C x).card = m := by
    obtain ⟨g, hg⟩ := htrans x a
    unfold m
    apply Finset.card_equiv g.val.1
    intro y
    simp only [C, mem_filter, mem_univ, true_and, ← hg]
    constructor
    · intro h
      ext b
      obtain ⟨z, rfl⟩ := g.val.2.surjective b
      simpa only [hmem, hpres] using (Finset.ext_iff.mp h z)
    · intro h
      ext b
      simpa only [hmem, hpres] using (Finset.ext_iff.mp h (g.val.2 b))
  have hdvd (S : Finset A) (hS : ∀ x ∈ S, ∀ y, N y = N x → y ∈ S) : m ∣ S.card := by
    have hterm (F : Finset B) (hF : F ∈ S.image N) :
        (S.filter fun y => N y = F).card = m := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hF
      suffices (S.filter fun y => N y = N x) = C x by rw [this, hclass]
      ext y
      simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hy => ⟨hS x hx y hy, hy⟩⟩
    rw [card_eq_sum_card_image N S, sum_const_nat hterm, Nat.mul_comm]
    exact dvd_mul_right m (S.image N).card
  have ht : m ∣ Fintype.card A := hdvd univ (by simp)
  have hNpos : 0 < (N a).card := by
    rw [show (N a).card = p from hleft a]
    exact hp.pos
  obtain ⟨b, hb⟩ := card_pos.mp hNpos
  have hdeg : m ∣ p := by
    rw [← hright b]
    apply hdvd
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    apply (hmem y b).mp
    rw [hy]
    exact (hmem x b).mpr hx
  have hm : (C a).card = 1 :=
    ((Nat.dvd_prime hp).mp hdeg).resolve_right (fun h => hndvd (h ▸ ht))
  have ha : a ∈ C a := by simp [C]
  have ha' : a' ∈ C a := by simp [C, haa']
  obtain ⟨x, hx⟩ := card_eq_one.mp hm
  rw [hx, mem_singleton] at ha ha'
  exact ha.trans ha'.symm

private theorem prime_order_cycle {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : Nat.Prime p) {σ : Perm X} (hpow : σ ^ p = 1) (hne : σ ≠ 1)
    (hcard : Fintype.card X < 2 * p) : σ.IsCycle ∧ σ.support.card = p := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have horder : orderOf σ = p := orderOf_eq_prime hpow hne
  have hcycle := Perm.isCycle_of_prime_order' (σ := σ) (by rwa [horder]) (by rwa [horder])
  exact ⟨hcycle, hcycle.orderOf.symm.trans horder⟩

/-- Equal fibers of size `t` with `2 * t = 3 * p + 1` cannot carry a `p`-regular relation
with a joint automorphism group transitive on the left and locally transitive there. -/
private theorem prime_two_fiber_obstruction {A B : Type*} [Fintype A] [Fintype B]
    {p t : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (ht : 2 * t = 3 * p + 1)
    (hA : Fintype.card A = t) (hB : Fintype.card B = t)
    (R : A → B → Prop) [DecidableRel R]
    (hleft : ∀ a, (univ.filter (R a)).card = p)
    (hright : ∀ b, (univ.filter fun a => R a b).card = p)
    (H : Subgroup (Perm A × Perm B))
    (hpres : ∀ (g : H) a b, R (g.val.1 a) (g.val.2 b) ↔ R a b)
    (htrans : ∀ a a', ∃ g : H, g.val.1 a = a')
    (hlocal : ∀ a b b', R a b → R a b' →
      ∃ g : H, g.val.1 a = a ∧ g.val.2 b = b') : False := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hpt : p < t := by omega
  have ht2 : t < 2 * p := by omega
  have hndvd : ¬p ∣ Fintype.card A := by
    rw [hA]
    exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by simpa using hpt)
      (by simpa [Nat.mul_comm] using ht2)
  have hinj := left_neighborhood_injective R hp hndvd hleft hright H hpres htrans
  have hApos : 0 < Fintype.card A := by omega
  let a : A := Classical.choice (Fintype.card_pos_iff.mp hApos)
  let N : Finset B := univ.filter (R a)
  have hN : N.card = p := hleft a
  have hmem (b : B) : b ∈ N ↔ R a b := by simp [N]
  have hNpos : 0 < N.card := hN.symm ▸ hp.pos
  obtain ⟨b, hb⟩ := card_pos.mp hNpos
  -- Restrict the right action of the left stabilizer to the neighbors of a.
  let leftHom : H →* Perm A := (MonoidHom.fst _ _).comp H.subtype
  let _ : MulAction H A := MulAction.compHom A leftHom
  let K := stabilizer H a
  have hfix (g : K) : g.val.val.1 a = a := g.property
  let _ : MulAction K N := {
    smul g z := ⟨g.val.val.2 z.val, (hmem _).mpr
      ((hfix g ▸ hpres g.val a z.val).mpr ((hmem _).mp z.property))⟩
    one_smul _ := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl
  }
  let z : N := ⟨b, hb⟩
  have horbit : ∀ y : N, y ∈ orbit K z := by
    intro y
    obtain ⟨g, hga, hgy⟩ := hlocal a b y.val ((hmem _).mp hb) ((hmem _).mp y.property)
    exact mem_orbit_iff.mpr ⟨⟨g, hga⟩, Subtype.ext hgy⟩
  let orbitEquiv : orbit K z ≃ N :=
    ⟨Subtype.val, fun y => ⟨y, horbit y⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (orbit K z) := Fintype.ofFinite _
  let _ : Fintype (stabilizer K z) := Fintype.ofFinite _
  have hcardOrbit : Fintype.card (orbit K z) = p := by
    rw [Fintype.card_congr orbitEquiv, Fintype.card_coe, hN]
  have hdvd : p ∣ Fintype.card K :=
    ⟨_, (card_orbit_mul_card_stabilizer_eq_card_group K z).symm.trans
      (congrArg (· * Fintype.card (stabilizer K z)) hcardOrbit)⟩
  obtain ⟨g, horder⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hgpow : g ^ p = 1 := horder ▸ pow_orderOf_eq_one g
  let σ : Perm A := g.val.val.1
  let τ : Perm B := g.val.val.2
  let pairHom := H.subtype.comp K.subtype
  let σHom := (MonoidHom.fst (Perm A) (Perm B)).comp pairHom
  let τHom := (MonoidHom.snd (Perm A) (Perm B)).comp pairHom
  have hσpow : σ ^ p = 1 := by
    change σHom g ^ p = 1
    rw [← map_pow, hgpow, map_one]
  have hτpow : τ ^ p = 1 := by
    change τHom g ^ p = 1
    rw [← map_pow, hgpow, map_one]
  have hstep (x : A) (y : B) : R (σ x) (τ y) ↔ R x y := hpres g.val x y
  -- A trivial right projection would make every left vertex a twin of its image.
  have hτne : τ ≠ 1 := by
    intro he
    have hσone : σ = 1 := by
      apply Equiv.ext
      intro x
      change σ x = x
      apply hinj
      ext y
      simpa only [he, Perm.one_apply, mem_filter, mem_univ, true_and] using hstep x y
    have hgone : g = 1 := Subtype.ext (Subtype.ext (Prod.ext hσone he))
    exact hp.ne_one (horder.symm.trans (hgone ▸ orderOf_one))
  obtain ⟨hcycle, hsupp⟩ := prime_order_cycle hp hτpow hτne (by rwa [hB])
  have hleftSupport : σ.support.card ≤ p := by
    by_cases he : σ = 1
    · simp [he]
    · exact (prime_order_cycle hp hσpow he (by rwa [hA])).2.le
  -- A fixed left vertex has too many neighbors to avoid the right cycle.
  have hfixed (x : A) (hx : σ x = x) : univ.filter (R x) = τ.support := by
    have hmeet : ∃ y ∈ τ.support, R x y := by
      by_contra! hc
      have hsub : univ.filter (R x) ⊆ univ \ τ.support := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        exact mem_sdiff.mpr ⟨mem_univ y, fun hs => hc y hs hy⟩
      have hle := card_le_card hsub
      rw [hleft x, card_univ_sdiff, hB, hsupp] at hle
      omega
    obtain ⟨y, hy, hxy⟩ := hmeet
    have hpow (n : ℕ) : R x ((τ ^ n) y) := by
      induction n with
      | zero => simpa using hxy
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (hx ▸ hstep x ((τ ^ n) y)).mpr ih
    have hsub : τ.support ⊆ univ.filter (R x) := by
      intro w hw
      obtain ⟨n, rfl⟩ := hcycle.exists_pow_eq (Perm.mem_support.mp hy) (Perm.mem_support.mp hw)
      exact mem_filter.mpr ⟨mem_univ _, hpow n⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hleft x, hsupp])).symm
  have hfixedCount : 1 < (univ \ σ.support).card := by
    rw [card_univ_sdiff, hA]
    omega
  have hNsupport : N = τ.support := hfixed a (hfix g)
  obtain ⟨x, hx, hne⟩ := exists_mem_ne hfixedCount a
  have hxf : σ x = x := by
    by_contra h
    exact (mem_sdiff.mp hx).2 (Perm.mem_support.mpr h)
  exact hne (hinj ((hfixed x hxf).trans hNsupport.symm))

#print axioms prime_two_fiber_obstruction

private theorem card_eq_card_image_mul_of_trans {V : Type*} [DecidableEq V]
    (S : Finset V) (label : V → V) {x : V} (hx : x ∈ S)
    (htrans : ∀ y ∈ S, ∃ f : Perm V, f x = y ∧
      (∀ v, f v ∈ S ↔ v ∈ S) ∧ ∀ v ∈ S, label (f v) = f (label v)) :
    S.card = (S.image label).card * (S.filter (fun v => label v = label x)).card := by
  rw [card_eq_sum_card_image label S]
  apply sum_const_nat
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨f, hfx, hS, hlabel⟩ := htrans y hy
  symm
  apply card_equiv f
  intro v
  simp only [mem_filter, hS]
  exact and_congr_right fun hv => by rw [← hfx, hlabel v hv, hlabel x hx, f.injective.eq_iff]

open SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

section Atom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U : Finset V}

omit [Fintype V] [DecidableEq V] in
/-- Restrict atom automorphisms preserving two label fibers to permutation pairs. -/
private theorem prime_fibers_of_arc_trans {p t : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (ht : 2 * t = 3 * p + 1)
    (S T : Finset V) (hS : S.card = t) (hT : T.card = t)
    (hleft : ∀ x ∈ S, (T.bipartiteAbove G.Adj x).card = p)
    (hright : ∀ y ∈ T, (S.bipartiteBelow G.Adj y).card = p)
    (harc : ∀ x ∈ S, ∀ y ∈ T, ∀ x' ∈ S, ∀ y' ∈ T, G.Adj x y → G.Adj x' y' →
      ∃ f : G ≃g G, f x = x' ∧ f y = y' ∧
        (∀ v, f v ∈ S ↔ v ∈ S) ∧ (∀ v, f v ∈ T ↔ v ∈ T)) : False := by
  classical
  let R (x : S) (y : T) := G.Adj x.val y.val
  let H : Subgroup (Perm S × Perm T) := {
    carrier := {g | ∀ x y, R (g.1 x) (g.2 y) ↔ R x y}
    one_mem' := fun _ _ => Iff.rfl
    mul_mem' := fun hg hh x y => (hg _ _).trans (hh x y)
    inv_mem' := by
      intro g hg x y
      change R (g.1.symm x) (g.2.symm y) ↔ R x y
      simpa only [Equiv.apply_symm_apply] using (hg (g.1.symm x) (g.2.symm y)).symm
  }
  have hleft' (x : S) : (univ.filter (R x)).card = p := by
    rw [← hleft x x.property, ← card_map (Function.Embedding.subtype (· ∈ T))]
    congr 1
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_bipartiteAbove]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  have hright' (y : T) : (univ.filter fun x => R x y).card = p := by
    rw [← hright y y.property, ← card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_bipartiteBelow]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hadj⟩
      exact ⟨⟨x, hx⟩, hadj, rfl⟩
  have htrans (x x' : S) (y y' : T) (hxy : R x y) (hxy' : R x' y') :
      ∃ g : H, g.val.1 x = x' ∧ g.val.2 y = y' := by
    obtain ⟨f, hfx, hfy, hfS, hfT⟩ :=
      harc x x.property y y.property x' x'.property y' y'.property hxy hxy'
    let σ := Perm.subtypePerm f.toEquiv hfS
    let τ := Perm.subtypePerm f.toEquiv hfT
    exact ⟨⟨(σ, τ), fun _ _ => f.map_adj_iff⟩, Subtype.ext hfx, Subtype.ext hfy⟩
  have hneighbor (x : S) : ∃ y : T, R x y := by
    obtain ⟨y, hy⟩ := card_pos.mp ((hleft' x).symm ▸ hp.pos)
    exact ⟨y, (mem_filter.mp hy).2⟩
  exact prime_two_fiber_obstruction hp hp5 ht (by simpa using hS) (by simpa using hT)
    R hleft' hright' H (fun g => g.property) (fun x x' => by
      obtain ⟨y, hy⟩ := hneighbor x
      obtain ⟨y', hy'⟩ := hneighbor x'
      obtain ⟨g, hg, _⟩ := htrans x x' y y' hy hy'
      exact ⟨g, hg⟩)
    (fun x y y' => htrans x x y y')

/-- A singly labeled atom of internal degree `3 * p` cannot have boundary size at most five. -/
private theorem prime_atom_small_boundary_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    {p t k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hk : 2 ≤ k) (hkt : 3 * p + 1 = k * t) (hsmall : (boundary G A).card ≤ 5)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ x ∈ A, ((univ \ U).bipartiteAbove G.Adj x).card = 1)
    (hdegree : ∀ x ∈ A, (A.bipartiteAbove G.Adj x).card = 3 * p) : False := by
  classical
  have hpOdd := hp.odd_of_ne_two (by omega)
  let B := boundary G A
  let label (x : V) := if hx : x ∈ A then (card_eq_one.mp (hr x hx)).choose else x
  have hlabel {x : V} (hx : x ∈ A) (z : V) : z = label x ↔ z ∉ U ∧ G.Adj x z := by
    have he : (univ \ U).bipartiteAbove G.Adj x = {label x} := by
      simpa only [label, dite_eq_left hx] using (card_eq_one.mp (hr x hx)).choose_spec
    simpa only [he, mem_singleton, mem_sdiff, mem_univ, true_and] using
      (mem_bipartiteAbove G.Adj (b := z) (t := univ \ U) (a := x))
  have hlabelB {x : V} (hx : x ∈ A) : label x ∈ B := by
    obtain ⟨hU, hadj⟩ := (hlabel hx _).mp rfl
    exact mem_boundary.mpr ⟨fun h => hU (hsub h), x, hx, hadj⟩
  have hlabelMap (f : G ≃g G) {x : V} (hx : x ∈ A) (hfx : f x ∈ A) :
      label (f x) = f (label x) := by
    obtain ⟨hU, hadj⟩ := (hlabel hx _).mp rfl
    exact ((hlabel hfx _).mpr
      ⟨fun h => hU ((hL.preserves f _).mp h), f.map_adj_iff.mpr hadj⟩).symm
  let F := fun z => A.filter (fun x => label x = z)
  let N := A.bipartiteAbove G.Adj
  let L := fun x => (N x).image label
  have hF (z : V) (hz : z ∈ B) : (F z).card = t := by
    rw [← ht z hz]
    congr 1
    ext x
    simp only [F, mem_filter, mem_bipartiteBelow]
    exact and_congr_right fun hx => by rw [eq_comm, hlabel hx, and_iff_right (hboundary z hz)]
  have hNmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (x y : V) :
      f y ∈ N (f x) ↔ y ∈ N x := by
    simp only [N, mem_bipartiteAbove, hf, f.map_adj_iff]
  have hFmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (z x : V) :
      f x ∈ F (f z) ↔ x ∈ F z := by
    simp only [F, mem_filter, hf]
    exact and_congr_right fun hx => by
      rw [hlabelMap f hx ((hf x).mpr hx), f.injective.eq_iff]
  have hArc {x y x' y' : V} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
      (hxy : G.Adj x y) (hxy' : G.Adj x' y') :
      ∃ f : G ≃g G, f x = x' ∧ f y = y' ∧ ∀ v, f v ∈ A ↔ v ∈ A := by
    obtain ⟨f, hfx, hfy⟩ := atom_internal_arc_trans_of_odd ((by decide : Odd (3 : ℕ)).mul hpOdd)
      hL hA hsub hdegree hx hy hx' hy' hxy hxy'
    exact ⟨f, hfx, hfy, atom_mem_iff_of_maps_vertex hA f hx (hfx.symm ▸ hx')⟩
  have htLe : 2 * t ≤ 3 * p + 1 := hkt ▸ Nat.mul_le_mul_right t hk
  have hLsubset (x : V) (hx : x ∈ A) : L x ⊆ B.erase (label x) := by
    have hlarge : (F (label x)).card < (N x).card := by
      rw [hF _ (hlabelB hx), hdegree x hx]
      omega
    obtain ⟨y, hy, hyF⟩ := not_subset.mp (fun h => (not_le_of_gt hlarge) (card_le_card h))
    obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
    have hne : label y ≠ label x := fun he => hyF (mem_filter.mpr ⟨hyA, he⟩)
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    obtain ⟨hzA, hxz⟩ := (mem_bipartiteAbove G.Adj).mp hz
    obtain ⟨f, hfx, hfz, hf⟩ := hArc hx hyA hx hzA hxy hxz
    have hfx' := hlabelMap f hx ((hf x).mpr hx)
    have hfz' := hlabelMap f hyA ((hf y).mpr hyA)
    rw [hfx] at hfx'
    rw [hfz] at hfz'
    exact mem_erase.mpr ⟨fun he => hne (f.injective (hfz'.symm.trans (he.trans hfx'))),
      hlabelB hzA⟩
  have hParts (x : V) (hx : x ∈ A) (z : V) (hz : z ∈ L x) :
      (L x).card = 3 ∧ ((N x).filter fun v => label v = z).card = p := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hsum := card_eq_card_image_mul_of_trans (N x) label hy (by
      intro y' hy'
      obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hy
      obtain ⟨hy'A, hxy'⟩ := (mem_bipartiteAbove G.Adj).mp hy'
      obtain ⟨f, hfx, hfy, hf⟩ := hArc hx hyA hx hy'A hxy hxy'
      refine ⟨f.toEquiv, hfy, fun v => ?_, fun v hv => ?_⟩
      · change f v ∈ N x ↔ v ∈ N x
        simpa only [hfx] using hNmap f hf x v
      · have hvA := ((mem_bipartiteAbove G.Adj).mp hv).1
        exact hlabelMap f hvA ((hf v).mpr hvA))
    change (N x).card = (L x).card * _ at hsum
    rw [hdegree x hx] at hsum
    have hpos := card_pos.mpr ⟨label y, mem_image_of_mem label hy⟩
    change 0 < (L x).card at hpos
    have hle := card_le_card (hLsubset x hx)
    rw [card_erase_of_mem (hlabelB hx)] at hle
    have hbound : ((N x).filter fun v => label v = label y).card ≤ t := by
      rw [← hF _ (hlabelB ((mem_bipartiteAbove G.Adj).mp hy).1)]
      exact card_le_card fun v hv => mem_filter.mpr
        ⟨((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
    generalize (L x).card = m at hpos hle hsum ⊢
    have hm : m ≤ 4 := by
      change B.card ≤ 5 at hsmall
      omega
    obtain ⟨q, hq⟩ := hpOdd
    interval_cases m <;> omega
  have hLcard (x : V) (hx : x ∈ A) : (L x).card = 3 := by
    obtain ⟨y, hy⟩ := card_pos.mp ((hdegree x hx).symm ▸ (show 0 < 3 * p by omega))
    exact (hParts x hx (label y) (mem_image_of_mem label hy)).1
  obtain ⟨x, hx⟩ := hA.1.1
  have htLow : p ≤ t := by
    obtain ⟨z, hz⟩ := card_pos.mp ((hLcard x hx).symm ▸ (by decide : 0 < 3))
    have hle : ((N x).filter fun v => label v = z).card ≤ (F z).card :=
      card_le_card fun v hv => mem_filter.mpr
        ⟨((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
    rwa [(hParts x hx z hz).2, hF z (mem_erase.mp (hLsubset x hx hz)).2] at hle
  have hkTwo : k = 2 := by
    by_contra hne
    have hkle := Nat.mul_le_mul_left k htLow
    have hkFour : k < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_right t h
      omega
    have hkThree : k = 3 := by omega
    rw [hkThree] at hkt
    omega
  have htEq : 2 * t = 3 * p + 1 := by rw [hkTwo] at hkt; exact hkt.symm
  have hFive : B.card = 5 → False := by
    intro hBcard
    have hLmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (v c : V) :
        f c ∈ L (f v) ↔ c ∈ L v := by
      simp only [L, mem_image]
      constructor
      · rintro ⟨w, hw, he⟩
        obtain ⟨z, rfl⟩ := f.surjective w
        have hz := (hNmap f hf v z).mp hw
        have hzA := ((mem_bipartiteAbove G.Adj).mp hz).1
        exact ⟨z, hz, f.injective ((hlabelMap f hzA ((hf z).mpr hzA)).symm.trans he)⟩
      · rintro ⟨w, hw, rfl⟩
        have hwA := ((mem_bipartiteAbove G.Adj).mp hw).1
        exact ⟨f w, (hNmap f hf v w).mpr hw, hlabelMap f hwA ((hf w).mpr hwA)⟩
    have hSurj (b : V) (hb : b ∈ B) : (F b).Nonempty :=
      card_pos.mp ((hF b hb).symm ▸ (show 0 < t by omega))
    have hBmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {b : V} (hb : b ∈ B) :
        f b ∈ B := by
      obtain ⟨v, hv⟩ := hSurj b hb
      have ⟨hvA, hvb⟩ := mem_filter.mp hv
      rw [← hvb, ← hlabelMap f hvA ((hf v).mpr hvA)]
      exact hlabelB ((hf v).mpr hvA)
    let M := fun v => B.erase (label v) \ L v
    have hMcard (v : V) (hv : v ∈ A) : (M v).card = 1 := by
      change ((B.erase (label v)) \ L v).card = 1
      rw [card_sdiff_of_subset (hLsubset v hv), hLcard v hv,
        card_erase_of_mem (hlabelB hv), hBcard]
    let missing (v : V) := if hv : v ∈ A then (card_eq_one.mp (hMcard v hv)).choose else v
    have hM (v : V) (hv : v ∈ A) : M v = {missing v} := by
      simpa only [missing, dite_eq_left hv] using (card_eq_one.mp (hMcard v hv)).choose_spec
    have hmissing (v : V) (hv : v ∈ A) :
        missing v ∈ B.erase (label v) ∧ missing v ∉ L v := by
      exact mem_sdiff.mp (show missing v ∈ M v by rw [hM v hv]; exact mem_singleton_self _)
    have hMissingMap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {v : V} (hv : v ∈ A) :
        missing (f v) = f (missing v) := by
      obtain ⟨hvB, hvL⟩ := hmissing v hv
      obtain ⟨hne, hb⟩ := mem_erase.mp hvB
      have hfv := (hf v).mpr hv
      have hmem : f (missing v) ∈ M (f v) := mem_sdiff.mpr ⟨
        mem_erase.mpr ⟨by rw [hlabelMap f hv hfv]; exact fun he => hne (f.injective he),
          hBmap f hf hb⟩,
        fun h => hvL ((hLmap f hf v _).mp h)⟩
      rw [hM (f v) hfv] at hmem
      exact (mem_singleton.mp hmem).symm
    -- Each omission realized in a label fiber contains an entire p-neighbor set.
    have hClass (b : V) (y : V) (hy : y ∈ F b) :
        p ≤ ((F b).filter fun w => missing w = missing y).card := by
      obtain ⟨hyA, hyb⟩ := mem_filter.mp hy
      obtain ⟨v, hv⟩ := card_pos.mp ((hdegree y hyA).symm ▸ (show 0 < 3 * p by omega))
      obtain ⟨hvA, hyv⟩ := (mem_bipartiteAbove G.Adj).mp hv
      have hyN : y ∈ N v := (mem_bipartiteAbove G.Adj).mpr ⟨hyA, hyv.symm⟩
      have hbL : b ∈ L v := mem_image.mpr ⟨y, hyN, hyb⟩
      let S := (N v).filter (fun w => label w = b)
      have hS : S.card = p := (hParts v hvA b hbL).2
      have hyS : y ∈ S := mem_filter.mpr ⟨hyN, hyb⟩
      have hsum := card_eq_card_image_mul_of_trans S missing hyS (by
        intro w hw
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hw
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hwN
        obtain ⟨f, hfv, hfy, hf⟩ := hArc hvA hyA hvA hwA hyv.symm hvw
        have hfb := hlabelMap f hyA ((hf y).mpr hyA)
        rw [hfy, hyb, hwb] at hfb
        refine ⟨f.toEquiv, hfy, ?_, fun z hz => hMissingMap f hf
          ((mem_bipartiteAbove G.Adj).mp (mem_filter.mp hz).1).1⟩
        intro z
        change f z ∈ S ↔ z ∈ S
        have hn := hNmap f hf v z
        rw [hfv] at hn
        simp only [S, mem_filter, hn]
        exact and_congr_right fun hz => by
          have hzA := ((mem_bipartiteAbove G.Adj).mp hz).1
          rw [hlabelMap f hzA ((hf z).mpr hzA)]
          exact (show f (label z) = b ↔ f (label z) = f b by rw [← hfb]).trans
            f.injective.eq_iff)
      have hne := mem_erase.mp (hLsubset v hvA hbL)
      have hImgSub : S.image missing ⊆ (B.erase b).erase (label v) := by
        intro c hc
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hw
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hwN
        obtain ⟨hwMissing, hwL⟩ := hmissing w hwA
        refine mem_erase.mpr ⟨fun he => hwL (mem_image.mpr
          ⟨v, (mem_bipartiteAbove G.Adj).mpr ⟨hvA, hvw.symm⟩, he.symm⟩), ?_⟩
        rwa [hwb] at hwMissing
      have hImgLe := card_le_card hImgSub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.1.symm, hlabelB hvA⟩),
        card_erase_of_mem hne.2, hBcard] at hImgLe
      have hdiv : (S.image missing).card ∣ p := ⟨_, hS.symm.trans hsum⟩
      have hImgOne : (S.image missing).card = 1 :=
        ((Nat.dvd_prime hp).mp hdiv).resolve_right (by omega)
      rw [hS, hImgOne, one_mul] at hsum
      rw [hsum]
      exact card_le_card fun w hw => by
        obtain ⟨hwS, hwMissing⟩ := mem_filter.mp hw
        obtain ⟨hwN, hwb⟩ := mem_filter.mp hwS
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨((mem_bipartiteAbove G.Adj).mp hwN).1, hwb⟩,
          hwMissing⟩
    have hConstant (b : V) (hb : b ∈ B) (v w : V) (hv : v ∈ F b) (hw : w ∈ F b) :
        L v = L w := by
      have hEqual : missing v = missing w := by
        by_contra hne
        let C := (F b).filter (fun z => missing z = missing v)
        let D := (F b).filter (fun z => missing z = missing w)
        have hdisj : Disjoint C D := disjoint_left.mpr fun _ hz hz' =>
          hne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
        have hle := card_le_card (union_subset
          (filter_subset (fun z => missing z = missing v) (F b))
          (filter_subset (fun z => missing z = missing w) (F b)))
        rw [card_union_of_disjoint hdisj, hF b hb] at hle
        have hvCard := hClass b v hv
        have hwCard := hClass b w hw
        change p ≤ C.card at hvCard
        change p ≤ D.card at hwCard
        omega
      obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
      obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
      have hrecover (z : V) (hz : z ∈ A) :
          L z = B.erase (label z) \ {missing z} := by
        rw [← hM z hz]
        change L z = B.erase (label z) \ (B.erase (label z) \ L z)
        rw [Finset.sdiff_sdiff_eq_self (hLsubset z hz)]
      rw [hrecover v hvA, hrecover w hwA, hvb, hwb, hEqual]
    -- The label quotient is now a simple graph of degree three.
    let Q : SimpleGraph B := {
      Adj b c := ∃ v ∈ F b.val, ∃ w ∈ F c.val, G.Adj v w
      symm := ⟨by
        rintro b c ⟨v, hv, w, hw, hadj⟩
        exact ⟨w, hw, v, hv, hadj.symm⟩⟩
      loopless := ⟨by
        rintro b ⟨v, hv, w, hw, hadj⟩
        obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
        obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
        have hcL : label w ∈ L v :=
          mem_image_of_mem label ((mem_bipartiteAbove G.Adj).mpr ⟨hwA, hadj⟩)
        exact (mem_erase.mp (hLsubset v hvA hcL)).1 (hwb.trans hvb.symm)⟩
    }
    have hQ (b c : B) (v : V) (hv : v ∈ F b.val) : Q.Adj b c ↔ c.val ∈ L v := by
      constructor
      · rintro ⟨z, hz, w, hw, hzw⟩
        obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
        rw [← hConstant b.val b.property z v hz hv]
        exact mem_image.mpr ⟨w, (mem_bipartiteAbove G.Adj).mpr ⟨hwA, hzw⟩, hwc⟩
      · rintro hc
        obtain ⟨w, hw, hwc⟩ := mem_image.mp hc
        obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
        exact ⟨v, hv, w, mem_filter.mpr ⟨hwA, hwc⟩, hvw⟩
    have hQdegree (b : B) : Q.degree b = 3 := by
      obtain ⟨v, hv⟩ := hSurj b.val b.property
      have hvA := (mem_filter.mp hv).1
      rw [← hLcard v hvA, ← card_neighborFinset_eq_degree,
        ← card_map (Function.Embedding.subtype (· ∈ B))]
      congr 1
      ext c
      simp only [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact (hQ b d v hv).mp hd
      · intro hc
        have hcB := (mem_erase.mp (hLsubset v hvA hc)).2
        exact ⟨⟨c, hcB⟩, (hQ b ⟨c, hcB⟩ v hv).mpr hc, rfl⟩
    have hsum := Q.sum_degrees_eq_twice_card_edges
    rw [sum_const_nat (fun b _ => hQdegree b), card_univ, Fintype.card_coe, hBcard] at hsum
    omega
  have hBcard : B.card = 4 := by
    have := card_le_card (hLsubset x hx)
    rw [hLcard x hx, card_erase_of_mem (hlabelB hx)] at this
    change B.card ≤ 5 at hsmall
    by_contra hne
    exact hFive (by omega)
  have hcomplete (v : V) (hv : v ∈ A) : L v = B.erase (label v) :=
    eq_of_subset_of_card_le (hLsubset v hv) (by
      rw [hLcard v hv, card_erase_of_mem (hlabelB hv), hBcard])
  have hdeg (b c : V) (hc : c ∈ B) (hcb : c ≠ b) (v : V) (hv : v ∈ F b) :
      ((F c).bipartiteAbove G.Adj v).card = p := by
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    have hcL : c ∈ L v := hcomplete v hvA ▸ mem_erase.mpr ⟨hvb ▸ hcb, hc⟩
    have he : (F c).bipartiteAbove G.Adj v = (N v).filter (fun z => label z = c) := by
      ext z
      simp only [F, N, mem_bipartiteAbove, mem_filter]
      exact ⟨fun ⟨⟨ha, hl⟩, hz⟩ => ⟨⟨ha, hz⟩, hl⟩, fun ⟨⟨ha, hz⟩, hl⟩ => ⟨⟨ha, hl⟩, hz⟩⟩
    rw [he, (hParts v hvA c hcL).2]
  obtain ⟨c, hc⟩ := card_pos.mp ((hLcard x hx).symm ▸ (by decide : 0 < 3))
  let b := label x
  have hbB := hlabelB hx
  obtain ⟨hcb, hcB⟩ := mem_erase.mp (hLsubset x hx hc)
  apply prime_fibers_of_arc_trans (G := G) hp hp5 htEq (F b) (F c)
    (hF b hbB) (hF c hcB) (hdeg b c hcB hcb)
  · intro y hy
    rw [show (F b).bipartiteBelow G.Adj y = (F b).bipartiteAbove G.Adj y by
      ext v
      simp only [mem_bipartiteBelow, mem_bipartiteAbove, adj_comm]]
    exact hdeg c b hbB hcb.symm y hy
  · intro v hv w hw v' hv' w' hw' hadj hadj'
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
    obtain ⟨hv'A, hv'b⟩ := mem_filter.mp hv'
    obtain ⟨hw'A, hw'c⟩ := mem_filter.mp hw'
    obtain ⟨f, hfv, hfw, hf⟩ := hArc hvA hwA hv'A hw'A hadj hadj'
    have hfb := hlabelMap f hvA ((hf v).mpr hvA)
    have hfc := hlabelMap f hwA ((hf w).mpr hwA)
    rw [hfv, hv'b, hvb] at hfb
    rw [hfw, hw'c, hwc] at hfc
    exact ⟨f, hfv, hfw, fun z => by simpa only [← hfb] using hFmap f hf b z,
      fun z => by simpa only [← hfc] using hFmap f hf c z⟩

/-- A cut of size at most five at degree `3 * p + 1` forces an atom with two
crossing neighbors per vertex and `(3 * p + 1) / 2` neighbors at each boundary vertex. -/
private theorem prime_small_cut_has_pair_labeled_atom {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hL : ShapeL G U) (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3 * p + 1)
    (hκ : vertexConnectivity G ≤ 5) :
    ∃ A : Finset V, IsAtom G A ∧ A ⊆ U ∧ (∀ z ∈ boundary G A, z ∉ U) ∧
      (∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 2) ∧
      (∀ v ∈ A, (A.bipartiteAbove G.Adj v).card = 3 * p - 1) ∧
      ∃ t : ℕ, 2 * t = 3 * p + 1 ∧ A.card * 2 = (boundary G A).card * t ∧
        ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t := by
  have hlt : vertexConnectivity G < 3 * p + 1 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨x, hx⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) hx
  rw [hreg, hA.1.2.2] at hsize
  obtain ⟨r, t, k, hr, hk, hkt, hcount, hsub, hb, ht, hcross⟩ :=
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  have hsmall : (boundary G A).card ≤ 5 := hA.1.2.2.trans_le hκ
  have htLe : 2 * t ≤ 3 * p + 1 := hkt ▸ Nat.mul_le_mul_right t hk
  have htotal : A.card * r ≤ 5 * t :=
    hcount ▸ Nat.mul_le_mul_right t hκ
  have hsize' : 3 * p + 1 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hb hx)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem hx, hcross x hx] at h
  have hrTwo : r ≤ 2 := by
    by_contra! h
    have hrThree : r = 3 := by
      by_contra hne
      have hmul := Nat.mul_le_mul_left A.card (show 4 ≤ r by omega)
      rw [Nat.mul_comm A.card 4] at hmul
      omega
    rw [hrThree, Nat.mul_comm A.card 3] at htotal
    omega
  have hrEq : r = 2 := by
    by_contra hne
    have hrOne : r = 1 := by omega
    have hs : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1 :=
      fun v hv => (hcross v hv).trans hrOne
    have hint := atom_internal_degree_of_crossing hreg hsub hb hs
    exact prime_atom_small_boundary_obstruction hL hA hsub hb hp hp5 hk hkt hsmall ht hs (by
      intro v hv
      rw [hint v hv]
      omega)
  have hkTwo : k = 2 := by
    by_contra hne
    have hmul := Nat.mul_le_mul_right t (show 3 ≤ k by omega)
    rw [hrEq, Nat.mul_comm A.card 2] at htotal
    omega
  have hcrossTwo (v : V) (hv : v ∈ A) :
      ((univ \ U).bipartiteAbove G.Adj v).card = 2 := (hcross v hv).trans hrEq
  have hinner (v : V) (hv : v ∈ A) : (A.bipartiteAbove G.Adj v).card = 3 * p - 1 := by
    rw [atom_internal_degree_of_crossing hreg hsub hb hcrossTwo v hv]
    omega
  refine ⟨A, hA, hsub, hb, hcrossTwo, hinner, t, ?_, ?_, ht⟩
  · rwa [hkTwo, eq_comm] at hkt
  · rwa [← hrEq, hA.1.2.2]

end Atom

#print axioms prime_atom_small_boundary_obstruction
#print axioms prime_small_cut_has_pair_labeled_atom

end D5.S3.Combinatorics.Graph.VertexConnectivity
