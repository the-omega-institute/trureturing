/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimeFiberProbe
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimeFiberProbe
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Type]
   utility: none
   digest: Prime degree obstructs the locally transitive relation between two equal fibers. -/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The prime two-fiber obstruction

In a regular bipartite relation, left transitivity makes the cardinality of an
identical-neighborhood class divide both the left part size and the right degree.
For the prime degree and equal fiber sizes considered here, this rules out twins.
A prime-order element of a left stabilizer then forces two fixed left vertices
to share the same right neighborhood.
-/

set_option autoImplicit false
-- The obstruction is a private helper for the Shape (L) reduction.
set_option linter.privateModule false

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

end D5.S3.Combinatorics.Graph.VertexConnectivity
