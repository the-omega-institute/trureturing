/- GID: D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity
   mirror-E: none(waiver:symbolic-incidence-proof)
   anchors: []
   utility: none
   digest: Minimum cuts and girth of Frasser's expanded incidence flag graph. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity
import D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Connectivity of expanded flag graphs

Carlos E. Frasser, *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via
Clique-Expansion of Flag Graphs*, arXiv:2612.17499v1, Definition 3.1 and §6.5, Problem 4.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity

open SimpleGraph FrasserFlagAutomorphisms
open D5.S3.Combinatorics.Graph.MutualVisibility

variable {P B : Type*} {I : P → B → Prop} {K k : ℕ}

private abbrev Pencil (I : P → B → Prop) (p : P) := {b // I p b}
private abbrev Block (I : P → B → Prop) (b : B) := {p // I p b}

noncomputable local instance [Finite P] [Finite B] : Fintype (Flag I) := by
  unfold FrasserFlagAutomorphisms.Flag
  exact Fintype.ofFinite _

private abbrev clone (p : P) (i : Fin K) : Vertex I K := .inl (p, i)
private abbrev flag {p : P} {b : B} (h : I p b) : Vertex I K := .inr ⟨(p, b), h⟩

private theorem clone_adj_flag {p : P} {b : B} (h : I p b) (i : Fin K) :
    (graph I K).Adj (clone p i) (flag h) := rfl

private theorem flag_adj_flag {p q : P} {b : B} (hp : I p b) (hq : I q b) (h : p ≠ q) :
    (graph I K).Adj (flag hp) (flag hq) :=
  ⟨rfl, fun e => h (congrArg (fun f : Flag I => f.val.1) e)⟩

/-- Three distinct points in one block give girth three, for any expansion size. -/
theorem girth_eq_three_of_block (b : B) (p q r : P) (hp : I p b) (hq : I q b) (hr : I r b)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : (graph I K).girth = 3 := by
  let w : (graph I K).Walk (flag hp) (flag hp) :=
    .cons (flag_adj_flag hp hq hpq)
      (.cons (flag_adj_flag hq hr hqr) (.cons (flag_adj_flag hr hp hpr.symm) .nil))
  have hc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    have h₁ : (flag hq : Vertex I K) ≠ flag hr :=
      (flag_adj_flag hq hr hqr : (graph I K).Adj _ _).ne
    have h₂ : (flag hq : Vertex I K) ≠ flag hp :=
      (flag_adj_flag hq hp hpq.symm : (graph I K).Adj _ _).ne
    have h₃ : (flag hr : Vertex I K) ≠ flag hp :=
      (flag_adj_flag hr hp hpr.symm : (graph I K).Adj _ _).ne
    simp [w, Walk.isPath_def, h₁, h₂, h₃]
  exact le_antisymm hc.girth_le_length (three_le_girth fun ha => ha w hc)

/-- Distinct points have exactly one common block. -/
def UniqueJoiningBlock (I : P → B → Prop) : Prop :=
  ∀ ⦃p q⦄, p ≠ q → ∃! b, I p b ∧ I q b

private theorem join_unique (h : UniqueJoiningBlock I) {p q : P} (hpq : p ≠ q)
    {b c : B} (hb : I p b ∧ I q b) (hc : I p c ∧ I q c) : b = c := by
  obtain ⟨d, _, hd⟩ := h hpq
  exact (hd b hb).trans (hd c hc).symm

private theorem avoid_finset {X A : Type*} [DecidableEq X] [Finite A] (C : Finset X)
    (h : C.card < Nat.card A) {inside : A → X → Prop}
    (disjoint : ∀ {a b x}, inside a x → inside b x → a = b) :
    ∃ a, ∀ x, inside a x → x ∉ C := by
  classical
  by_contra! hbad
  choose f hf hmem using hbad
  have bound := Nat.card_le_card_of_injective (fun a => (⟨f a, hmem a⟩ : C)) (by
    intro a b e
    apply disjoint (hf a)
    have e' : f a = f b := congrArg Subtype.val e
    exact e'.symm ▸ hf b)
  have hc : Nat.card ↥C = C.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hc] at bound
  omega

private theorem exists_routes [Finite B] (hjoin : UniqueJoiningBlock I)
    (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    {p q : P} (hpq : p ≠ q) (hcard : Nat.card (Pencil I p) = Nat.card (Pencil I q))
    (i j : Fin K) :
    ∃ inside : Pencil I p → Vertex I K → Prop,
      (∀ {a b x}, inside a x → inside b x → a = b) ∧
      (∀ (C : Finset (Vertex I K)) (a : Pencil I p), (∀ x, inside a x → x ∉ C) →
        clone p i ∉ C → clone q j ∉ C → CutReach (graph I K) C (clone p i) (clone q j)) := by
  classical
  obtain ⟨d, hd, _⟩ := hjoin hpq
  let dp : Pencil I p := ⟨d, hd.1⟩
  let dq : Pencil I q := ⟨d, hd.2⟩
  let e₀ : Pencil I p ≃ Pencil I q :=
    (Finite.equivFinOfCardEq hcard).trans (Finite.equivFinOfCardEq rfl).symm
  let e := e₀.trans (Equiv.swap (e₀ dp) dq)
  have he : e dp = dq := by simp [e]
  have common {a b : Pencil I p} (hab : a.val = (e b).val) : a = b := by
    have ha : a.val = d :=
      join_unique hjoin hpq ⟨a.property, hab ▸ (e b).property⟩ hd
    have ead : a = dp := Subtype.ext ha
    have ebd : e b = dq := Subtype.ext (hab.symm.trans ha)
    exact ead.trans (e.injective (ebd.trans he.symm)).symm
  have meets (a : Pencil I p) : ∃ r, I r a.val ∧ I r (e a).val := by
    by_cases ha : a.val = (e a).val
    · exact ⟨p, a.property, ha ▸ a.property⟩
    · exact hmeet ha
  choose r hr₁ hr₂ using meets
  have hrp {a : Pencil I p} (ha : a.val ≠ (e a).val) : r a ≠ p := by
    intro ep
    apply ha
    have hpr : I p (e a).val := by simpa only [ep] using hr₂ a
    have ead : e a = dq := Subtype.ext (join_unique hjoin hpq ⟨hpr, (e a).property⟩ hd)
    have had : a = dp := e.injective (ead.trans he.symm)
    rw [had, he]
  let inside (a : Pencil I p) (x : Vertex I K) : Prop :=
    match x with
    | .inl z => a.val ≠ (e a).val ∧ z.1 = r a
    | .inr f => f.val.2 = a.val ∨ f.val.2 = (e a).val
  refine ⟨inside, ?_, ?_⟩
  · intro a b x ha hb
    cases x with
    | inl z =>
      change a.val ≠ (e a).val ∧ z.1 = r a at ha
      change b.val ≠ (e b).val ∧ z.1 = r b at hb
      exact Subtype.ext (join_unique hjoin (hrp ha.1).symm
        ⟨a.property, hr₁ a⟩ ⟨b.property, (ha.2.symm.trans hb.2) ▸ hr₁ b⟩)
    | inr f =>
      change f.val.2 = a.val ∨ f.val.2 = (e a).val at ha
      change f.val.2 = b.val ∨ f.val.2 = (e b).val at hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Subtype.ext (ha.symm.trans hb)
      · exact common (ha.symm.trans hb)
      · exact (common (hb.symm.trans ha)).symm
      · exact e.injective (Subtype.ext (ha.symm.trans hb))
  · intro C a hfree hp hq
    have start : CutReach (graph I K) C (clone p i) (clone p i) :=
      ⟨hp, hp, Reachable.refl _⟩
    have first := cutReach_step start (clone_adj_flag a.property i)
      (hfree _ (Or.inl rfl))
    by_cases ha : a.val = (e a).val
    · have hqa : I q a.val := ha ▸ (e a).property
      exact cutReach_step
        (cutReach_step first (flag_adj_flag a.property hqa hpq) (hfree _ (Or.inl rfl)))
        (clone_adj_flag hqa j).symm hq
    · have hrq : r a ≠ q := by
        intro eq
        have had : a = dp := Subtype.ext (join_unique hjoin hpq
          ⟨a.property, eq ▸ hr₁ a⟩ hd)
        exact ha (by rw [had, he])
      have toMiddle := cutReach_step first (flag_adj_flag a.property (hr₁ a) (hrp ha).symm)
        (hfree _ (Or.inl rfl))
      have atMiddle := cutReach_step toMiddle (clone_adj_flag (hr₁ a) i).symm
        (hfree _ ⟨ha, rfl⟩)
      have fromMiddle := cutReach_step atMiddle (clone_adj_flag (hr₂ a) i)
        (hfree _ (Or.inr rfl))
      exact cutReach_step (cutReach_step fromMiddle
        (flag_adj_flag (hr₂ a) (e a).property hrq) (hfree _ (Or.inr rfl)))
        (clone_adj_flag (e a).property j).symm hq

private theorem preconnected_after_delete [Finite P] [Finite B]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, k ≤ Nat.card (Block I b))
    (i : Fin K) (C : Finset (Vertex I K)) (hC : C.card < k) :
    ((graph I K).induce {x | x ∉ C}).Preconnected := by
  classical
  let H := (graph I K).induce {x | x ∉ C}
  have adj {x y : {x : Vertex I K // x ∉ C}} (h : (graph I K).Adj x.val y.val) :
      H.Reachable x y := (show H.Adj x y from h).reachable
  have clones (p q : P) (s t : Fin K) (hs : clone p s ∉ C) (ht : clone q t ∉ C) :
      H.Reachable ⟨clone p s, hs⟩ ⟨clone q t, ht⟩ := by
    by_cases hpq : p = q
    · subst q
      by_cases hst : s = t
      · subst t
        exact Reachable.refl _
      · exact adj ⟨rfl, fun e => hst (congrArg Prod.snd e)⟩
    · obtain ⟨inside, disjoint, route⟩ :=
        exists_routes hjoin hmeet hpq ((hpencil p).trans (hpencil q).symm) s t
      obtain ⟨a, ha⟩ := avoid_finset C (by rwa [hpencil p]) (inside := inside)
        (fun h₁ h₂ => disjoint h₁ h₂)
      exact (route C a ha hs ht).2.2
  have toClone (x : {x : Vertex I K // x ∉ C}) :
      ∃ (p : P) (t : Fin K) (ht : clone p t ∉ C), H.Reachable x ⟨clone p t, ht⟩ := by
    obtain ⟨(⟨p,t⟩ | f), hx⟩ := x
    · exact ⟨p,t,hx,Reachable.refl _⟩
    · let b := f.val.2
      let inside (q : Block I b) (z : Vertex I K) : Prop :=
        z = flag q.property ∨ z = clone q.val i
      have disjoint {a c : Block I b} {z} (h₁ : inside a z) (h₂ : inside c z) : a = c := by
        have he := h₁
        rcases he with he | he <;> rw [he] at h₂ <;>
          rcases h₂ with h₂ | h₂
        · exact Subtype.ext (congrArg (fun t : Flag I => t.val.1) (Sum.inr.inj h₂))
        · cases h₂
        · cases h₂
        · exact Subtype.ext (congrArg Prod.fst (Sum.inl.inj h₂))
      obtain ⟨q, hq⟩ := avoid_finset C (hC.trans_le (hblock b)) (inside := inside)
        (fun h₁ h₂ => disjoint h₁ h₂)
      have hf := hq _ (Or.inl rfl)
      have hy := hq _ (Or.inr rfl)
      refine ⟨q.val, i, hy, ?_⟩
      have step : H.Reachable ⟨.inr f, hx⟩ ⟨flag q.property, hf⟩ := by
        by_cases e : f = ⟨(q.val, b), q.property⟩
        · have he : (⟨.inr f, hx⟩ : {x : Vertex I K // x ∉ C}) = ⟨flag q.property, hf⟩ :=
            Subtype.ext (congrArg Sum.inr e)
          rw [he]
        · exact adj ⟨rfl, e⟩
      exact step.trans (adj (clone_adj_flag q.property i).symm)
  intro x y
  obtain ⟨p, s, hs, hx⟩ := toClone x
  obtain ⟨q, t, ht, hy⟩ := toClone y
  exact hx.trans ((clones p q s t hs ht).trans hy.symm)

open scoped Classical in
/-- An expansion of a finite incidence structure with uniform point degree, large blocks,
and the joining and intersection properties has vertex connectivity equal to the point degree. -/
theorem vertexConnectivity_eq [Fintype P] [Fintype B] [Nontrivial P]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, k ≤ Nat.card (Block I b))
    (hK : 0 < K) : vertexConnectivity (graph I K) = k := by
  classical
  let i : Fin K := ⟨0, hK⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let e : Pencil I p ↪ Vertex I K :=
    ⟨fun b => flag b.property, fun a b h =>
      Subtype.ext (congrArg (fun f : Flag I => f.val.2) (Sum.inr.inj h))⟩
  let cut := Finset.univ.map e
  have hsize : cut.card = k := by simp [cut, ← Nat.card_eq_fintype_card, hpencil]
  have hpc : clone p i ∉ cut := by simp [cut, e, clone, flag]
  have hqc : clone q i ∉ cut := by simp [cut, e, clone, flag]
  have hcard : k + 2 ≤ Fintype.card (Vertex I K) := by
    let s := insert (clone p i) (insert (clone q i) cut)
    have hnc : clone p i ∉ insert (clone q i) cut := by
      have hne : (clone p i : Vertex I K) ≠ clone q i :=
        fun e => hpq (congrArg Prod.fst (Sum.inl.inj e))
      simp [hne, hpc]
    have hs : s.card ≤ Fintype.card (Vertex I K) := Finset.card_le_univ s
    rw [Finset.card_insert_of_notMem hnc, Finset.card_insert_of_notMem hqc, hsize] at hs
    exact hs
  have sep : Separates (graph I K) cut := by
    right
    intro h
    let H := (graph I K).induce {x | x ∉ cut}
    let onPoint (x : {x : Vertex I K // x ∉ cut}) : Prop :=
      ∃ t : Fin K, x.val = clone p t
    have closed {x y : {x : Vertex I K // x ∉ cut}} (hxy : H.Adj x y) :
        onPoint x → onPoint y := by
      rcases x with ⟨x, hx⟩
      rintro ⟨t, rfl⟩
      rcases y with ⟨(⟨r,s⟩ | f), hy⟩
      · have he : p = r := hxy.1
        exact ⟨s, by rw [he]⟩
      · change p = f.val.1 at hxy
        exact (hy (Finset.mem_map.mpr ⟨⟨f.val.2, hxy.symm ▸ f.property⟩, Finset.mem_univ _,
          congrArg Sum.inr (Subtype.ext (Prod.ext hxy rfl))⟩)).elim
    have inv {x y : {x : Vertex I K // x ∉ cut}} (w : H.Walk x y) :
        onPoint x → onPoint y := by
      induction w with
      | nil => exact id
      | cons hxy _ ih => exact ih ∘ closed hxy
    obtain ⟨w⟩ := h (⟨clone p i, hpc⟩ : {x : Vertex I K // x ∉ cut}) ⟨clone q i, hqc⟩
    obtain ⟨t, ht⟩ := inv w ⟨i, rfl⟩
    exact hpq (congrArg Prod.fst (Sum.inl.inj ht)).symm
  apply le_antisymm
  · exact Nat.sInf_le ⟨cut, hsize, sep⟩
  · have hn : ({n | ∃ C : Finset (Vertex I K), C.card = n ∧ Separates (graph I K) C} :
        Set ℕ).Nonempty := ⟨k, cut, hsize, sep⟩
    obtain ⟨C, hCcard, hC⟩ := Nat.sInf_mem hn
    change C.card = vertexConnectivity (graph I K) at hCcard
    rw [← hCcard]
    by_contra! hlt
    rcases hC with hone | hn
    · have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      simp only [Finset.card_univ] at htotal
      omega
    · exact hn (preconnected_after_delete hjoin hmeet hpencil hblock i C hlt)

end D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
