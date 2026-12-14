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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Connectivity of expanded flag graphs

Carlos E. Frasser, *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via
Clique-Expansion of Flag Graphs*, arXiv:2612.17499v1, Definition 3.1 and §6.5, Problem 4.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity

open SimpleGraph FrasserFlagAutomorphisms
open scoped Sym2
open D5.S3.Combinatorics.Graph.MutualVisibility

variable {P B : Type*} {I : P → B → Prop} {K k : ℕ}

private abbrev Pencil (I : P → B → Prop) (p : P) := {b // I p b}
private abbrev Block (I : P → B → Prop) (b : B) := {p // I p b}

/-- A finite incidence structure has finitely many flags. -/
noncomputable instance flagFintype [Finite P] [Finite B] : Fintype (Flag I) := by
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

private theorem avoid_finset {X A : Type*} [Finite A] (C : Finset X)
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
        clone p i ∉ C → clone q j ∉ C → CutReach (graph I K) C (clone p i) (clone q j)) ∧
      (∀ (sp : P → Prop) (sb : B → Prop), ¬ (sp p ↔ sp q) → ∀ a,
        ∃ f : Flag I, inside a (.inr f) ∧ ¬ (sp f.val.1 ↔ sb f.val.2)) := by
  classical
  obtain ⟨d, hd, _⟩ := hjoin hpq
  let dp : Pencil I p := ⟨d, hd.1⟩
  let dq : Pencil I q := ⟨d, hd.2⟩
  let e₀ : Pencil I p ≃ Pencil I q :=
    (Finite.equivFinOfCardEq hcard).trans (Finite.equivFinOfCardEq rfl).symm
  -- Match the common block to itself before routing the other pairs.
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
  refine ⟨inside, ?_, ?_, ?_⟩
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
  · intro sp sb hpq a
    by_contra! hall
    have h₁ := hall ⟨(p, a.val), a.property⟩ (Or.inl rfl)
    have h₂ := hall ⟨(r a, a.val), hr₁ a⟩ (Or.inl rfl)
    have h₃ := hall ⟨(r a, (e a).val), hr₂ a⟩ (Or.inr rfl)
    have h₄ := hall ⟨(q, (e a).val), (e a).property⟩ (Or.inr rfl)
    exact hpq (h₁.trans (h₂.symm.trans (h₃.trans h₄.symm)))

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
    · obtain ⟨inside, disjoint, route, _⟩ :=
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

/-- An expansion of a finite incidence structure with uniform point degree, large blocks,
and the joining and intersection properties has vertex connectivity equal to the point degree. -/
theorem vertexConnectivity_eq [Fintype P] [Finite B] [Nontrivial P]
    [DecidableEq (Vertex I K)]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, k ≤ Nat.card (Block I b))
    (hK : 0 < K) : vertexConnectivity (graph I K) = k := by
  classical
  let i : Fin K := ⟨0, hK⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let e : Pencil I p ↪ Vertex I K :=
    ⟨fun b => flag b.property, fun a b h =>
      Subtype.ext (congrArg (fun f : Flag I => f.val.2) (Sum.inr.inj h))⟩
  let : Fintype (Pencil I p) := Fintype.ofFinite _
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

private noncomputable def join (h : UniqueJoiningBlock I) {p q : P} (hne : p ≠ q) : B :=
  (h hne).exists.choose

private theorem join_incident (h : UniqueJoiningBlock I) {p q : P} (hne : p ≠ q) :
    I p (join h hne) ∧ I q (join h hne) :=
  (h hne).exists.choose_spec

private noncomputable def pencilPartitions (hjoin : UniqueJoiningBlock I) (p : P) :
    {q : P // q ≠ p} ≃ Σ b : Pencil I p, {q : Block I b.val // q.val ≠ p} where
  toFun q :=
    let h := join_incident hjoin q.property.symm
    ⟨⟨_, h.1⟩, ⟨⟨q.val, h.2⟩, q.property⟩⟩
  invFun z := ⟨z.2.val.val, z.2.property⟩
  left_inv q := rfl
  right_inv := by
    rintro ⟨⟨b, hb⟩, ⟨⟨q, hq⟩, hne⟩⟩
    have he := join_unique hjoin hne.symm (join_incident hjoin hne.symm) ⟨hb, hq⟩
    have ext {x y : Σ b : Pencil I p, {q : Block I b.val // q.val ≠ p}}
        (hb : x.1 = y.1) (hq : x.2.val.val = y.2.val.val) : x = y := by
      obtain ⟨b, x⟩ := x
      obtain ⟨c, y⟩ := y
      dsimp at hb hq
      subst c
      rw [show x = y from Subtype.ext (Subtype.ext hq)]
    exact ext (Subtype.ext he) rfl

private theorem card_ne {X : Type*} [Finite X] (x : X) :
    Nat.card {y : X // y ≠ x} = Nat.card X - 1 := by
  change ({x}ᶜ : Set X).ncard = _
  rw [Set.ncard_compl, Set.ncard_singleton]

private theorem point_count [Finite P] [Finite B] (hjoin : UniqueJoiningBlock I)
    (hblock : ∀ b, Nat.card (Block I b) = k) (p : P) :
    Nat.card P - 1 = Nat.card (Pencil I p) * (k - 1) := by
  classical
  let : Fintype (Pencil I p) := Fintype.ofFinite _
  let (b : Pencil I p) : Fintype {q : Block I b.val // q.val ≠ p} := Fintype.ofFinite _
  have hterm (b : Pencil I p) : Fintype.card {q : Block I b.val // q.val ≠ p} = k - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h := card_ne (⟨p, b.property⟩ : Block I b.val)
    simp only [ne_eq, Subtype.ext_iff, hblock] at h
    exact h
  calc
    Nat.card P - 1 = Nat.card {q : P // q ≠ p} := (card_ne p).symm
    _ = Nat.card (Σ b : Pencil I p, {q : Block I b.val // q.val ≠ p}) :=
      Nat.card_congr (pencilPartitions hjoin p)
    _ = Nat.card (Pencil I p) * (k - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
      simp [hterm]

private theorem nearly_full_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a + b - 1 ≤ a * b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

private theorem set_count {X : Type*} [Finite X] (S : Set X) :
    Nat.card S + Nat.card ↥Sᶜ = Nat.card X :=
  Set.ncard_add_ncard_compl S

private theorem card_le_deleted {X V : Type*} [Finite V] {D : Set (Sym2 V)}
    (f : X → Sym2 V) (hf : Function.Injective f) (hD : ∀ x, f x ∈ D) :
    Nat.card X ≤ D.ncard :=
  Nat.card_le_card_of_injective (fun x => (⟨f x, hD x⟩ : D))
    (fun _ _ e => hf (congrArg Subtype.val e))

private theorem sym2_of_sides {V : Type*} (S : Set V) {x y u v : V}
    (hx : x ∈ S) (hv : v ∉ S) (he : s(x, y) = s(u, v)) : x = u ∧ y = v := by
  rcases Sym2.eq_iff.mp he with h | ⟨h, _⟩
  · exact h
  · exact (hv (h ▸ hx)).elim

private def IsCrossing {V : Type*} (S : Set V) (x y : V) : Prop := ¬ (x ∈ S ↔ y ∈ S)

private abbrev Pays {V : Type*} (G : SimpleGraph V) (S : Set V) (D : Set (Sym2 V)) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → IsCrossing S x y → s(x, y) ∈ D

private noncomputable def cliqueCrossings {X V : Type*} {G : SimpleGraph V} {S : Set V}
    {D : Set (Sym2 V)} (pay : Pays G S D) (f : X ↪ V)
    (adj : ∀ x y, x ≠ y → G.Adj (f x) (f y)) :
    ↥(f ⁻¹' S) × ↥(f ⁻¹' S)ᶜ ↪ D where
  toFun z := ⟨s(f z.1.val, f z.2.val),
    pay (adj _ _ fun h => z.2.property (h ▸ z.1.property))
      (fun h => z.2.property (h.mp z.1.property))⟩
  inj' a b h := by
    obtain ⟨hl, hr⟩ := sym2_of_sides S a.1.property b.2.property (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (f.injective hl)) (Subtype.ext (f.injective hr))

private abbrev cloneEmbedding (p : P) : Fin K ↪ Vertex I K :=
  ⟨clone p, fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

private abbrev blockEmbedding (b : B) : Block I b ↪ Vertex I K :=
  ⟨fun q => flag q.property,
    fun _ _ e => Subtype.ext (congrArg (fun f : Flag I => f.val.1) (Sum.inr.inj e))⟩

private theorem incidence_edge_eq {p q : P} {f g : Flag I} {i j : Fin K}
    (e : s(clone p i, Sum.inr f) = s(clone q j, Sum.inr g)) : f = g ∧ i = j := by
  rcases Sym2.eq_iff.mp e with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact ⟨Sum.inr.inj h₂, congrArg Prod.snd (Sum.inl.inj h₁)⟩
  · cases h₁

private theorem split_clones_pay [Finite P] [Finite B]
    {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))}
    (pay : Pays (graph I K) S D) {p : P} {i j : Fin K}
    (hi : clone p i ∈ S) (hj : clone p j ∉ S) (hpencil : Nat.card (Pencil I p) = k) :
    k + K - 1 ≤ D.ncard := by
  classical
  let f := cloneEmbedding (I := I) (K := K) p
  let A := f ⁻¹' S
  let internal := cliqueCrossings pay f (fun u v h =>
    ⟨rfl, fun e => h (congrArg Prod.snd e)⟩)
  let side (b : Pencil I p) := if (flag b.property : Vertex I K) ∈ S then j else i
  let incidence (b : Pencil I p) : D :=
    ⟨s(clone p (side b), flag b.property), by
      apply pay (clone_adj_flag b.property (side b))
      by_cases hb : (flag b.property : Vertex I K) ∈ S
      · simp [IsCrossing, side, hb, hj]
      · simp [IsCrossing, side, hb, hi]⟩
  have hinj : Function.Injective incidence := by
    intro a b e
    rcases Sym2.eq_iff.mp (congrArg Subtype.val e) with h | h
    · exact Subtype.ext (congrArg (fun g : Flag I => g.val.2) (Sum.inr.inj h.2))
    · cases h.1
  have combined : Function.Injective (Sum.elim internal incidence) :=
    internal.injective.sumElim hinj (by
      intro u b hb
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hb) with h | h
      · exact Sum.inl_ne_inr h.2
      · exact Sum.inl_ne_inr h.1)
  have bound := Nat.card_le_card_of_injective _ combined
  let : Nonempty A := ⟨⟨i, hi⟩⟩
  let : Nonempty ↥Aᶜ := ⟨⟨j, hj⟩⟩
  have hprod := nearly_full_product (Nat.card_pos (α := A)) (Nat.card_pos (α := ↥Aᶜ))
  have hsum := set_count A
  rw [Nat.card_fin] at hsum
  rw [Nat.card_sum, Nat.card_prod, hpencil] at bound
  change _ ≤ D.ncard at bound
  change Nat.card A * Nat.card ↥Aᶜ + _ ≤ D.ncard at bound
  omega

private theorem split_block_pays [Finite P] [Finite B]
    {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))}
    (pay : Pays (graph I K) S D) {b : B} {p q : Block I b}
    (hp : flag p.property ∈ S) (hq : flag q.property ∉ S)
    (hblock : Nat.card (Block I b) = k) (f : Flag I)
    (hopposes : ∀ i : Fin K, IsCrossing S (clone f.val.1 i) (.inr f)) :
    k + K - 1 ≤ D.ncard := by
  classical
  let A := blockEmbedding (I := I) (K := K) b ⁻¹' S
  let internal := cliqueCrossings pay (blockEmbedding b) (fun u v h =>
    flag_adj_flag u.property v.property (fun e => h (Subtype.ext e)))
  let cross (i : Fin K) : D :=
    ⟨s(clone f.val.1 i, Sum.inr f), pay (clone_adj_flag f.property i) (hopposes i)⟩
  have hinj : Function.Injective cross := by
    intro i j e
    apply (cloneEmbedding (I := I) f.val.1).injective
    rcases Sym2.eq_iff.mp (congrArg Subtype.val e) with h | h
    · exact h.1
    · cases h.1
  have combined : Function.Injective (Sum.elim internal cross) :=
    internal.injective.sumElim hinj (by
      intro u i hi
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hi) with h | h
      · exact Sum.inr_ne_inl h.1
      · exact Sum.inr_ne_inl h.2)
  have bound := Nat.card_le_card_of_injective _ combined
  let : Nonempty A := ⟨⟨p, hp⟩⟩
  let : Nonempty ↥Aᶜ := ⟨⟨q, hq⟩⟩
  have hprod := nearly_full_product (Nat.card_pos (α := A)) (Nat.card_pos (α := ↥Aᶜ))
  have hsum := set_count A
  rw [hblock] at hsum
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin] at bound
  change _ ≤ D.ncard at bound
  change Nat.card A * Nat.card ↥Aᶜ + _ ≤ D.ncard at bound
  omega

private theorem disagreement_pays [Finite P] [Finite B]
    {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))} (pay : Pays (graph I K) S D)
    (A : Type*) (f : A → Flag I) (hinj : Function.Injective f)
    (h : ∀ a i, IsCrossing S (clone (f a).val.1 i) (.inr (f a))) :
    Nat.card A * K ≤ D.ncard := by
  let edges (z : A × Fin K) := s(clone (f z.1).val.1 z.2, Sum.inr (f z.1))
  have hinj' : Function.Injective edges := by
    intro x y he
    obtain ⟨hf, hi⟩ := incidence_edge_eq he
    exact Prod.ext (hinj hf) hi
  simpa only [Nat.card_prod, Nat.card_fin] using
    card_le_deleted edges hinj' (fun z => pay (clone_adj_flag (f z.1).property z.2) (h _ _))

private theorem whole_blocks_pay [Finite P] [Finite B]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, Nat.card (Block I b) = k)
    (i : Fin K) {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))}
    (pay : Pays (graph I K) S D) (hs : S.Nonempty) (ht : (Sᶜ).Nonempty)
    (coherent : ∀ p j, clone p j ∈ S ↔ clone p i ∈ S)
    (sideB : B → Prop) (whole : ∀ f : Flag I, (.inr f : Vertex I K) ∈ S ↔ sideB f.val.2) :
    k * K ≤ D.ncard := by
  classical
  let sideP (p : P) := (clone p i : Vertex I K) ∈ S
  by_cases h : ∃ p q, ¬ (sideP p ↔ sideP q)
  · obtain ⟨p, q, hpq⟩ := h
    have hn : p ≠ q := fun e => hpq (e ▸ Iff.rfl)
    obtain ⟨inside, disjoint, _, routes⟩ :=
      exists_routes hjoin hmeet hn ((hpencil p).trans (hpencil q).symm) i i
    choose f hf hdis using routes sideP sideB hpq
    have hbound := disagreement_pays pay (Pencil I p) f
      (fun a b e => disjoint (hf a) (e.symm ▸ hf b))
      (fun a j h => hdis a ((coherent _ j).symm.trans (h.trans (whole (f a)))))
    simpa only [hpencil] using hbound
  · push Not at h
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    have opposite (z w : Vertex I K) (hz : z ∈ S) (hw : w ∉ S) :
        ∃ b, ∀ p, ¬ (sideP p ↔ sideB b) := by
      cases z with
      | inl z =>
        have hpos : ∀ p, sideP p := fun p => (h z.1 p).mp ((coherent z.1 z.2).mp hz)
        cases w with
        | inl w => exact (hw ((coherent w.1 w.2).mpr (hpos w.1))).elim
        | inr f => exact ⟨f.val.2, fun p he => hw ((whole f).mpr (he.mp (hpos p)))⟩
      | inr f =>
        by_cases hf : ∀ p, sideP p
        · cases w with
          | inl w => exact (hw ((coherent w.1 w.2).mpr (hf w.1))).elim
          | inr g => exact ⟨g.val.2, fun p he => hw ((whole g).mpr (he.mp (hf p)))⟩
        · push Not at hf
          obtain ⟨p, hp⟩ := hf
          exact ⟨f.val.2, fun q he => hp ((h q p).mp (he.mpr ((whole f).mp hz)))⟩
    obtain ⟨b, hb⟩ := opposite x y hx hy
    let f (p : Block I b) : Flag I := ⟨(p.val, b), p.property⟩
    have hbound := disagreement_pays pay (Block I b) f
      (fun p q e => Subtype.ext (congrArg (fun a : Flag I => a.val.1) e))
      (fun p j he => hb p.val ((coherent p.val j).symm.trans (he.trans (whole (f p)))))
    simpa only [hblock] using hbound

private noncomputable def blockIndex [Finite P] (b : B) (hb : Nat.card (Block I b) = k)
    (p : Block I b) : {q : Block I b // q ≠ p} ≃ Fin (k - 1) :=
  Finite.equivFinOfCardEq ((card_ne p).trans (congrArg (· - 1) hb))

private theorem blockIndex_eq [Finite P] (hblock : ∀ b, Nat.card (Block I b) = k)
    {b c : B} (he : b = c) {p q : Block I b} {r s : Block I c}
    (hp : p.val = r.val) (hq : q ≠ p) (hs : s ≠ r)
    (hindex : blockIndex b (hblock b) p ⟨q, hq⟩ = blockIndex c (hblock c) r ⟨s, hs⟩) :
    q.val = s.val := by
  subst c
  have hpr : p = r := Subtype.ext hp
  subst r
  exact congrArg (fun x : {x : Block I b // x ≠ p} => x.val.val)
    ((blockIndex b (hblock b) p).injective hindex)

private theorem mixed_blocks_pay [Finite P] [Finite B]
    (hjoin : UniqueJoiningBlock I) (hblock : ∀ b, Nat.card (Block I b) = k)
    (hsize : Nat.card P - 1 = k * (k - 1)) (hk : 2 ≤ k) (i : Fin K)
    {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))}
    (pay : Pays (graph I K) S D)
    (coherent : ∀ p j, clone p j ∈ S ↔ clone p i ∈ S)
    (splitAgrees : ∀ (b : B) (p q : Block I b), flag p.property ∈ S → flag q.property ∉ S →
      ∀ f : Flag I, f.val.2 = b → ((clone f.val.1 i : Vertex I K) ∈ S ↔ .inr f ∈ S))
    (A : Set P) (hA : ∀ p, p ∈ A ↔ (clone p i : Vertex I K) ∈ S)
    (ha : A.Nonempty) (hb : (Aᶜ).Nonempty) :
    min (k + K - 1) (k * (k - 1)) ≤ D.ncard := by
  classical
  -- Give each crossing point pair m slots. In a split block the edge records both
  -- flags. In a whole block the incidence edge records one flag and the slot
  -- indexes the other point among the k - 1 points of that block.
  let m := min K (k - 1)
  let X := A × ↥Aᶜ
  have ne (x : X) : x.1.val ≠ x.2.val :=
    fun e => x.2.property (e ▸ x.1.property)
  let b (x : X) := join hjoin (ne x)
  let p (x : X) : Block I (b x) := ⟨x.1.val, (join_incident hjoin (ne x)).1⟩
  let q (x : X) : Block I (b x) := ⟨x.2.val, (join_incident hjoin (ne x)).2⟩
  let fp (x : X) : Flag I := ⟨(x.1.val, b x), (p x).property⟩
  let fq (x : X) : Flag I := ⟨(x.2.val, b x), (q x).property⟩
  let split (c : B) : Prop :=
    ∃ u v : Block I c, flag u.property ∈ S ∧ flag v.property ∉ S
  let ref (c : B) : Prop := ∃ u : Block I c, flag u.property ∈ S
  have uniform {c : B} (hs : ¬ split c) (u : Block I c) :
      (flag u.property : Vertex I K) ∈ S ↔ ref c := by
    refine ⟨fun h => ⟨u, h⟩, ?_⟩
    rintro ⟨v, hv⟩
    by_contra! hu
    exact hs ⟨v, u, hv, hu⟩
  have ppos (x : X) (j : Fin K) : (clone x.1.val j : Vertex I K) ∈ S :=
    (coherent _ _).mpr ((hA _).mp x.1.property)
  have qneg (x : X) (j : Fin K) : (clone x.2.val j : Vertex I K) ∉ S :=
    fun h => x.2.property ((hA _).mpr ((coherent _ _).mp h))
  let liftK : Fin m ↪ Fin K := Fin.castLEEmb (min_le_left _ _)
  let liftk : Fin m ↪ Fin (k - 1) := Fin.castLEEmb (min_le_right _ _)
  let hit (x : X) (t : Fin m) : D × Fin (k - 1) :=
    if hs : split (b x) then
      ⟨⟨s(Sum.inr (fp x), Sum.inr (fq x)), by
          obtain ⟨u, v, hu, hv⟩ := hs
          have ep := splitAgrees _ u v hu hv (fp x) rfl
          have eq := splitAgrees _ u v hu hv (fq x) rfl
          exact pay (flag_adj_flag (p x).property (q x).property (ne x))
            (fun h => qneg x i (eq.mpr (h.mp (ep.mp (ppos x i)))))⟩, liftk t⟩
    else if hr : ref (b x) then
      ⟨⟨s(clone x.2.val (liftK t), Sum.inr (fq x)), pay (clone_adj_flag (q x).property _)
          (fun h => qneg x _ (h.mpr ((uniform hs (q x)).mpr hr)))⟩,
        blockIndex _ (hblock _) (q x) ⟨p x, fun e => ne x (congrArg Subtype.val e)⟩⟩
    else
      ⟨⟨s(clone x.1.val (liftK t), Sum.inr (fp x)), pay (clone_adj_flag (p x).property _)
          (fun h => hr ((uniform hs (p x)).mp (h.mp (ppos x _))))⟩,
        blockIndex _ (hblock _) (p x) ⟨q x, fun e => (ne x).symm (congrArg Subtype.val e)⟩⟩
  have hinj : Function.Injective (fun z : X × Fin m => hit z.1 z.2) := by
    rintro ⟨x, t⟩ ⟨y, u⟩ he
    have eedge := congrArg (fun z : D × Fin (k - 1) => z.1.val) he
    have eindex := congrArg (Prod.snd : D × Fin (k - 1) → Fin (k - 1)) he
    change (hit x t).1.val = (hit y u).1.val at eedge
    change (hit x t).2 = (hit y u).2 at eindex
    by_cases hx : split (b x) <;> by_cases hy : split (b y)
    · simp only [hit, dite_eq_left hx, dite_eq_left hy] at eedge eindex
      obtain ⟨x₁, x₂, h₁, h₂⟩ := hx
      obtain ⟨y₁, y₂, h₃, h₄⟩ := hy
      have hl := (splitAgrees _ x₁ x₂ h₁ h₂ (fp x) rfl).mp (ppos x i)
      have hr := (qneg y i).comp (splitAgrees _ y₁ y₂ h₃ h₄ (fq y) rfl).mpr
      obtain ⟨hl', hr'⟩ := sym2_of_sides S hl hr eedge
      exact Prod.ext (Prod.ext
        (Subtype.ext (congrArg (fun f : Flag I => f.val.1) (Sum.inr.inj hl')))
        (Subtype.ext (congrArg (fun f : Flag I => f.val.1) (Sum.inr.inj hr'))))
        (liftk.injective eindex)
    · by_cases h : ref (b y) <;>
        simp only [hit, dite_eq_left hx, dite_eq_right hy, h, dite_true, dite_false] at eedge <;>
        rcases Sym2.eq_iff.mp eedge with e | e
      all_goals first | exact (Sum.inr_ne_inl e.1).elim | exact (Sum.inr_ne_inl e.2).elim
    · by_cases h : ref (b x) <;>
        simp only [hit, dite_eq_right hx, dite_eq_left hy, h, dite_true, dite_false] at eedge <;>
        rcases Sym2.eq_iff.mp eedge.symm with e | e
      all_goals first | exact (Sum.inr_ne_inl e.1).elim | exact (Sum.inr_ne_inl e.2).elim
    · have recover {f g : Flag I} (hf : f = g) : f.val.2 = g.val.2 :=
        congrArg (fun a : Flag I => a.val.2) hf
      by_cases hxr : ref (b x) <;> by_cases hyr : ref (b y)
      all_goals
        simp only [hit, dite_eq_right hx, dite_eq_right hy, hxr, hyr, dite_true, dite_false]
          at eedge eindex
        obtain ⟨hf, ht'⟩ := incidence_edge_eq eedge
        have ht := liftK.injective ht'
      · have eb : b x = b y := recover hf
        have ep := congrArg (fun f : Flag I => f.val.1) hf
        have eq : x.2 = y.2 := Subtype.ext ep
        have hp : x.1 = y.1 := Subtype.ext (blockIndex_eq hblock eb ep _ _ eindex)
        exact Prod.ext (Prod.ext hp eq) ht
      · have eb : b x = b y := recover hf
        exact (hyr (eb ▸ hxr)).elim
      · have eb : b x = b y := recover hf
        exact (hxr (eb.symm ▸ hyr)).elim
      · have eb : b x = b y := recover hf
        have ep := congrArg (fun f : Flag I => f.val.1) hf
        have hp : x.1 = y.1 := Subtype.ext ep
        have eq : x.2 = y.2 := Subtype.ext (blockIndex_eq hblock eb ep _ _ eindex)
        exact Prod.ext (Prod.ext hp eq) ht
  have hcount := Nat.card_le_card_of_injective _ hinj
  conv at hcount => lhs; rw [Nat.card_prod, Nat.card_fin]
  conv at hcount => rhs; rw [Nat.card_prod, Nat.card_fin]
  change Nat.card X * m ≤ D.ncard * (k - 1) at hcount
  have hprod : k * (k - 1) ≤ Nat.card X := by
    change k * (k - 1) ≤ Nat.card (A × ↥Aᶜ)
    rw [Nat.card_prod]
    have hsum := set_count A
    have hne : Nonempty A := ha.to_subtype
    have hne' : Nonempty ↥Aᶜ := hb.to_subtype
    have hprod := nearly_full_product (Nat.card_pos (α := A)) (Nat.card_pos (α := ↥Aᶜ))
    omega
  have hpay : k * m ≤ D.ncard := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k - 1)
    calc
      k * m * (k - 1) = (k * (k - 1)) * m := by ac_rfl
      _ ≤ Nat.card X * m := Nat.mul_le_mul_right _ hprod
      _ ≤ _ := hcount
  by_cases hK : K ≤ k - 1
  · have hm : m = K := min_eq_left hK
    have hf := nearly_full_product (a := k) (b := K) (by omega) (by have := i.isLt; omega)
    rw [hm] at hpay
    exact (min_le_left _ _).trans (hf.trans hpay)
  · have hm : m = k - 1 := min_eq_right (by omega)
    rw [hm] at hpay
    exact (min_le_right _ _).trans hpay

private theorem all_cuts_pay [Finite P] [Finite B]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, Nat.card (Block I b) = k)
    (hk : 2 ≤ k) (i : Fin K) {S : Set (Vertex I K)} {D : Set (Sym2 (Vertex I K))}
    (pay : Pays (graph I K) S D) (hs : S.Nonempty) (ht : (Sᶜ).Nonempty) :
    min (k + K - 1) (k * (k - 1)) ≤ D.ncard := by
  classical
  by_cases hsplit : ∃ (p : P) (s t : Fin K), clone p s ∈ S ∧ clone p t ∉ S
  · obtain ⟨p, s, t, hp, hq⟩ := hsplit
    exact (min_le_left _ _).trans (split_clones_pay pay hp hq (hpencil p))
  have coherent (p : P) (j : Fin K) : clone p j ∈ S ↔ clone p i ∈ S := by
    constructor
    · exact fun h => by_contra fun hn => hsplit ⟨p, j, i, h, hn⟩
    · exact fun h => by_contra fun hn => hsplit ⟨p, i, j, h, hn⟩
  let split (b : B) : Prop := ∃ p q : Block I b, flag p.property ∈ S ∧ flag q.property ∉ S
  by_cases hbad : ∃ (f : Flag I), split f.val.2 ∧ IsCrossing S (clone f.val.1 i) (.inr f)
  · obtain ⟨f, ⟨p, q, hp, hq⟩, hf⟩ := hbad
    exact (min_le_left _ _).trans (split_block_pays pay hp hq (hblock _) f
      (fun j e => hf ((coherent _ j).symm.trans e)))
  have agrees {b : B} (hb : split b) (f : Flag I) (hf : f.val.2 = b) :
      (clone f.val.1 i : Vertex I K) ∈ S ↔ .inr f ∈ S := by
    by_contra hn
    exact hbad ⟨f, hf.symm ▸ hb, hn⟩
  by_cases hsb : ∃ b, split b
  · obtain ⟨b, p, q, hp, hq⟩ := hsb
    let A : Set P := {p | clone p i ∈ S}
    have ha : A.Nonempty := ⟨p.val, (agrees ⟨p, q, hp, hq⟩ ⟨(p.val, b), p.property⟩ rfl).mpr hp⟩
    have hb : (Aᶜ).Nonempty := ⟨q.val,
      fun h => hq ((agrees ⟨p, q, hp, hq⟩ ⟨(q.val, b), q.property⟩ rfl).mp h)⟩
    have hsize := point_count hjoin hblock p.val
    rw [hpencil] at hsize
    exact mixed_blocks_pay hjoin hblock hsize hk i pay coherent
      (fun _ u v hu hv => agrees ⟨u, v, hu, hv⟩) A (fun _ => Iff.rfl) ha hb
  · let sideB (b : B) : Prop := ∃ p : Block I b, flag p.property ∈ S
    have whole (f : Flag I) : (.inr f : Vertex I K) ∈ S ↔ sideB f.val.2 := by
      refine ⟨fun h => ⟨⟨f.val.1, f.property⟩, h⟩, ?_⟩
      rintro ⟨p, hp⟩
      by_contra! hn
      exact hsb ⟨f.val.2, p, ⟨f.val.1, f.property⟩, hp, hn⟩
    have hpay := whole_blocks_pay hjoin hmeet hpencil hblock i pay hs ht coherent sideB whole
    have hK : 0 < K := Nat.zero_lt_of_lt i.isLt
    exact (min_le_left _ _).trans ((nearly_full_product (by omega) hK).trans hpay)

private def edgeBoundary {V : Type*} (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e | ∃ x y, G.Adj x y ∧ IsCrossing S x y ∧ s(x, y) = e}

private theorem boundary_blocks_reach {V : Type*} (G : SimpleGraph V) (S : Set V)
    {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    ¬ (G.deleteEdges (edgeBoundary G S)).Reachable x y := by
  rintro ⟨w⟩
  revert hy
  induction w with
  | nil => exact fun hn => hn hx
  | @cons u v z huv w ih =>
    intro hz
    apply fun hv => ih hv hz
    by_contra hv
    have h := deleteEdges_adj.mp huv
    exact h.2 ⟨u, v, h.1, fun he => hv (he.mp hx), rfl⟩

private theorem boundary_le_connected {V : Type*} {G : SimpleGraph V} {n : ℕ} {S : Set V}
    (h : G.IsEdgeConnected n) (hs : S.Nonempty) (ht : (Sᶜ).Nonempty) :
    (n : ℕ∞) ≤ (edgeBoundary G S).encard := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  exact le_of_not_gt fun hn => boundary_blocks_reach G S hx hy (h x y hn)

private theorem edgeConnected_of_all_cuts [Finite P] [Finite B]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, Nat.card (Block I b) = k)
    (hk : 2 ≤ k) (i : Fin K) :
    (graph I K).IsEdgeConnected (min (k + K - 1) (k * (k - 1)) : ℕ) := by
  intro x y D hD
  by_contra hxy
  let H := (graph I K).deleteEdges D
  let S : Set (Vertex I K) := {v | H.Reachable x v}
  have pay : Pays (graph I K) S D := by
    intro u v hadj hc
    by_contra hn
    have hreach := (deleteEdges_adj.mpr ⟨hadj, hn⟩ : H.Adj u v).reachable
    exact hc ⟨fun hu => hu.trans hreach, fun hv => hv.trans hreach.symm⟩
  have h := all_cuts_pay hjoin hmeet hpencil hblock hk i pay ⟨x, Reachable.refl _⟩ ⟨y, hxy⟩
  have hc := ENat.natCast_le_natCast.mpr h
  rw [(Set.toFinite D).cast_ncard_eq] at hc
  exact hD.not_ge hc

private theorem boundary_le_range {V A : Type*} [Finite A]
    (G : SimpleGraph V) (S : Set V) (f : A → Sym2 V)
    (h : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → s(x, y) ∈ Set.range f) :
    (edgeBoundary G S).encard ≤ (Nat.card A : ℕ∞) := by
  classical
  have hsub : edgeBoundary G S ⊆ Set.range f := by
    rintro e ⟨x, y, hadj, hc, rfl⟩
    by_cases hx : x ∈ S
    · exact h x hx y (fun hy => hc (iff_of_true hx hy)) hadj
    · have hy : y ∈ S := by_contra fun hn => hc (iff_of_false hx hn)
      rw [Sym2.eq_swap]
      exact h y hy x hx hadj.symm
  exact (Set.encard_le_encard hsub).trans (by
    rw [← ENat.card_eq_coe_natCard]
    rw [← Set.image_univ, ← Set.encard_univ]
    exact Set.encard_image_le f Set.univ)

private theorem clone_cut_upper [Finite B] {p q : P} (hpq : p ≠ q) (i : Fin K)
    (hpencil : Nat.card (Pencil I p) = k) {n : ℕ} (h : (graph I K).IsEdgeConnected n) :
    n ≤ k + K - 1 := by
  classical
  let S : Set (Vertex I K) := {clone p i}
  let f : {j : Fin K // j ≠ i} ⊕ Pencil I p → Sym2 (Vertex I K)
    | .inl j => s(clone p i, clone p j.val)
    | .inr b => s(clone p i, flag b.property)
  have hs : S.Nonempty := ⟨clone p i, rfl⟩
  have ht : (Sᶜ).Nonempty := ⟨clone q i, fun he => hpq (congrArg Prod.fst (Sum.inl.inj he)).symm⟩
  have hin := boundary_le_range (graph I K) S f (by
    rintro x (rfl : x = clone p i) (⟨r,j⟩ | g) hy hadj
    · have he : p = r := hadj.1
      subst r
      exact ⟨.inl ⟨j, fun e => hy (by simp [S, e])⟩, rfl⟩
    · change p = g.val.1 at hadj
      exact ⟨.inr ⟨g.val.2, hadj.symm ▸ g.property⟩,
        congrArg (fun z => s(clone p i, Sum.inr z)) (Subtype.ext (Prod.ext hadj rfl))⟩)
  rw [Nat.card_sum, card_ne, Nat.card_fin, hpencil] at hin
  have hh := ENat.natCast_le_natCast.mp ((boundary_le_connected h hs ht).trans hin)
  have hk : 0 < K := Nat.zero_lt_of_lt i.isLt
  omega

private theorem point_cut_upper [Finite P] {p q : P} (hpq : p ≠ q) (i : Fin K)
    (hjoin : UniqueJoiningBlock I) {n : ℕ} (h : (graph I K).IsEdgeConnected n) :
    n ≤ Nat.card P - 1 := by
  classical
  let base : Vertex I K → P
    | .inl x => x.1
    | .inr f => f.val.1
  let S : Set (Vertex I K) := {x | base x = p}
  let f (r : {r : P // r ≠ p}) : Sym2 (Vertex I K) :=
    s(flag (join_incident hjoin r.property.symm).1, flag (join_incident hjoin r.property.symm).2)
  have hin := boundary_le_range (graph I K) S f (by
    rintro (⟨x,j⟩ | a) hx (⟨y,t⟩ | b) hy hadj
    · exact (hy (hadj.1.symm.trans hx)).elim
    · exact (hy ((show x = b.val.1 from hadj).symm.trans hx)).elim
    · exact (hy ((show y = a.val.1 from hadj).trans hx)).elim
    · change a.val.1 = p at hx
      change b.val.1 ≠ p at hy
      have hp : I p a.val.2 := hx ▸ a.property
      have hq : I b.val.1 a.val.2 := hadj.1.symm ▸ b.property
      have eb := join_unique hjoin hy.symm (join_incident hjoin hy.symm) ⟨hp, hq⟩
      refine ⟨⟨b.val.1, hy⟩, ?_⟩
      exact congrArg₂ (fun x y : Flag I => s((.inr x : Vertex I K), .inr y))
        (Subtype.ext (Prod.ext hx.symm eb)) (Subtype.ext (Prod.ext rfl (eb.trans hadj.1))))
  rw [card_ne] at hin
  have hs : S.Nonempty := ⟨clone p i, rfl⟩
  have ht : (Sᶜ).Nonempty := ⟨clone q i, hpq.symm⟩
  exact ENat.natCast_le_natCast.mp ((boundary_le_connected h hs ht).trans hin)

/-- The greatest edge-deletion connectivity of the expansion, expressed using Mathlib's
`IsEdgeConnected`. Both upper bounds are witnessed by cuts. -/
theorem edgeConnectivity_eq [Finite P] [Finite B] [Nontrivial P]
    (hjoin : UniqueJoiningBlock I) (hmeet : ∀ ⦃b c⦄, b ≠ c → ∃ r, I r b ∧ I r c)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k) (hblock : ∀ b, Nat.card (Block I b) = k)
    (hk : 2 ≤ k) (hK : 0 < K) :
    IsGreatest {n : ℕ | (graph I K).IsEdgeConnected n} (min (k + K - 1) (k * (k - 1))) := by
  let i : Fin K := ⟨0, hK⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  have hsize := point_count hjoin hblock p
  rw [hpencil] at hsize
  refine ⟨edgeConnected_of_all_cuts hjoin hmeet hpencil hblock hk i, ?_⟩
  intro n hn
  exact le_min (clone_cut_upper hpq i (hpencil p) hn) (hsize ▸ point_cut_upper hpq i hjoin hn)

private theorem card_sigma_const {X : Type*} {Y : X → Type*} [Finite X] [∀ x, Finite (Y x)]
    (h : ∀ x, Nat.card (Y x) = k) : Nat.card (Sigma Y) = Nat.card X * k := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let (x : X) : Fintype (Y x) := Fintype.ofFinite _
  have hc (x : X) : Fintype.card (Y x) = k := (Nat.card_eq_fintype_card.symm.trans (h x))
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma, hc]

private theorem symmetric_pencils [Finite P] [Finite B] [Nonempty P]
    (hsym : Nat.card P = Nat.card B) (hk : 2 ≤ k) (hjoin : UniqueJoiningBlock I)
    (hblock : ∀ b, Nat.card (Block I b) = k) : ∀ p, Nat.card (Pencil I p) = k := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  let r := Nat.card (Pencil I p₀)
  have hr (p : P) : Nat.card (Pencil I p) = r :=
    Nat.eq_of_mul_eq_mul_right (by omega) ((point_count hjoin hblock p).symm.trans
      (point_count hjoin hblock p₀))
  let flat : (Σ p, Pencil I p) ≃ (Σ b, Block I b) :=
    ⟨fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩, fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have hc : Nat.card P * r = Nat.card B * k :=
    (card_sigma_const hr).symm.trans ((Nat.card_congr flat).trans (card_sigma_const hblock))
  rw [← hsym] at hc
  have he := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) hc
  exact fun p => (hr p).trans he

private theorem blocks_meet [Finite P] [Finite B] (hk : 2 ≤ k)
    (hjoin : UniqueJoiningBlock I) (hblock : ∀ b, Nat.card (Block I b) = k)
    (hpencil : ∀ p, Nat.card (Pencil I p) = k)
    {b c : B} (hbc : b ≠ c) : ∃ r, I r b ∧ I r c := by
  classical
  let e := (Finite.equivFinOfCardEq (hblock c)).symm
  have outside : ∃ p : Block I c, ¬ I p.val b := by
    by_contra! h
    let x := e ⟨0, by omega⟩
    let y := e ⟨1, by omega⟩
    have hxy : x.val ≠ y.val := fun he =>
      Nat.zero_ne_one (congrArg Fin.val (e.injective (Subtype.ext he)))
    exact hbc (join_unique hjoin hxy ⟨h x, h y⟩ ⟨x.property, y.property⟩)
  obtain ⟨p, hp⟩ := outside
  have ne (q : Block I b) : p.val ≠ q.val := fun h => hp (h.symm ▸ q.property)
  let f (q : Block I b) : Pencil I p.val :=
    ⟨join hjoin (ne q), (join_incident hjoin (ne q)).1⟩
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hne
    have hxy : x.val ≠ y.val := fun e => hne (Subtype.ext e)
    have ex : I x.val (f x).val := (join_incident hjoin (ne x)).2
    have ey : I y.val (f x).val := he.symm ▸ (join_incident hjoin (ne y)).2
    have hh := join_unique hjoin hxy ⟨ex, ey⟩ ⟨x.property, y.property⟩
    exact hp (hh ▸ (f x).property)
  have hsurj := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (hblock b).trans (hpencil p.val).symm⟩
  obtain ⟨q, hq⟩ := hsurj.2 ⟨c, p.property⟩
  have e : (f q).val = c := congrArg Subtype.val hq
  exact ⟨q.val, q.property, e ▸ (join_incident hjoin (ne q)).2⟩

/-- The three named invariants in Frasser's Problem 4 for every finite symmetric
`2-(v,k,1)` design with `k ≥ 3` and every positive clone count. -/
theorem symmetricDesign_connectivity [Fintype P] [Finite B] [Nonempty P]
    [DecidableEq (Vertex I K)]
    (hsym : Nat.card P = Nat.card B) (hk : 3 ≤ k) (hjoin : UniqueJoiningBlock I)
    (hblock : ∀ b : B, Nat.card {p // I p b} = k) (hK : 0 < K) :
    vertexConnectivity (graph I K) = k ∧
      IsGreatest {n : ℕ | (graph I K).IsEdgeConnected n} (min (k + K - 1) (k * (k - 1))) ∧
      (graph I K).girth = 3 := by
  classical
  let : Nonempty B := (Nat.card_pos_iff.mp (hsym ▸ Nat.card_pos (α := P))).1
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let e := (Finite.equivFinOfCardEq (hblock b)).symm
  let a := e ⟨0, by omega⟩
  let c := e ⟨1, by omega⟩
  let d := e ⟨2, by omega⟩
  have ne (x y : Fin k) (h : x ≠ y) : (e x).val ≠ (e y).val :=
    fun e' => h (e.injective (Subtype.ext e'))
  have hac : a.val ≠ c.val := ne _ _ (by intro h; cases h)
  have had : a.val ≠ d.val := ne _ _ (by intro h; cases h)
  have hcd : c.val ≠ d.val := ne _ _ (by intro h; cases h)
  let : Nontrivial P := ⟨⟨a.val, c.val, hac⟩⟩
  have hpencil := symmetric_pencils hsym (by omega : 2 ≤ k) hjoin hblock
  have hmeet : ∀ ⦃u v : B⦄, u ≠ v → ∃ r, I r u ∧ I r v :=
    fun _ _ h => blocks_meet (by omega) hjoin hblock hpencil h
  exact ⟨vertexConnectivity_eq hjoin hmeet hpencil (fun t => (hblock t).ge) hK,
    edgeConnectivity_eq hjoin hmeet hpencil hblock (by omega) hK,
    girth_eq_three_of_block b a.val c.val d.val a.property c.property d.property hac had hcd⟩

end D5.S3.Geometry.FiniteGeometry.FrasserFlagConnectivity
