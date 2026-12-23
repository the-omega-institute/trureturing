/- GID: D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Powerset]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.claim; result=D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.result; claim=D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.claim
   digest: The four-leaf example of Grinberg and Liber refutes strict linking representation. -/

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Grinberg–Liber (arXiv:2612.02365v1), Example 1.2 and Question 6.1.
A strict linking representation uses exactly the selected leaves as vertices. -/

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.GrinbergLiberStrictLinkingRefutation

abbrev Leaf := Fin 4
abbrev Vertex := Fin 7
abbrev Edge := Fin 6

-- Vertices 0,1,2 are r,u,v, respectively; vertices 3,4,5,6 are a,b,c,d.
-- Edges 0,1,2,3,4,5 are ru,rv,ua,ub,vc,vd, respectively.
def leafVertex (a : Leaf) : Vertex := ⟨a.val + 3, by omega⟩

def rootPath (v : Vertex) : List Edge :=
  match v.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [0, 2]
  | 4 => [0, 3]
  | 5 => [1, 4]
  | _ => [1, 5]

-- Descendants are the selected leaves whose unique root path contains the edge.
def descendants (e : Edge) : Finset Leaf :=
  Finset.univ.filter fun a => e ∈ rootPath (leafVertex a)

def phi (e : Edge) (j : ℕ) : ℤ := if e.val < 2 then min (j : ℤ) 1 else 0

-- The objective is the sum over all six original edges, with integer values.
def objective (Y : Finset Leaf) : ℤ :=
  ∑ e : Edge, phi e (Y ∩ descendants e).card

def Maximizing (Y : Finset Leaf) : Prop :=
  ∀ Z : Finset Leaf, Z.card = Y.card → objective Z ≤ objective Y

instance (Y : Finset Leaf) : Decidable (Maximizing Y) :=
  inferInstanceAs (Decidable (∀ Z : Finset Leaf, Z.card = Y.card → objective Z ≤ objective Y))

def group (x : Leaf) : Bool := decide (x.val < 2)

private theorem max_univ : Maximizing (Finset.univ : Finset Leaf) := by decide

private theorem all_triples : ∀ a b c : Leaf, a ≠ b → a ≠ c → b ≠ c →
    Maximizing {a, b, c} := by decide

private theorem max_pair : ∀ a b : Leaf, a ≠ b →
    (Maximizing {a, b} ↔ group a ≠ group b) := by decide

-- A directed simple path is a nonempty vertex list with the given endpoints,
-- distinct vertex positions, and an arc at every consecutive pair.
def Path (R : Leaf → Leaf → Prop) (a b : Leaf) (p : List Leaf) : Prop :=
  p.head? = some a ∧ p.getLast? = some b ∧ p.Nodup ∧ p.IsChain R

-- Exactly one path per terminal; their heads cover the starts, and their
-- vertex supports are pairwise disjoint. Nonempty paths and disjointness
-- ensure that the starts are used exactly once.
def Linked (R : Leaf → Leaf → Prop) (A B : Finset Leaf) : Prop :=
  ∃ p : Leaf → List Leaf,
    (∀ b ∈ B, ∃ a ∈ A, Path R a b (p b)) ∧
    (∀ a ∈ A, ∃ b ∈ B, (p b).head? = some a) ∧
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ v ∈ p b, v ∉ p c)

-- Ordinary linkages use a bijection of the endpoint sets and one path per
-- matched pair. This is exactly the list-family encoding in both directions.
private theorem linked_iff_bijection (R : Leaf → Leaf → Prop) (A B : Finset Leaf) :
    Linked R A B ↔ ∃ f : {b // b ∈ B} ≃ {a // a ∈ A},
      ∃ p : {b // b ∈ B} → List Leaf,
        (∀ b, Path R (f b).val b.val (p b)) ∧
        (∀ b c, b ≠ c → ∀ v ∈ p b, v ∉ p c) := by
  classical
  constructor
  · rintro ⟨p, hp, hcover, hdisj⟩
    let s : {b // b ∈ B} → {a // a ∈ A} := fun b =>
      ⟨Classical.choose (hp b.val b.property), (Classical.choose_spec (hp b.val b.property)).1⟩
    have hs (b : {b // b ∈ B}) : Path R (s b).val b.val (p b.val) :=
      (Classical.choose_spec (hp b.val b.property)).2
    have hinj : Function.Injective s := by
      intro b c h
      by_contra hne
      have hne' : b.val ≠ c.val := fun he => hne (Subtype.ext he)
      have hval : (s b).val = (s c).val := congrArg Subtype.val h
      apply hdisj b.val b.property c.val c.property hne' (s b).val
        (List.mem_of_head? (hs b).1)
      rw [hval]
      exact List.mem_of_head? (hs c).1
    have hsurj : Function.Surjective s := by
      intro a
      obtain ⟨b, hb, he⟩ := hcover a.val a.property
      refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
      exact Option.some.inj ((hs ⟨b,hb⟩).1.symm.trans he)
    let f := Equiv.ofBijective s ⟨hinj, hsurj⟩
    refine ⟨f, fun b => p b.val, hs, ?_⟩
    intro b c hne
    exact hdisj b.val b.property c.val c.property (fun he => hne (Subtype.ext he))
  · rintro ⟨f, p, hp, hd⟩
    let q : Leaf → List Leaf := fun b => if hb : b ∈ B then p ⟨b,hb⟩ else []
    refine ⟨q, ?_, ?_, ?_⟩
    · intro b hb
      exact ⟨(f ⟨b,hb⟩).val, (f ⟨b,hb⟩).property, by simpa [q,hb] using hp ⟨b,hb⟩⟩
    · intro a ha
      let b := f.symm ⟨a,ha⟩
      refine ⟨b.val,b.property,?_⟩
      have hh := (hp b).1
      have hh' : f b = ⟨a,ha⟩ := f.apply_symm_apply _
      rw [hh'] at hh
      simpa [q,b.property] using hh
    · intro b hb c hc hne v hv
      have hsub : (⟨b,hb⟩ : {b // b ∈ B}) ≠ ⟨c,hc⟩ := fun he => hne (congrArg Subtype.val he)
      exact by simpa [q,hb,hc] using hd ⟨b,hb⟩ ⟨c,hc⟩ hsub v (by simpa [q,hb] using hv)

private theorem trivial_link (R : Leaf → Leaf → Prop) (A : Finset Leaf) : Linked R A A := by
  refine ⟨fun b => [b], ?_, ?_, ?_⟩
  · intro b hb
    exact ⟨b, hb, by simp [Path]⟩
  · intro a ha
    exact ⟨a,ha,rfl⟩
  · intro b hb c hc hne v hv
    have hv' : v = b := by simpa using hv
    subst v
    simpa using hne

private theorem edge_of_path_avoiding (R : Leaf → Leaf → Prop) {s t : Leaf} {p : List Leaf}
    (hst : s ≠ t) (hp : Path R s t p) (hvertices : ∀ v ∈ p, v = s ∨ v = t) : R s t := by
  rcases p with _ | ⟨a, rest⟩
  · simp [Path] at hp
  · have ha : a = s := by simpa using hp.1
    subst a
    rcases rest with _ | ⟨b, tail⟩
    · exact (hst (by simpa using hp.2.1)).elim
    · have hb : b = s ∨ b = t := hvertices b (by simp)
      have hbs : b ≠ s := by
        intro he
        exact (List.nodup_cons.mp hp.2.2.1).1 (by simp [he])
      rw [← hb.resolve_left hbs]
      exact (List.isChain_cons_cons.mp hp.2.2.2).1

-- A triple forces the edge from the fourth vertex to the missing terminal.
private theorem forced_edge (R : Leaf → Leaf → Prop) {x y t z : Leaf}
    (hxy : x ≠ y) (hyz : y ≠ z) (hyt : y ≠ t)
    (hcover : ∀ v : Leaf, v = x ∨ v = y ∨ v = t ∨ v = z)
    (hlink : Linked R {x,t,z} {x,y,t}) : R z y := by
  obtain ⟨p, hp, _, hd⟩ := hlink
  have hxB : x ∈ ({x,y,t} : Finset Leaf) := by simp
  have hyB : y ∈ ({x,y,t} : Finset Leaf) := by simp
  have htB : t ∈ ({x,y,t} : Finset Leaf) := by simp
  obtain ⟨a, ha, hpa⟩ := hp y hyB
  obtain ⟨u, _, hpx⟩ := hp x hxB
  obtain ⟨v, _, hpt⟩ := hp t htB
  have nox : x ∉ p y := hd x hxB y hyB hxy x (List.mem_of_getLast? hpx.2.1)
  have nott : t ∉ p y := hd t htB y hyB hyt.symm t (List.mem_of_getLast? hpt.2.1)
  have haz : a = z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · subst a
      exact (nox (List.mem_of_head? hpa.1)).elim
    · subst a
      exact (nott (List.mem_of_head? hpa.1)).elim
    · exact ha
  subst a
  apply edge_of_path_avoiding R hyz.symm hpa
  intro w hw
  rcases hcover w with he | he | he | he
  · exact (nox (he ▸ hw)).elim
  · exact Or.inr he
  · exact (nott (he ▸ hw)).elim
  · exact Or.inl he

private theorem pair_link_of_edge (R : Leaf → Leaf → Prop) {x y z : Leaf}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hedge : R z y) :
    Linked R {x,z} {x,y} := by
  let p : Leaf → List Leaf := fun b => if b = x then [x] else [z,y]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb | hb
    · subst b
      exact ⟨x, by simp, by simp [p, Path]⟩
    · subst b
      exact ⟨z, by simp, by simp [p, Path, hxy.symm, hyz.symm, hedge]⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · subst a
      exact ⟨x, by simp, by simp [p]⟩
    · subst a
      exact ⟨y, by simp, by simp [p, hxy.symm]⟩
  · intro b hb c hc hne v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (hne rfl).elim
    · simp [p, hxy.symm] at hv ⊢
      subst v
      exact ⟨hxz,hxy⟩
    · simp [p,hxy.symm] at hv ⊢
      rcases hv with rfl | rfl
      · exact hxz.symm
      · exact hxy.symm
    · exact (hne rfl).elim

private theorem four_cover : ∀ x y t z : Leaf,
    x ≠ y → x ≠ t → x ≠ z → y ≠ t → y ≠ z → t ≠ z →
    ∀ v : Leaf, v = x ∨ v = y ∨ v = t ∨ v = z := by decide

private theorem obstruction (R : Leaf → Leaf → Prop) {x y t z : Leaf}
    (hxy : x ≠ y) (hxt : x ≠ t) (hxz : x ≠ z) (hyt : y ≠ t)
    (hyz : y ≠ z) (htz : t ≠ z) (hgroup : group x = group z)
    (rank2 : ∀ A : Finset Leaf, A.card = 2 → (Maximizing A ↔ Linked R A {x,y}))
    (rank3 : ∀ A : Finset Leaf, A.card = 3 → (Maximizing A ↔ Linked R A {x,y,t})) : False := by
  have hcard : ({x,t,z} : Finset Leaf).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxt,hxz]), Finset.card_pair htz]
  have htriple := (rank3 {x,t,z} hcard).mp (all_triples x t z hxt hxz htz)
  have he := forced_edge R hxy hyz hyt (four_cover x y t z hxy hxt hxz hyt hyz htz) htriple
  have hpair := (rank2 {x,z} (Finset.card_pair hxz)).mpr (pair_link_of_edge R hxy hxz hyz he)
  exact (max_pair x z hxz).mp hpair hgroup

private theorem obstruction_for_order (R : Leaf → Leaf → Prop) (W : List Leaf)
    (hW : W.Nodup) (hrep : ∀ Y : Finset Leaf, Maximizing Y ↔
      Y.card ≤ W.length ∧ Linked R Y (W.take Y.card).toFinset) : False := by
  have hlenge : 4 ≤ W.length := (hrep Finset.univ).mp max_univ |>.1
  have hlenle : W.length ≤ 4 := by
    rw [← List.toFinset_card_of_nodup hW]
    exact Finset.card_le_univ _
  have hlen : W.length = 4 := by omega
  obtain ⟨a,b,t,z,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    List.nodup_nil, and_true] at hW
  obtain ⟨⟨hab,hat,haz⟩,⟨hbt,hbz⟩,htz,_⟩ := hW
  have rank2 (Y : Finset Leaf) (hY : Y.card = 2) :
      Maximizing Y ↔ Linked R Y {a, b} := by
    simpa [hY, List.toFinset_cons] using hrep Y
  have rank3 (Y : Finset Leaf) (hY : Y.card = 3) :
      Maximizing Y ↔ Linked R Y {a,b,t} := by
    simpa [hY, List.toFinset_cons] using hrep Y
  have hcross : group a ≠ group b :=
    (max_pair a b hab).mp ((rank2 {a, b} (Finset.card_pair hab)).mpr (trivial_link R {a, b}))
  by_cases hazg : group a = group z
  · exact obstruction R hab hat haz hbt hbz htz hazg rank2 rank3
  · have hbzg : group b = group z := by
      cases ha : group a <;> cases hb : group b <;> cases hz : group z <;> simp_all
    exact obstruction R (Ne.symm hab) hbt hbz hat haz htz hbzg
      (fun A hA => by rw [Finset.pair_comm]; exact rank2 A hA)
      (fun A hA => by rw [Finset.insert_comm b a]; exact rank3 A hA)

-- The published definition expressed using the actual endpoint bijection.
def claim : Prop := ∃ (R : Leaf → Leaf → Prop) (W : List Leaf), W.Nodup ∧
  ∀ Y : Finset Leaf, Maximizing Y ↔ Y.card ≤ W.length ∧
    ∃ f : {b // b ∈ (W.take Y.card).toFinset} ≃ {a // a ∈ Y},
      ∃ p : {b // b ∈ (W.take Y.card).toFinset} → List Leaf,
        (∀ b, Path R (f b).val b.val (p b)) ∧
        (∀ b c, b ≠ c → ∀ v ∈ p b, v ∉ p c)

theorem result : ¬ claim := by
  rintro ⟨R, W, hW, hrep⟩
  apply obstruction_for_order R W hW
  intro Y
  rw [linked_iff_bijection]
  exact hrep Y

end D5.S0.Certificates.Combinatorics.GrinbergLiberStrictLinkingRefutation
