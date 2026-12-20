/- GID: D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.Digraph.Basic, mathlib/module/Mathlib.Order.RelIso.Basic]
   utility: none
   digest: Induced oriented copies and incident transversals in layered hosts. -/

import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# Layered oriented incidence

Dovzhenok–Lukashenko–Mikhalev–Filiuta, arXiv:2609.24707v1, §7.
The triangle case is also covered by Dovzhenok–Lukashenko–Filiuta,
arXiv:2512.05487v2, Theorem 6. The construction uses induced vertex sets
and a complete cyclic wrap from the last layer to the first.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity

open Function
open scoped BigOperators

/-- A simple oriented graph: a digraph with asymmetric adjacency. -/
structure OrientedGraph (V : Type*) extends Digraph V where
  asymm : Std.Asymm Adj

/-- An induced copy is a vertex set with an isomorphism of adjacency relations. -/
def InducedCopies {P V : Type*} (F : OrientedGraph P) (G : OrientedGraph V) :=
  {s : Finset V // Nonempty (F.Adj ≃r (fun a b : (s : Set V) => G.Adj a.val b.val))}

/-- Each incident induced vertex set contributes once. -/
noncomputable def copyDegree {P V : Type*} [Finite V]
    (F : OrientedGraph P) (G : OrientedGraph V) (v : V) : ℕ :=
  Nat.card {s : InducedCopies F G // v ∈ s.val}

section Layers

variable {n : ℕ}

/-- The forward step of a path, with an additional wrap for a directed cycle. -/
private def step (cycle : Bool) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ (cycle = true ∧ i.val + 1 = n ∧ j.val = 0)

private theorem step_asymm (hn : 3 ≤ n) (cycle : Bool) : Std.Asymm (@step n cycle) := by
  constructor
  intro i j hij hji
  unfold step at hij hji
  omega

/-- The consistently directed path or cycle of order n. -/
def pattern (hn : 3 ≤ n) (cycle : Bool) : OrientedGraph (Fin n) where
  Adj := step cycle
  asymm := step_asymm hn cycle

abbrev Vertex (w : Fin n → ℕ) := Σ i : Fin n, Fin (w i)

/-- A Boolean matrix for each pair of consecutive layers. -/
abbrev Transition (w : Fin n → ℕ) :=
  ∀ (i j : Fin n), i.val + 1 = j.val → Matrix (Fin (w i)) (Fin (w j)) Bool

variable {w : Fin n → ℕ}

/-- Forward arcs governed by the transition matrices, and complete cyclic wrap. -/
private def layeredAdj (M : Transition w) (cycle : Bool) (a b : Vertex w) : Prop :=
  (∃ h : a.1.val + 1 = b.1.val, M a.1 b.1 h a.2 b.2 = true) ∨
    (cycle = true ∧ a.1.val + 1 = n ∧ b.1.val = 0)

private theorem layeredAdj_step (M : Transition w) (cycle : Bool) {a b : Vertex w}
    (h : layeredAdj M cycle a b) : step cycle a.1 b.1 := by
  rcases h with ⟨h, _⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-- The actual finite oriented host on the disjoint union of layers. -/
def host (hn : 3 ≤ n) (M : Transition w) (cycle : Bool) : OrientedGraph (Vertex w) where
  Adj := layeredAdj M cycle
  asymm := by
    constructor
    intro a b hab hba
    have h₁ := layeredAdj_step M cycle hab
    have h₂ := layeredAdj_step M cycle hba
    unfold step at h₁ h₂
    omega

/-- A choice of one vertex from each layer, with every forward arc present. -/
def Transversal (M : Transition w) :=
  {x : ∀ i : Fin n, Fin (w i) //
    ∀ (i j : Fin n) (h : i.val + 1 = j.val), M i j h (x i) (x j) = true}

private def vertexOf (x : ∀ i : Fin n, Fin (w i)) (i : Fin n) : Vertex w :=
  ⟨i, x i⟩

private theorem vertexOf_injective (x : ∀ i : Fin n, Fin (w i)) : Injective (vertexOf x) :=
  fun _ _ h => congrArg Sigma.fst h

/-- The actual vertex set selected by a tuple. -/
private def selected (x : ∀ i : Fin n, Fin (w i)) : Finset (Vertex w) :=
  Finset.univ.image (vertexOf x)

private theorem mem_selected_iff (x : ∀ i : Fin n, Fin (w i)) (v : Vertex w) :
    v ∈ selected x ↔ vertexOf x v.1 = v := by
  simp only [selected, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have he : i = v.1 := congrArg Sigma.fst hi
    subst i
    exact hi
  · exact fun h => ⟨v.1, h⟩

private theorem selected_injective : Injective (@selected n w) := by
  intro x y h
  funext i
  have hm : vertexOf x i ∈ selected y := by
    rw [← h, mem_selected_iff]
    rfl
  have he := (mem_selected_iff y (vertexOf x i)).mp hm
  change (⟨i, y i⟩ : Vertex w) = ⟨i, x i⟩ at he
  exact (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm

private theorem path_map_identity (hn : 3 ≤ n) (f : Fin n → Fin n)
    (h : ∀ i j, step false i j → step false (f i) (f j)) : ∀ i, f i = i := by
  let z : Fin n := ⟨0, by omega⟩
  have hval : ∀ k (hk : k < n), (f ⟨k, hk⟩).val = (f z).val + k := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hs := h ⟨k, hk'⟩ ⟨k+1, hk⟩ (Or.inl rfl)
      simp [step] at hs
      have he := ih hk'
      omega
  have hlast := hval (n-1) (by omega)
  have hbound := (f ⟨n-1, by omega⟩).isLt
  have hz : (f z).val = 0 := by omega
  intro i
  apply Fin.ext
  have he := hval i.val i.isLt
  change (f i).val = (f z).val + i.val at he
  omega

private theorem cycle_step_exists (i : Fin n) : ∃ j, step true i j := by
  by_cases h : i.val + 1 < n
  · exact ⟨⟨i.val + 1, h⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inr ⟨rfl, by omega, rfl⟩⟩

private theorem step_unique {cycle : Bool} {i j k : Fin n}
    (hij : step cycle i j) (hik : step cycle i k) : j = k := by
  apply Fin.ext
  unfold step at hij hik
  omega

private theorem cycle_map_surjective (hn : 3 ≤ n) (f : Fin n → Fin n)
    (h : ∀ i j, step true i j → step true (f i) (f j)) : Surjective f := by
  have next (a : Fin n) : ∃ b, step true (f a) (f b) := by
    obtain ⟨b, hb⟩ := cycle_step_exists a
    exact ⟨b, h a b hb⟩
  have reachLast : ∀ d (a : Fin n), (f a).val + d + 1 = n →
      ∃ b, (f b).val + 1 = n := by
    intro d
    induction d with
    | zero => intro a ha; exact ⟨a, by omega⟩
    | succ d ih =>
      intro a ha
      obtain ⟨b, hb⟩ := next a
      unfold step at hb
      apply ih b
      omega
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := reachLast (n - ((f z).val + 1)) z (by have := (f z).isLt; omega)
  obtain ⟨b, hb⟩ := next a
  have hz : (f b).val = 0 := by
    unfold step at hb
    have := (f b).isLt
    omega
  have reach : ∀ k, k < n → ∃ a, (f a).val = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨b, hz⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha⟩ := ih (by omega)
      obtain ⟨c, hc⟩ := next a
      unfold step at hc
      exact ⟨c, by omega⟩
  intro i
  obtain ⟨a, ha⟩ := reach i.val i.isLt
  exact ⟨a, Fin.ext ha⟩

/-- Every layer map of a full pattern copy is bijective. -/
private theorem layer_map_bijective (hn : 3 ≤ n) (cycle : Bool) (f : Fin n → Fin n)
    (h : ∀ i j, step cycle i j → step cycle (f i) (f j)) : Bijective f := by
  cases cycle
  · have he := path_map_identity hn f h
    exact ⟨fun a b hab => by simpa only [he a, he b] using hab, fun i => ⟨i, he i⟩⟩
  · exact Finite.surjective_iff_bijective.mp (cycle_map_surjective hn f h)

private theorem layer_map_reflects (hn : 3 ≤ n) (cycle : Bool) (f : Fin n → Fin n)
    (h : ∀ i j, step cycle i j → step cycle (f i) (f j))
    (hf : Injective f) {a b : Fin n} (hab : step cycle (f a) (f b)) :
    step cycle a b := by
  cases cycle
  · have he := path_map_identity hn f h
    simpa only [he a, he b] using hab
  · obtain ⟨c, hc⟩ := cycle_step_exists a
    have hcb := hf (step_unique (h a c hc) hab)
    simpa only [hcb] using hc

/-- Every valid transversal induces the requested pattern, including all nonarcs. -/
private noncomputable def transversalCopy (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (x : Transversal M) : InducedCopies (pattern hn cycle) (host hn M cycle) := by
  refine ⟨selected x.val, ⟨?_⟩⟩
  let g : Fin n → (selected x.val : Set (Vertex w)) := fun i =>
    ⟨vertexOf x.val i, (mem_selected_iff x.val _).mpr rfl⟩
  have hg : Bijective g := by
    constructor
    · intro i j h
      exact vertexOf_injective x.val (congrArg Subtype.val h)
    · intro v
      exact ⟨v.val.1, Subtype.ext ((mem_selected_iff x.val v.val).mp v.property)⟩
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  intro i j
  change layeredAdj M cycle (vertexOf x.val i) (vertexOf x.val j) ↔ step cycle i j
  constructor
  · exact layeredAdj_step M cycle
  · rintro (h | h)
    · exact Or.inl ⟨h, x.property i j h⟩
    · exact Or.inr h

private theorem transversalCopy_bijective (hn : 3 ≤ n) (M : Transition w) (cycle : Bool) :
    Bijective (transversalCopy hn M cycle) := by
  constructor
  · intro x y h
    exact Subtype.ext (selected_injective (congrArg Subtype.val h))
  · intro s
    obtain ⟨e⟩ := s.property
    let f : Fin n → Fin n := fun i => (e i).val.1
    have hf (i j : Fin n) (h : step cycle i j) : step cycle (f i) (f j) :=
      layeredAdj_step M cycle (e.map_rel_iff.mpr h)
    let p := Equiv.ofBijective f (layer_map_bijective hn cycle f hf)
    let g := p.symm.trans e.toEquiv
    have hg (i : Fin n) : (g i).val.1 = i := by
      exact p.apply_symm_apply i
    let x (i : Fin n) : Fin (w i) := cast (congrArg (fun l => Fin (w l)) (hg i)) (g i).val.2
    have hx (i : Fin n) : vertexOf x i = (g i).val := by
      apply Sigma.ext (hg i).symm
      exact (heq_of_eq (rfl : x i = x i)).trans (cast_heq _ _)
    have hvalid (i j : Fin n) (h : i.val + 1 = j.val) : M i j h (x i) (x j) = true := by
      have hstep : step cycle (p.symm i) (p.symm j) := by
        apply layer_map_reflects hn cycle f hf p.injective
        change step cycle (p (p.symm i)) (p (p.symm j))
        rw [p.apply_symm_apply, p.apply_symm_apply]
        exact Or.inl h
      have hadj : layeredAdj M cycle (g i).val (g j).val := e.map_rel_iff.mpr hstep
      rw [← hx i, ← hx j] at hadj
      rcases hadj with ⟨h', hm⟩ | hw
      · exact hm
      · change cycle = true ∧ i.val + 1 = n ∧ j.val = 0 at hw
        have := j.isLt
        omega
    refine ⟨⟨x, hvalid⟩, Subtype.ext ?_⟩
    change selected x = s.val
    ext v
    constructor
    · intro hv
      rw [mem_selected_iff] at hv
      rw [← hv, hx]
      exact (g v.1).property
    · intro hv
      obtain ⟨i, hi⟩ := g.surjective ⟨v, hv⟩
      have hv' : (g i).val = v := congrArg Subtype.val hi
      rw [mem_selected_iff]
      have hi' : i = v.1 := (hg i).symm.trans (congrArg Sigma.fst hv')
      subst i
      exact (hx v.1).trans hv'

/-- Bijection from valid transversals to induced copies as vertex sets. -/
private noncomputable def transversalEquiv (hn : 3 ≤ n) (M : Transition w) (cycle : Bool) :
    Transversal M ≃ InducedCopies (pattern hn cycle) (host hn M cycle) :=
  Equiv.ofBijective (transversalCopy hn M cycle) (transversalCopy_bijective hn M cycle)

private theorem transversalEquiv_apply (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (x : Transversal M) : (transversalEquiv hn M cycle x).val = selected x.val := rfl

/-- Restriction of the copy equivalence to sets containing a fixed host vertex. -/
noncomputable def incidentEquiv (hn : 3 ≤ n) (M : Transition w) (cycle : Bool)
    (i : Fin n) (a : Fin (w i)) :
    {x : Transversal M // x.val i = a} ≃
    {s : InducedCopies (pattern hn cycle) (host hn M cycle) // (⟨i, a⟩ : Vertex w) ∈ s.val} :=
  (transversalEquiv hn M cycle).subtypeEquiv (by
    intro x
    rw [transversalEquiv_apply, mem_selected_iff]
    change x.val i = a ↔ (⟨i, x.val i⟩ : Vertex w) = ⟨i, a⟩
    simp)

end Layers

end D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
