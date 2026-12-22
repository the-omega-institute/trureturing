/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSplit
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSplit.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Splitting Combinatorial Planar Maps Along a Facial Chord

Proves the pure-combinatorial chord-splitting theorem for `2`-vertex-connected planar maps
(`SimpleGraph.PlanarMap.splitAlongChord`) and its immediate consequence that crossing diagonals of
a face of length at least `4` cannot both be edges (`SimpleGraph.PlanarMap.not_adj_of_face_quad`).

Given a `2`-connected planar map `M : PlanarMap G` and an internal chord `e` whose endpoints lie on
a face `F` (witnessed by darts `b_u, b_w` in `F` with `b_u.fst = e.fst`, `b_w.fst = e.snd`, and
neither `e` nor `e.symm` in `F`), the proof:

1. Doubles the chord `e` into a digon `{d₂, d₁'}` on `G.Dart ⊕ Bool` with Euler characteristic `2`.
2. Smooths the two endpoints via transpositions `swap bu d₂` and `swap bw d₁'`, raising
   `dartEulerChar` to `4` while keeping the group `H₃ = ⟨ρ₃, α₁⟩` to at most `2` orbits.
3. Deduces an exact `2`-orbit partition `O₁ ⊔ O₂` of Euler characteristic `2 + 2`, inducing
   `2`-connected planar maps on `V₁, V₂` with `V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = {e.fst, e.snd}`,
   `b_u.snd ∈ V₁ \ V₂`, `b_w.snd ∈ V₂ \ V₁`, and identical preservation of all non-outer faces.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 1. Dart Inclusion and Two-Cut Connectivity Preservation -/

section SplitHelpers

variable {V : Type*}

/-- Canonical inclusion of darts of an induced subgraph `G.induce S` into `G.Dart`. -/
def dartIncl (G : SimpleGraph V) (S : Set V) (d : (G.induce S).Dart) : G.Dart :=
  ⟨(d.fst.1, d.snd.1), d.adj⟩

@[simp]
theorem dartIncl_symm (G : SimpleGraph V) (S : Set V) (d : (G.induce S).Dart) :
    (dartIncl G S d).symm = dartIncl G S d.symm := rfl

theorem dartIncl_injective (G : SimpleGraph V) (S : Set V) :
    Function.Injective (dartIncl G S) := fun d₁ d₂ h ↦ by
  apply Dart.ext
  exact Prod.ext
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.fst) h))
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h))

/-- Helper: given a `G`-walk starting outside `V₁` and ending in `V₁` while avoiding `z`, find the
first entry vertex `t ∈ V₁` (which must lie in `V₁ ∩ V₂ = {u, w}`) and a shorter suffix walk from
`t` to the target. -/
private theorem exists_first_entry_walk {G : SimpleGraph V} {V₁ V₂ : Set V} {u w z : V}
    (hinter : V₁ ∩ V₂ = {u, w})
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    {a b : V} (ha : a ∉ V₁) (hb : b ∈ V₁) (p : G.Walk a b) (hz : ∀ v ∈ p.support, v ≠ z) :
    ∃ t : V, t ∈ V₁ ∧ ∃ q : G.Walk t b,
      (t = u ∨ t = w) ∧ q.length < p.length ∧ ∀ v ∈ q.support, v ≠ z := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons x y c hxy rest ih =>
    by_cases hy : y ∈ V₁
    · have hyV₂ : y ∈ V₂ := by
        rcases hadj_sub hxy with ⟨hx1, _⟩ | ⟨_, hy2⟩
        · exact (ha hx1).elim
        · exact hy2
      have hyuw : y = u ∨ y = w := by
        have hmem : y ∈ ({u, w} : Set V) := hinter ▸ ⟨hy, hyV₂⟩
        simpa using hmem
      refine ⟨y, hy, rest, hyuw, by simp, fun v hv ↦ hz v (List.mem_cons_of_mem _ hv)⟩
    · obtain ⟨t, ht, q, htuw, hlen, hqz⟩ :=
        ih hy hb (fun v hv ↦ hz v (List.mem_cons_of_mem _ hv))
      exact ⟨t, ht, q, htuw, by simp; omega, hqz⟩

/-- Deleting the exterior side of a `2`-cut `{u, w}` spanning an edge `G.Adj u w` preserves
`2`-vertex-connectivity whenever the kept side has at least `3` vertices. -/
theorem isVertexConnected_two_of_two_cut [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {V₁ V₂ : Set V} {u w : V}
    (hinter : V₁ ∩ V₂ = {u, w}) (huw : G.Adj u w)
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (hcard : 3 ≤ Nat.card V₁) :
    (G.induce V₁).IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  classical
  rw [isVertexConnected_two_iff_card]
  refine ⟨by rwa [← Nat.card_eq_fintype_card], fun z ↦ ?_⟩
  have hGz := ((isVertexConnected_two_iff_card G).mp hG).2 z.1
  have hne : Nonempty (({z}ᶜ : Set V₁) : Set V₁) := by
    have hcard' : 3 ≤ Fintype.card V₁ := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) z
    exact ⟨⟨x, hx⟩⟩
  refine (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, hne⟩
  have haz : a.1 ≠ z.1 := fun h ↦ ha (Subtype.ext h)
  have hbz : b.1 ≠ z.1 := fun h ↦ hb (Subtype.ext h)
  obtain ⟨p⟩ := hGz.preconnected ⟨a.1, haz⟩ ⟨b.1, hbz⟩
  let φ : G.induce ({z.1}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hpz : ∀ v ∈ (p.map φ).support, v ≠ z.1 := by
    intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨y, _, rfl⟩ := hv
    exact y.2
  suffices hmain : ∀ (n : ℕ) (v : V) (hv : v ∈ V₁) (hx : (⟨v, hv⟩ : V₁) ≠ z) (q : G.Walk v b.1),
      q.length ≤ n → (∀ s ∈ q.support, s ≠ z.1) →
      ((G.induce V₁).induce ({z}ᶜ : Set V₁)).Reachable ⟨⟨v, hv⟩, hx⟩ ⟨b, hb⟩ from
    hmain (p.map φ).length a.1 a.2 ha (p.map φ) le_rfl hpz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hx q hlen hqz
    cases q with
    | nil =>
      have hxb : (⟨⟨b.1, hv⟩, hx⟩ : ({z}ᶜ : Set V₁)) = ⟨b, hb⟩ := Subtype.ext (Subtype.ext rfl)
      rw [hxb]
    | @cons _ y _ hxy rest =>
      have hyz : y ≠ z.1 := hqz y (by simp)
      by_cases hy : y ∈ V₁
      · have hyne : (⟨y, hy⟩ : V₁) ≠ z := fun h ↦ hyz (congrArg Subtype.val h)
        have hstep : ((G.induce V₁).induce ({z}ᶜ : Set V₁)).Adj
            ⟨⟨v, hv⟩, hx⟩ ⟨⟨y, hy⟩, hyne⟩ := hxy
        exact (Adj.reachable hstep).trans
          (ih rest.length (by simp at hlen; omega) y hy hyne rest le_rfl
            (fun s hs ↦ hqz s (List.mem_cons_of_mem _ hs)))
      · have hxuw : v = u ∨ v = w := by
          have hxV₂ : v ∈ V₂ := by
            rcases hadj_sub hxy with ⟨_, hy1⟩ | ⟨hx2, _⟩
            · exact (hy hy1).elim
            · exact hx2
          have hmem : v ∈ ({u, w} : Set V) := hinter ▸ ⟨hv, hxV₂⟩
          simpa using hmem
        obtain ⟨t, ht, q₂, htuw, hq₂len, hq₂z⟩ :=
          exists_first_entry_walk hinter hadj_sub hy b.2 rest
            (fun s hs ↦ hqz s (List.mem_cons_of_mem _ hs))
        have htz : t ≠ z.1 := hq₂z t (Walk.start_mem_support q₂)
        have htne : (⟨t, ht⟩ : V₁) ≠ z := fun h ↦ htz (congrArg Subtype.val h)
        have hrec := ih q₂.length (by simp at hlen; omega) t ht htne q₂ le_rfl hq₂z
        by_cases hxt : v = t
        · have heq : (⟨⟨v, hv⟩, hx⟩ : ({z}ᶜ : Set V₁)) = ⟨⟨t, ht⟩, htne⟩ :=
            Subtype.ext (Subtype.ext hxt)
          rwa [heq]
        · have hadj_xt : G.Adj v t := by
            rcases hxuw with h1 | h1 <;> rcases htuw with h2 | h2
            · exact (hxt (h1.trans h2.symm)).elim
            · exact h1 ▸ h2 ▸ huw
            · exact h1 ▸ h2 ▸ huw.symm
            · exact (hxt (h1.trans h2.symm)).elim
          exact (Adj.reachable (show ((G.induce V₁).induce ({z}ᶜ : Set V₁)).Adj
            ⟨⟨v, hv⟩, hx⟩ ⟨⟨t, ht⟩, htne⟩ from hadj_xt)).trans hrec

/-- Splitting a cycle of `σ` by a transposition `Equiv.swap a b` sends every point of that cycle
into either the new cycle of `a` or the new cycle of `b`. -/
theorem sameCycle_swap_mul_or_of_sameCycle {α : Type*} [DecidableEq α] {σ : Perm α} {a b x : α}
    (h : σ.SameCycle x a) :
    (Equiv.swap a b * σ).SameCycle x a ∨ (Equiv.swap a b * σ).SameCycle x b := by
  have h' : (Equiv.swap a b * (Equiv.swap a b * σ)).SameCycle x a := by
    rwa [Equiv.swap_mul_self_mul]
  rcases h'.sameCycle_or_of_swap_mul with hxa | ⟨hx, _⟩
  · exact Or.inl hxa
  · exact hx

end SplitHelpers

/-! ### 2. Doubled-Chord Permutation Algebra and Exact Two-Orbit Decomposition -/

section SplitAlgebra

variable {V : Type*}

/-- Doubled-edge rotation permutation `ρ₁ = swap d₂' d₁' * ρ₀ * swap d₁ d₂` on `G.Dart ⊕ Bool`,
where `d₁ = inl e`, `d₁' = inl e.symm`, `d₂ = inr false`, `d₂' = inr true`. -/
def splitRho1 {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (e : G.Dart) :
    Perm (G.Dart ⊕ Bool) :=
  Equiv.swap (Sum.inr true) (Sum.inl e.symm) * (M.rot.sumCongr 1) *
    Equiv.swap (Sum.inl e) (Sum.inr false)

/-- Vertex-smoothed rotation `ρ₂ = swap bu d₂ * ρ₁` at `u = e.fst`. -/
def splitRho2 {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (b_u e : G.Dart) :
    Perm (G.Dart ⊕ Bool) :=
  Equiv.swap (Sum.inl b_u) (Sum.inr false) * splitRho1 M e

/-- Doubly vertex-smoothed rotation `ρ₃ = swap bw d₁' * ρ₂` at `w = e.snd`. -/
def splitRho3 {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (b_u b_w e : G.Dart) :
    Perm (G.Dart ⊕ Bool) :=
  Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * splitRho2 M b_u e

/-- Tail vertex of an element of `G.Dart ⊕ Bool` relative to the doubled chord `e`. -/
def splitFst {G : SimpleGraph V} (e : G.Dart) : G.Dart ⊕ Bool → V
  | Sum.inl d => d.fst
  | Sum.inr false => e.fst
  | Sum.inr true => e.snd

theorem splitRho1_def {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (e : G.Dart) :
    splitRho1 M e = Equiv.swap (Sum.inr true) (Sum.inl e.symm) * (M.rot.sumCongr 1) *
      Equiv.swap (Sum.inl e) (Sum.inr false) := rfl

theorem splitRho2_def {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (b_u e : G.Dart) :
    splitRho2 M b_u e = Equiv.swap (Sum.inl b_u) (Sum.inr false) * splitRho1 M e := rfl

theorem splitRho3_def {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    (b_u b_w e : G.Dart) :
    splitRho3 M b_u b_w e = Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * splitRho2 M b_u e := rfl

theorem splitRho1_fst {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (e : G.Dart)
    (x : G.Dart ⊕ Bool) : splitFst e (splitRho1 M e x) = splitFst e x := by
  have hene : e.fst ≠ e.snd := e.adj.ne
  rcases x with d | b
  · by_cases hde : d = e
    · subst hde
      simp only [splitRho1, Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply,
        Sum.map_inr, Perm.one_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
    · simp only [splitRho1, Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hde (Sum.inl.inj h)) Sum.inl_ne_inr]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      by_cases hr : M.rot d = e.symm
      · rw [hr, Equiv.swap_apply_right]
        change e.snd = d.fst
        have hf := congrArg (fun a : G.Dart ↦ a.fst) hr
        rw [M.rot_fst] at hf; exact hf.symm
      · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hr (Sum.inl.inj h))]
        exact M.rot_fst d
  · cases b
    · simp only [splitRho1, Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.sumCongr_apply,
        Sum.map_inl]
      have hne : M.rot e ≠ e.symm := fun h ↦
        hene (by have hf := congrArg (fun a : G.Dart ↦ a.fst) h; rwa [M.rot_fst] at hf)
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne (Sum.inl.inj h))]
      exact M.rot_fst e
    · simp only [splitRho1, Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp)]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply, Equiv.swap_apply_left]
      rfl

theorem splitRho1_apply_d1 {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (e : G.Dart) :
    splitRho1 M e (Sum.inl e) = Sum.inr false := by
  simp only [splitRho1, Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply,
    Sum.map_inr, Perm.one_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]

theorem splitRho1_apply_d2' {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    (e : G.Dart) : splitRho1 M e (Sum.inr true) = Sum.inl e.symm := by
  simp only [splitRho1, Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp)]
  simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply, Equiv.swap_apply_left]

/-- Crucial algebraic identity for the doubled-chord face permutation:
`ρ₁ * α₁ = swap d₂ d₁' * (τ * φ₀ * τ)` where `τ = swap d₁' d₂'`. -/
theorem splitRho1_mul_symm {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (e : G.Dart) :
    let τ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inl e.symm) (Sum.inr true)
    splitRho1 M e * addEdgeSumSymm G =
      Equiv.swap (Sum.inr false) (Sum.inl e.symm) * (τ * (M.facePerm.sumCongr 1) * τ) := by
  intro τ
  apply Equiv.ext; intro x
  rcases x with d | b
  · by_cases hds : d = e.symm
    · subst hds
      rw [addEdgeSumSymm_def]
      simp only [splitRho1, τ, Perm.mul_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, dartSymmPerm_apply, Dart.symm_symm]
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, Equiv.swap_apply_left]
      simp only [Sum.map_inr, Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (a := Sum.inr true) (by simp) (by simp)]
    · have hds' : d.symm ≠ e := fun h ↦ hds (by simpa using congrArg Dart.symm h)
      rw [addEdgeSumSymm_def]
      simp only [splitRho1, τ, Perm.mul_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, dartSymmPerm_apply]
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hds' (Sum.inl.inj h)) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hds (Sum.inl.inj h)) Sum.inl_ne_inr]
      simp only [Sum.map_inl, PlanarMap.facePerm_apply]
      by_cases hfe : M.rot d.symm = e.symm
      · rw [hfe, Equiv.swap_apply_right, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hfe (Sum.inl.inj h)),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hfe (Sum.inl.inj h)) Sum.inl_ne_inr,
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hfe (Sum.inl.inj h))]
  · cases b
    · rw [addEdgeSumSymm_def]
      simp only [splitRho1, τ, Perm.mul_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inr, Perm.one_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp),
        Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
      simp only [Sum.map_inr, Perm.one_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
        Equiv.swap_apply_left]
    · rw [addEdgeSumSymm_def]
      simp only [splitRho1, τ, Perm.mul_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inr, Perm.one_apply, Equiv.swap_apply_right]
      have hne : M.rot e ≠ e.symm := fun h ↦
        e.adj.ne (by have hf := congrArg (fun a : G.Dart ↦ a.fst) h; rwa [M.rot_fst] at hf)
      simp only [Sum.map_inl, PlanarMap.facePerm_apply, Dart.symm_symm]
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne (Sum.inl.inj h)),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (Sum.inl.inj h)) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne (Sum.inl.inj h))]

/-- `splitRho1 M e` is transitive on all elements of `G.Dart ⊕ Bool` sharing the same `splitFst`. -/
theorem splitRho1_sameCycle_of_fst_eq [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) (e : G.Dart) (x y : G.Dart ⊕ Bool) (hfst : splitFst e x = splitFst e y) :
    (splitRho1 M e).SameCycle x y := by
  let _ : Finite G.Dart := M.finite_dart
  set σ₀ : Perm (G.Dart ⊕ Bool) := M.rot.sumCongr 1
  set σ₁ : Perm (G.Dart ⊕ Bool) := σ₀ * Equiv.swap (Sum.inl e) (Sum.inr false)
  have hσ₁_eq : σ₁ = Equiv.swap (Sum.inl (M.rot e)) (Sum.inr false) * σ₀ := by
    apply Equiv.ext; intro z
    simp only [σ₁, Perm.mul_apply]
    by_cases h1 : z = Sum.inl e
    · subst h1
      simp only [Equiv.swap_apply_left, σ₀, Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
        Sum.map_inl]
    · by_cases h2 : z = Sum.inr false
      · subst h2
        simp only [Equiv.swap_apply_right, σ₀, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Perm.one_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h3 : σ₀ z ≠ Sum.inl (M.rot e) := fun hz ↦ h1 (σ₀.injective hz)
        have h4 : σ₀ z ≠ Sum.inr false := fun hz ↦ h2 (σ₀.injective hz)
        rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hσ₁_sc : σ₁.SameCycle (Sum.inl (M.rot e)) (Sum.inr false) := by
    rw [hσ₁_eq]
    exact TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ₀.injective.mem_periodicPts _) (not_sameCycle_sumCongr_inl_inr M.rot 1 (M.rot e) false)
  have hσ₁_not : ¬ σ₁.SameCycle (Sum.inr true) (Sum.inl e.symm) := by
    rw [hσ₁_eq]
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨ht, _⟩
    · exact not_sameCycle_sumCongr_inl_inr M.rot 1 e.symm true h0.symm
    · rcases ht with hta | htb
      · exact not_sameCycle_sumCongr_inl_inr M.rot 1 (M.rot e) true hta.symm
      · obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp htb; simp at hk
  have hρ₁_sc : (splitRho1 M e).SameCycle (Sum.inr true) (Sum.inl e.symm) := by
    rw [show splitRho1 M e = Equiv.swap (Sum.inr true) (Sum.inl e.symm) * σ₁ by
      simp [splitRho1, σ₁, σ₀, mul_assoc]]
    exact TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ₁.injective.mem_periodicPts _) hσ₁_not
  have hρ₁_of_σ₀ : ∀ a b, σ₀.SameCycle a b → (splitRho1 M e).SameCycle a b := fun a b hab ↦ by
    rw [show splitRho1 M e = Equiv.swap (Sum.inr true) (Sum.inl e.symm) * σ₁ by
      simp [splitRho1, σ₁, σ₀, mul_assoc]]
    refine hρ₁_sc.swap_mul_of_sameCycle ?_
    rw [hσ₁_eq]
    exact (hσ₁_eq ▸ hσ₁_sc).swap_mul_of_sameCycle hab
  have hto : ∀ z : G.Dart ⊕ Bool, ∃ d : G.Dart, d.fst = splitFst e z ∧
      (splitRho1 M e).SameCycle z (Sum.inl d) := by
    rintro (d | b)
    · exact ⟨d, rfl, SameCycle.refl _ _⟩
    · cases b
      · exact ⟨e, rfl, (SameCycle.symm ⟨1, by rw [zpow_one]; exact splitRho1_apply_d1 M e⟩)⟩
      · exact ⟨e.symm, rfl, ⟨1, by rw [zpow_one]; exact splitRho1_apply_d2' M e⟩⟩
  obtain ⟨da, hda, hxa⟩ := hto x
  obtain ⟨db, hdb, hyb⟩ := hto y
  exact hxa.trans ((hρ₁_of_σ₀ _ _ (sameCycle_sumCongr_inl.mpr
    (M.sameCycle_of_fst_eq da db (hda.trans (hfst.trans hdb.symm))))).trans hyb.symm)

theorem splitRho1_orbitCount [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) (e : G.Dart) :
    TauCeti.orbitCount (splitRho1 M e) = TauCeti.orbitCount M.rot := by
  let _ : Finite G.Dart := M.finite_dart
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  set σ₀ : Perm (G.Dart ⊕ Bool) := M.rot.sumCongr 1
  set σ₁ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inl (M.rot e)) (Sum.inr false) * σ₀
  have hσ₁_eq : σ₀ * Equiv.swap (Sum.inl e) (Sum.inr false) = σ₁ := by
    apply Equiv.ext; intro z
    simp only [σ₁, Perm.mul_apply]
    by_cases h1 : z = Sum.inl e
    · subst h1
      simp only [Equiv.swap_apply_left, σ₀, Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
        Sum.map_inl]
    · by_cases h2 : z = Sum.inr false
      · subst h2
        simp only [Equiv.swap_apply_right, σ₀, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Perm.one_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h3 : σ₀ z ≠ Sum.inl (M.rot e) := fun hz ↦ h1 (σ₀.injective hz)
        have h4 : σ₀ z ≠ Sum.inr false := fun hz ↦ h2 (σ₀.injective hz)
        rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hσ₀ : TauCeti.orbitCount σ₀ = TauCeti.orbitCount M.rot + 2 := by
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool]
  have hσ₁ : TauCeti.orbitCount σ₁ + 1 = TauCeti.orbitCount σ₀ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_sumCongr_inl_inr M.rot 1 (M.rot e) false)
  have hσ₂_not : ¬ σ₁.SameCycle (Sum.inr true) (Sum.inl e.symm) := by
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨ht, _⟩
    · exact not_sameCycle_sumCongr_inl_inr M.rot 1 e.symm true h0.symm
    · rcases ht with hta | htb
      · exact not_sameCycle_sumCongr_inl_inr M.rot 1 (M.rot e) true hta.symm
      · obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp htb; simp at hk
  have hρ₁ : TauCeti.orbitCount (splitRho1 M e) + 1 = TauCeti.orbitCount σ₁ := by
    rw [show splitRho1 M e = Equiv.swap (Sum.inr true) (Sum.inl e.symm) * σ₁ by
      rw [splitRho1, mul_assoc, hσ₁_eq]]
    exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hσ₂_not
  omega

theorem splitFace1_orbitCount [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) (e : G.Dart) :
    TauCeti.orbitCount (splitRho1 M e * addEdgeSumSymm G) = TauCeti.orbitCount M.facePerm + 1 := by
  let _ : Finite G.Dart := M.finite_dart
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [splitRho1_mul_symm]
  set τ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inl e.symm) (Sum.inr true)
  set ψ : Perm (G.Dart ⊕ Bool) := τ * (M.facePerm.sumCongr 1) * τ
  have hψ_conj : ψ = τ.permCongr (M.facePerm.sumCongr 1) := by
    apply Equiv.ext; intro x
    simp only [ψ, Perm.mul_apply, Equiv.permCongr_apply, τ, Equiv.symm_swap]
  have hψ_orb : TauCeti.orbitCount ψ = TauCeti.orbitCount M.facePerm + 2 := by
    rw [hψ_conj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, TauCeti.orbitCount_one, hbool]
  have hψ_fix : ψ (Sum.inr false) = Sum.inr false := by
    simp only [ψ, Perm.mul_apply, τ]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
  have hnot : ¬ ψ.SameCycle (Sum.inr false) (Sum.inl e.symm) := by
    intro h
    exact Sum.inr_ne_inl (h.eq_of_left hψ_fix)
  have horb := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
  omega

/-- When `G` is connected, the doubled-chord group
`Subgroup.closure {splitRho1 M e, addEdgeSumSymm G}` acts transitively on `G.Dart ⊕ Bool`. -/
theorem isPretransitive_split1 [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (hconn : G.Connected) (M : PlanarMap G) (e : G.Dart) :
    MulAction.IsPretransitive
      (Subgroup.closure ({splitRho1 M e, addEdgeSumSymm G} : Set (Perm (G.Dart ⊕ Bool))))
      (G.Dart ⊕ Bool) := by
  let H := Subgroup.closure ({splitRho1 M e, addEdgeSumSymm G} : Set (Perm (G.Dart ⊕ Bool)))
  have hρ_mem : splitRho1 M e ∈ H := Subgroup.subset_closure (by simp)
  have hα_mem : addEdgeSumSymm G ∈ H := Subgroup.subset_closure (by simp)
  have hsame_fst : ∀ x y : G.Dart ⊕ Bool, splitFst e x = splitFst e y →
      y ∈ MulAction.orbit H x := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := splitRho1_sameCycle_of_fst_eq M e x y hxy
    exact ⟨⟨(splitRho1 M e) ^ k, zpow_mem hρ_mem k⟩, hk⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (da db : G.Dart),
      da.fst = a → db.fst = b →
      (Sum.inl db : G.Dart ⊕ Bool) ∈ MulAction.orbit H (Sum.inl da : G.Dart ⊕ Bool) := by
    intro a b p
    induction p with
    | nil =>
      intro da db ha hb
      exact hsame_fst (Sum.inl da) (Sum.inl db) (ha.trans hb.symm)
    | @cons u v w huv rest ih =>
      intro da db ha hb
      let d_uv : G.Dart := ⟨(u, v), huv⟩
      have h1 : (Sum.inl d_uv : G.Dart ⊕ Bool) ∈ MulAction.orbit H (Sum.inl da) :=
        hsame_fst (Sum.inl da) (Sum.inl d_uv) ha
      have h2 : (Sum.inl d_uv.symm : G.Dart ⊕ Bool) ∈ MulAction.orbit H (Sum.inl d_uv) :=
        ⟨⟨addEdgeSumSymm G, hα_mem⟩, by
          change (G.dartSymmPerm.sumCongr (Equiv.swap false true)) (Sum.inl d_uv) =
            Sum.inl d_uv.symm
          rfl⟩
      have h3 : (Sum.inl db : G.Dart ⊕ Bool) ∈ MulAction.orbit H (Sum.inl d_uv.symm) :=
        ih d_uv.symm db rfl hb
      rcases h1 with ⟨g₁, hg₁⟩
      rcases h2 with ⟨g₂, hg₂⟩
      rcases h3 with ⟨g₃, hg₃⟩
      exact ⟨g₃ * g₂ * g₁, by simp [mul_smul, hg₁, hg₂, hg₃]⟩
  refine ⟨fun x y ↦ ?_⟩
  have hto : ∀ z : G.Dart ⊕ Bool, ∃ d : G.Dart,
      Sum.inl d ∈ MulAction.orbit H z ∧ z ∈ MulAction.orbit H (Sum.inl d) := by
    rintro (d | b)
    · exact ⟨d, MulAction.mem_orbit_self _, MulAction.mem_orbit_self _⟩
    · cases b
      · exact ⟨e, hsame_fst (Sum.inr false) (Sum.inl e) rfl,
          hsame_fst (Sum.inl e) (Sum.inr false) rfl⟩
      · exact ⟨e.symm, hsame_fst (Sum.inr true) (Sum.inl e.symm) rfl,
          hsame_fst (Sum.inl e.symm) (Sum.inr true) rfl⟩
  obtain ⟨da, hxa, _⟩ := hto x
  obtain ⟨db, _, hby⟩ := hto y
  obtain ⟨p⟩ := hconn.preconnected da.fst db.fst
  have hab := hwalk p da db rfl rfl
  rcases hxa with ⟨g₁, hg₁⟩
  rcases hab with ⟨g₂, hg₂⟩
  rcases hby with ⟨g₃, hg₃⟩
  exact ⟨g₃ * g₂ * g₁, by simp [mul_smul, hg₁, hg₂, hg₃]⟩

/-- Computing `φ₃ = ρ₃ * α₁` on the two digon darts `d₁' = inl e.symm` and `d₂ = inr false`. -/
theorem splitFace3_apply_d1' {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    {b_u b_w e : G.Dart} (hbu_ne_bw : b_u ≠ b_w) (hbu_ne_es : b_u ≠ e.symm) :
    (splitRho3 M b_u b_w e * addEdgeSumSymm G) (Sum.inl e.symm) = Sum.inl b_u := by
  have h1 : (splitRho1 M e * addEdgeSumSymm G) (Sum.inl e.symm) = Sum.inr false := by
    rw [splitRho1_mul_symm]
    simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      Perm.one_apply, Equiv.swap_apply_right]
  rw [show splitRho3 M b_u b_w e * addEdgeSumSymm G =
      Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * Equiv.swap (Sum.inl b_u) (Sum.inr false) *
        (splitRho1 M e * addEdgeSumSymm G) by
    simp only [splitRho3, splitRho2, mul_assoc]]
  rw [Perm.mul_apply, Perm.mul_apply, h1, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hbu_ne_bw (Sum.inl.inj h))
      (fun h ↦ hbu_ne_es (Sum.inl.inj h))]

theorem splitFace3_apply_d2 {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    {b_u b_w e : G.Dart} (hbu_ne_es : b_u ≠ e.symm) :
    (splitRho3 M b_u b_w e * addEdgeSumSymm G) (Sum.inr false) = Sum.inl b_w := by
  have h1 : (splitRho1 M e * addEdgeSumSymm G) (Sum.inr false) = Sum.inl e.symm := by
    rw [splitRho1_mul_symm]
    simp only [Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
      Equiv.swap_apply_left]
  rw [show splitRho3 M b_u b_w e * addEdgeSumSymm G =
      Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * Equiv.swap (Sum.inl b_u) (Sum.inr false) *
        (splitRho1 M e * addEdgeSumSymm G) by
    simp only [splitRho3, splitRho2, mul_assoc]]
  rw [Perm.mul_apply, Perm.mul_apply, h1,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hbu_ne_es (Sum.inl.inj h).symm) Sum.inl_ne_inr,
    Equiv.swap_apply_right]

/-- Core orbit and Euler-characteristic decomposition of
`(splitRho3 M b_u b_w e, addEdgeSumSymm G)`:
the generated group `H₃` splits `G.Dart ⊕ Bool` into two orbits `O₁ = orbit H₃ (inl e)` and
`O₂ = O₁ᶜ = orbit H₃ (inr false)`, with `inl b_u ∈ O₁`, `inl b_w ∈ O₂`, and Euler
characteristic `2` on each orbit. -/
theorem split3_orbit_decomposition [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (hconn : G.Connected) (M : PlanarMap G) {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (hnot_es : ¬ M.SameFace b_u e.symm) :
    let ρ₃ := splitRho3 M b_u b_w e
    let α₁ := addEdgeSumSymm G
    let H₃ := Subgroup.closure ({ρ₃, α₁} : Set (Perm (G.Dart ⊕ Bool)))
    (Sum.inr false : G.Dart ⊕ Bool) ∉ MulAction.orbit H₃ (Sum.inl e) ∧
    (Sum.inl b_u : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inl e) ∧
    (Sum.inl b_w : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inr false) ∧
    (∀ x : G.Dart ⊕ Bool, x ∈ MulAction.orbit H₃ (Sum.inl e) ∨
      x ∈ MulAction.orbit H₃ (Sum.inr false)) ∧
    ((TauCeti.orbitCount ρ₃ : ℤ) + TauCeti.orbitCount α₁ + TauCeti.orbitCount (α₁ * ρ₃) =
      (Nat.card (G.Dart ⊕ Bool) : ℤ) + 4) := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite (G.Dart ⊕ Bool)
  classical
  intro ρ₃ α₁ H₃
  set ρ₁ := splitRho1 M e
  set ρ₂ := splitRho2 M b_u e
  set φ₁ := ρ₁ * α₁
  set φ₂ := ρ₂ * α₁
  set φ₃ := ρ₃ * α₁
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hbu_ne_bw : b_u ≠ b_w := fun h ↦
    e.adj.ne (hu.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) h).trans hw))
  have hbu_ne_es : b_u ≠ e.symm := fun h ↦ hnot_es (h ▸ M.sameFace_refl b_u)
  have hbw_ne_es : b_w ≠ e.symm := fun h ↦ hnot_es (h ▸ hface)
  -- Step 1: orbit counts of ρ₁, α₁, φ₁
  have hρ₁_orb : TauCeti.orbitCount ρ₁ = TauCeti.orbitCount M.rot := splitRho1_orbitCount M e
  have hα₁_orb : TauCeti.orbitCount α₁ + 1 = TauCeti.orbitCount G.dartSymmPerm + 2 := by
    have hnot : ¬ (G.dartSymmPerm.sumCongr (1 : Perm Bool)).SameCycle
        (Sum.inr false) (Sum.inr true) := by
      intro h; obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp h; simp at hk
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool] at h
    exact h
  have hφ₁_orb : TauCeti.orbitCount φ₁ = TauCeti.orbitCount M.facePerm + 1 :=
    splitFace1_orbitCount M e
  -- Step 2: orbit counts of ρ₂, φ₂
  have hρ₁_sc_u : ρ₁.SameCycle (Sum.inl b_u) (Sum.inr false) :=
    splitRho1_sameCycle_of_fst_eq M e (Sum.inl b_u) (Sum.inr false) hu
  have hρ₂_orb : TauCeti.orbitCount ρ₂ = TauCeti.orbitCount ρ₁ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hρ₁_sc_u
  have hφ₁_d2 : φ₁ (Sum.inr false) = Sum.inl e.symm := by
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
      Equiv.swap_apply_left]
  have hφ₁_d1' : φ₁ (Sum.inl e.symm) = Sum.inr false := by
    rw [show φ₁ = splitRho1 M e * addEdgeSumSymm G from rfl, splitRho1_mul_symm]
    simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      Perm.one_apply, Equiv.swap_apply_right]
  have hφ₁_not_bu : ¬ φ₁.SameCycle (Sum.inl b_u) (Sum.inr false) := by
    intro h
    have hinv : ∀ k : ℕ, (φ₁ ^ k) (Sum.inr false) = Sum.inr false ∨
        (φ₁ ^ k) (Sum.inr false) = Sum.inl e.symm := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h0 | h0 <;> rw [h0]
        · exact Or.inr hφ₁_d2
        · exact Or.inl hφ₁_d1'
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    rcases hinv n with h0 | h0
    · exact Sum.inl_ne_inr (hn.symm.trans h0)
    · exact hbu_ne_es (Sum.inl.inj (hn.symm.trans h0))
  have hφ₂_eq : φ₂ = Equiv.swap (Sum.inl b_u) (Sum.inr false) * φ₁ := by
    simp [φ₂, ρ₂, splitRho2, φ₁, ρ₁, mul_assoc]
  have hφ₂_orb : TauCeti.orbitCount φ₂ + 1 = TauCeti.orbitCount φ₁ := by
    rw [hφ₂_eq]
    exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hφ₁_not_bu
  have hφ₂_sc_bu_d2 : φ₂.SameCycle (Sum.inl b_u) (Sum.inr false) := by
    rw [hφ₂_eq]
    exact TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (φ₁.injective.mem_periodicPts _) hφ₁_not_bu
  -- Step 3: orbit counts of ρ₃, φ₃
  have hρ₁_fst_zpow : ∀ (k : ℤ) (x : G.Dart ⊕ Bool), splitFst e ((ρ₁ ^ k) x) = splitFst e x := by
    intro k
    refine Int.induction_on k (fun _ ↦ rfl)
      (fun n ih x ↦ by rw [zpow_add_one, Perm.mul_apply, ih, splitRho1_fst])
      (fun n ih x ↦ by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa [ρ₁] using (splitRho1_fst M e (ρ₁⁻¹ x)).symm)
  have hρ₂_sc_w : ρ₂.SameCycle (Sum.inl b_w) (Sum.inl e.symm) := by
    obtain ⟨n, hn⟩ :=
      (splitRho1_sameCycle_of_fst_eq M e (Sum.inl b_w) (Sum.inl e.symm) hw).exists_nat_pow_eq
    suffices h : ∀ j : ℕ, (ρ₂ ^ j) (Sum.inl b_w) = (ρ₁ ^ j) (Sum.inl b_w) by
      exact ⟨(n : ℤ), by rw [zpow_natCast, h n, hn]⟩
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hfst_j : splitFst e (ρ₁ ((ρ₁ ^ j) (Sum.inl b_w))) = e.snd := by
        rw [splitRho1_fst, show (ρ₁ ^ j) (Sum.inl b_w) = (ρ₁ ^ (j : ℤ)) (Sum.inl b_w) by simp,
          hρ₁_fst_zpow]; exact hw
      have hne1 : ρ₁ ((ρ₁ ^ j) (Sum.inl b_w)) ≠ Sum.inl b_u := fun heq ↦
        e.adj.ne (hu.symm.trans ((congrArg (splitFst e) heq.symm).trans hfst_j))
      have hne2 : ρ₁ ((ρ₁ ^ j) (Sum.inl b_w)) ≠ Sum.inr false := fun heq ↦
        e.adj.ne ((congrArg (splitFst e) heq.symm).trans hfst_j)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ₃_orb : TauCeti.orbitCount ρ₃ = TauCeti.orbitCount ρ₂ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle (fun h ↦ hbw_ne_es (Sum.inl.inj h)) hρ₂_sc_w
  -- Show `φ₁.SameCycle (inl b_u) (inl b_w)` because `F_out` avoids `e.symm`
  have hφ₁_bu_bw : φ₁.SameCycle (Sum.inl b_u) (Sum.inl b_w) := by
    obtain ⟨n, hn⟩ := hface.exists_nat_pow_eq
    suffices h : ∀ j : ℕ, (φ₁ ^ j) (Sum.inl b_u) = Sum.inl ((M.facePerm ^ j) b_u) by
      exact ⟨(n : ℤ), by rw [zpow_natCast, h n, hn]⟩
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hne_cur : (M.facePerm ^ j) b_u ≠ e.symm := fun heq ↦
        hnot_es ⟨(j : ℤ), by simpa using heq⟩
      have hne_nxt : M.facePerm ((M.facePerm ^ j) b_u) ≠ e.symm := fun heq ↦
        hnot_es ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact heq⟩
      change (splitRho1 M e * addEdgeSumSymm G) (Sum.inl ((M.facePerm ^ j) b_u)) =
        Sum.inl (M.facePerm ((M.facePerm ^ j) b_u))
      rw [splitRho1_mul_symm]
      simp only [Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_cur (Sum.inl.inj h)) Sum.inl_ne_inr]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_nxt (Sum.inl.inj h)) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_nxt (Sum.inl.inj h))]
  have hφ₂_sc_bw_d1' : φ₂.SameCycle (Sum.inl b_w) (Sum.inl e.symm) := by
    have h1 : φ₂.SameCycle (Sum.inl b_w) (Sum.inl b_u) := by
      rw [hφ₂_eq]
      exact (hφ₂_eq ▸ hφ₂_sc_bu_d2).swap_mul_of_sameCycle hφ₁_bu_bw.symm
    have h2 : φ₂.SameCycle (Sum.inr false) (Sum.inl e.symm) := by
      rw [hφ₂_eq]
      exact (hφ₂_eq ▸ hφ₂_sc_bu_d2).swap_mul_of_sameCycle ⟨1, by rw [zpow_one]; exact hφ₁_d2⟩
    exact h1.trans (hφ₂_sc_bu_d2.trans h2)
  have hφ₃_eq : φ₃ = Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * φ₂ := by
    simp [φ₃, ρ₃, splitRho3, φ₂, ρ₂, mul_assoc]
  have hφ₃_orb : TauCeti.orbitCount φ₃ = TauCeti.orbitCount φ₂ + 1 := by
    rw [hφ₃_eq]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle (fun h ↦ hbw_ne_es (Sum.inl.inj h)) hφ₂_sc_bw_d1'
  -- Step 4: Euler sum = card X + 4
  have heuler4 : (TauCeti.orbitCount ρ₃ : ℤ) + TauCeti.orbitCount α₁ +
      TauCeti.orbitCount (α₁ * ρ₃) = (Nat.card (G.Dart ⊕ Bool) : ℤ) + 4 := by
    have h2 := M.euler_eq_two
    rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot] at h2
    change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
      TauCeti.orbitCount M.facePerm = (Nat.card G.Dart : ℤ) + 2 at h2
    rw [TauCeti.orbitCount_mul_comm α₁ ρ₃, Nat.card_sum, hbool]
    change (TauCeti.orbitCount ρ₃ : ℤ) + TauCeti.orbitCount α₁ + TauCeti.orbitCount φ₃ =
      ((Nat.card G.Dart + 2 : ℕ) : ℤ) + 4
    omega
  -- Step 5: Membership in H₃-orbits and exact 2-orbit count
  have hρ₃_mem : ρ₃ ∈ H₃ := Subgroup.subset_closure (by simp)
  have hα₁_mem : α₁ ∈ H₃ := Subgroup.subset_closure (by simp)
  have hφ₃_mem : φ₃ ∈ H₃ := mul_mem hρ₃_mem hα₁_mem
  have hd1'_mem : (Sum.inl e.symm : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inl e) :=
    ⟨⟨α₁, hα₁_mem⟩, by
      change (G.dartSymmPerm.sumCongr (Equiv.swap false true)) (Sum.inl e) = Sum.inl e.symm
      rfl⟩
  have hbu_mem : (Sum.inl b_u : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inl e) := by
    rcases hd1'_mem with ⟨g, hg⟩
    refine ⟨⟨φ₃, hφ₃_mem⟩ * g, ?_⟩
    change (⟨φ₃, hφ₃_mem⟩ * g) • (Sum.inl e : G.Dart ⊕ Bool) = Sum.inl b_u
    rw [mul_smul, show g • (Sum.inl e : G.Dart ⊕ Bool) = Sum.inl e.symm from hg]
    exact splitFace3_apply_d1' M hbu_ne_bw hbu_ne_es
  have hbw_mem : (Sum.inl b_w : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inr false) :=
    ⟨⟨φ₃, hφ₃_mem⟩, splitFace3_apply_d2 M hbu_ne_es⟩
  -- Lower bound: 2 ≤ #orbits(H₃) from Euler bound
  have h2_le : 2 ≤ Nat.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) := by
    have hbound : TauCeti.orbitCount ρ₃ + TauCeti.orbitCount α₁ + TauCeti.orbitCount (α₁ * ρ₃) ≤
        Nat.card (G.Dart ⊕ Bool) + 2 * Nat.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) :=
      ρ₃.orbitCount_add_orbitCount_add_orbitCount_mul_le α₁
    omega
  -- Upper bound: adjoining swap bu d₂ then swap bw d₁' reaches H₁ (transitive, 1 orbit)
  set K₁ : Subgroup (Perm (G.Dart ⊕ Bool)) :=
    Subgroup.closure (insert (Equiv.swap (Sum.inl b_u) (Sum.inr false)) (H₃ : Set _))
  set K₂ : Subgroup (Perm (G.Dart ⊕ Bool)) :=
    Subgroup.closure (insert (Equiv.swap (Sum.inl b_w) (Sum.inl e.symm)) (K₁ : Set _))
  have hH₃_le_K₁ : H₃ ≤ K₁ := fun g hg ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
  have hK₁_le_K₂ : K₁ ≤ K₂ := fun g hg ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
  have hH₁_le_K₂ : Subgroup.closure ({ρ₁, α₁} : Set (Perm (G.Dart ⊕ Bool))) ≤ K₂ := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · have hrec : ρ₁ = Equiv.swap (Sum.inl b_u) (Sum.inr false) *
          Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * ρ₃ := by
        simp [ρ₃, splitRho3, splitRho2, ρ₁, mul_assoc]
      rw [hrec]
      exact mul_mem
        (mul_mem (hK₁_le_K₂ (Subgroup.subset_closure (Set.mem_insert _ _)))
          (Subgroup.subset_closure (Set.mem_insert _ _)))
        (hK₁_le_K₂ (hH₃_le_K₁ hρ₃_mem))
    · exact hK₁_le_K₂ (hH₃_le_K₁ hα₁_mem)
  have hK₂_trans : MulAction.IsPretransitive K₂ (G.Dart ⊕ Bool) := by
    have htrans1 := isPretransitive_split1 hconn M e
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans1.exists_smul_eq x y
    exact ⟨⟨g, hH₁_le_K₂ hg⟩, hgx⟩
  have hK₂_card : Nat.card (MulAction.orbitRel.Quotient K₂ (G.Dart ⊕ Bool)) = 1 := by
    let _ : Nonempty (MulAction.orbitRel.Quotient K₂ (G.Dart ⊕ Bool)) :=
      ⟨Quotient.mk _ (Sum.inl e)⟩
    let _ : Subsingleton (MulAction.orbitRel.Quotient K₂ (G.Dart ⊕ Bool)) :=
      ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ x =>
        induction q₂ using Quotient.inductionOn with | _ y =>
        exact Quotient.sound (hK₂_trans.exists_smul_eq y x)⟩
    exact Nat.card_unique
  -- In K₁, `inl e.symm` and `inl b_w` already lie in the same orbit!
  have hes_in_K₁_bw : (Sum.inl e.symm : G.Dart ⊕ Bool) ∈ MulAction.orbit K₁ (Sum.inl b_w) := by
    have h_d1'_bu : (Sum.inl e.symm : G.Dart ⊕ Bool) ∈ MulAction.orbit K₁ (Sum.inl b_u) := by
      refine ⟨⟨φ₃⁻¹, hH₃_le_K₁ (inv_mem hφ₃_mem)⟩, ?_⟩
      change φ₃⁻¹ (Sum.inl b_u) = Sum.inl e.symm
      rw [← splitFace3_apply_d1' M hbu_ne_bw hbu_ne_es]
      exact φ₃.symm_apply_apply _
    have h_bu_d2 : (Sum.inl b_u : G.Dart ⊕ Bool) ∈ MulAction.orbit K₁ (Sum.inr false) :=
      ⟨⟨Equiv.swap (Sum.inl b_u) (Sum.inr false), Subgroup.subset_closure (Set.mem_insert _ _)⟩,
        Equiv.swap_apply_right _ _⟩
    have h_d2_bw : (Sum.inr false : G.Dart ⊕ Bool) ∈ MulAction.orbit K₁ (Sum.inl b_w) := by
      refine ⟨⟨φ₃⁻¹, hH₃_le_K₁ (inv_mem hφ₃_mem)⟩, ?_⟩
      change φ₃⁻¹ (Sum.inl b_w) = Sum.inr false
      rw [← splitFace3_apply_d2 M hbu_ne_es]
      exact φ₃.symm_apply_apply _
    rcases h_d1'_bu with ⟨g₁, hg₁⟩
    rcases h_bu_d2 with ⟨g₂, hg₂⟩
    rcases h_d2_bw with ⟨g₃, hg₃⟩
    exact ⟨g₁ * g₂ * g₃, by simp [mul_smul, hg₁, hg₂, hg₃]⟩
  have hK₁_eq_K₂ : Nat.card (MulAction.orbitRel.Quotient K₂ (G.Dart ⊕ Bool)) =
      Nat.card (MulAction.orbitRel.Quotient K₁ (G.Dart ⊕ Bool)) :=
    TauCeti.card_orbitRelQuotient_closure_insert_swap_of_mem_orbit hes_in_K₁_bw
  have hH₃_not_d2 : (Sum.inr false : G.Dart ⊕ Bool) ∉ MulAction.orbit H₃ (Sum.inl e) := by
    intro hd2
    have hbu_d2 : (Sum.inr false : G.Dart ⊕ Bool) ∈ MulAction.orbit H₃ (Sum.inl b_u) := by
      rcases hbu_mem with ⟨g₁, hg₁⟩
      rcases hd2 with ⟨g₂, hg₂⟩
      refine ⟨g₂ * g₁⁻¹, ?_⟩
      change (g₂ * g₁⁻¹) • (Sum.inl b_u : G.Dart ⊕ Bool) = Sum.inr false
      rw [mul_smul, ← show g₁ • (Sum.inl e : G.Dart ⊕ Bool) = Sum.inl b_u from hg₁,
        inv_smul_smul]
      exact hg₂
    have hK₁_eq_H₃ : Nat.card (MulAction.orbitRel.Quotient K₁ (G.Dart ⊕ Bool)) =
        Nat.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) :=
      TauCeti.card_orbitRelQuotient_closure_insert_swap_of_mem_orbit hbu_d2
    omega
  have hH₃_card : Nat.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) = 2 := by
    have hle : Nat.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) ≤
        Nat.card (MulAction.orbitRel.Quotient K₁ (G.Dart ⊕ Bool)) + 1 :=
      H₃.card_orbitRelQuotient_le_card_orbitRelQuotient_closure_insert_swap_add_one
        (Sum.inl b_u) (Sum.inr false)
    omega
  have hcover : ∀ x : G.Dart ⊕ Bool, x ∈ MulAction.orbit H₃ (Sum.inl e) ∨
      x ∈ MulAction.orbit H₃ (Sum.inr false) := by
    intro x
    let q₁ : MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool) := Quotient.mk _ (Sum.inl e)
    let q₂ : MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool) := Quotient.mk _ (Sum.inr false)
    let qx : MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool) := Quotient.mk _ x
    have hqne : q₁ ≠ q₂ := fun h ↦ hH₃_not_d2 (Quotient.exact h.symm)
    by_contra hneither
    push Not at hneither
    have hqx1 : qx ≠ q₁ := fun h ↦ hneither.1 (Quotient.exact h)
    have hqx2 : qx ≠ q₂ := fun h ↦ hneither.2 (Quotient.exact h)
    let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool))
    have h3 : 3 ≤ Fintype.card (MulAction.orbitRel.Quotient H₃ (G.Dart ⊕ Bool)) := by
      have hsub : ({q₁, q₂, qx} : Finset _).card ≤ Fintype.card _ := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [hqne, hqx1.symm]),
        Finset.card_pair hqx2.symm] at hsub
      exact hsub
    rw [Nat.card_eq_fintype_card] at hH₃_card
    omega
  exact ⟨hH₃_not_d2, hbu_mem, hbw_mem, hcover, heuler4⟩

end SplitAlgebra

end SimpleGraph
